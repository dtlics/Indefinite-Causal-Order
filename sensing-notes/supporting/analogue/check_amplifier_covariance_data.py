"""Replay Fig. 5 receiver statistics offline or check them against the deposited samples."""

import argparse
import ast
import csv
import hashlib
import math
import shutil
import ssl
import struct
import subprocess
import sys
import tempfile
from array import array
from itertools import combinations_with_replacement
from pathlib import Path
from urllib.error import URLError
from urllib.request import Request, urlopen


CSV_PATH = Path(__file__).with_name("amplifier-covariance-moments.csv")
URL = "https://zenodo.org/records/19701770/files/Fig.5.npz"
ARCHIVE_BYTES = 512001966
CHUNK_BYTES = 2400301
SAMPLES = 300000
BLOCK = 100000
CHANNELS = ("I1", "Q1", "I2", "Q2")
PAIRS = list(combinations_with_replacement(CHANNELS, 2))
SCALE = 1 << 90
# Inclusive byte ranges start here. Each SHA-256 includes the local ZIP/NPY
# headers, the 300,000 float64 values and the unused tail of the range.
SOURCES = {
    "Q1_off": (0, "cd934d6afb9c0bdfb8989fc470657d4d94640ba9c76ba1e52e967c0da4fe7e63"),
    "I1_off": (64000188, "00e7c868d8b6afdc992399cdb06542d38aa7556e99deef4f18bc18d7492f426b"),
    "Q2_off": (128000376, "34f7e83e262519bf972879776ee794f89900881b8ff57be7208a600f59737b21"),
    "I2_off": (192000564, "c3b281fadfc3fbc4baf5a78b535280a6265601be2fd7b40ac27f2df4f7d8b0ba"),
    "Q1_on": (256000752, "cbdc14f3aeeb1bcb4139793e0a46e1b44244be1f942c564398f028425aaec851"),
    "I1_on": (320000939, "d6525fb5579eb9d314044d0d2abd1b0ce945a4eca9549ade0b3d8143e64647cb"),
    "Q2_on": (384001126, "f44373a58f5bdb1b13514099ed10aa61b5b449182de999dfc8b5eb7e8f20dfc3"),
    "I2_on": (448001313, "3bd9b7d2995c18f14cd9ebf406e058ab74ee33387aeb7bcb38a787574c0bdc36"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fetch(name):
    start, _ = SOURCES[name]
    stop = start + CHUNK_BYTES - 1
    request = Request(URL + "?batch=300k" + name, headers={
        "Range": f"bytes={start}-{stop}", "Accept-Encoding": "identity",
        "User-Agent": "amplifier-covariance-data/1",
    })
    expected_range = f"bytes {start}-{stop}/{ARCHIVE_BYTES}"
    try:
        with urlopen(request, timeout=45) as response:
            require(response.status == 206, "Server did not honor the byte range")
            require(response.headers["Content-Range"] == expected_range, f"Unexpected byte range for {name}")
            return response.read(CHUNK_BYTES + 1)
    except URLError as error:
        # Some embedded Python installations omit the operating system's CA bundle.
        if not isinstance(error.reason, ssl.SSLCertVerificationError) or not shutil.which("curl"):
            raise
    with tempfile.TemporaryDirectory() as temp:
        output = Path(temp, "range.bin")
        response = subprocess.run([
            "curl", "--silent", "--show-error", "--fail", "--location", "--max-time", "45",
            "--max-filesize", str(CHUNK_BYTES), "--range", f"{start}-{stop}", "--output", str(output),
            "--dump-header", "-", "--write-out", "%{http_code}", request.full_url,
        ], check=True, capture_output=True, text=True)
        headers = response.stdout.lower().splitlines()
        require(headers[-1] == "206" and f"content-range: {expected_range}" in headers,
                f"Unexpected byte range for {name}")
        return output.read_bytes()


def sample_integers(name, source_dir):
    data = (source_dir / (name + ".bin")).read_bytes() if source_dir else fetch(name)
    require(len(data) == CHUNK_BYTES and hashlib.sha256(data).hexdigest() == SOURCES[name][1],
            f"Range checksum mismatch for {name}")
    require(data[:4] == b"PK\x03\x04" and struct.unpack_from("<H", data, 8)[0] == 0,
            "Expected an uncompressed local ZIP entry")
    namelen, extra = struct.unpack_from("<HH", data, 26)
    require(data[30:30 + namelen].decode() == name + ".npy", "Wrong ZIP member")
    start = 30 + namelen + extra
    require(data[start:start + 8] == b"\x93NUMPY\x01\x00", "Expected a v1 NPY member")
    header = start + 10
    values = header + struct.unpack_from("<H", data, start + 8)[0]
    require(ast.literal_eval(data[header:values].decode().strip()) ==
            {"descr": "<f8", "fortran_order": False, "shape": (8000000,)}, "Unexpected NPY metadata")
    raw = array("d")
    raw.frombytes(data[values:values + SAMPLES * 8])
    if sys.byteorder != "little":
        raw.byteswap()
    integers = []
    for x in raw:
        num, den = x.as_integer_ratio()
        require(den <= SCALE, "The exact scale does not cover this sample")
        integers.append(num * (SCALE // den))
    return integers


def source_rows(source_dir):
    for state in ("off", "on"):
        data = {k: sample_integers(f"{k}_{state}", source_dir) for k in CHANNELS}
        for start in range(0, SAMPLES, BLOCK):
            x = {k: v[start:start + BLOCK] for k, v in data.items()}
            row = {"state": state, "start": start, "stop_exclusive": start + BLOCK}
            for k, v in x.items():
                row["sum_" + k] = sum(v)
                row["first_" + k], row["last_" + k] = v[0], v[-1]
                row["lag1_" + k] = sum(a*b for a, b in zip(v, v[1:]))
            for a, b in PAIRS:
                row[f"sum_{a}_{b}"] = sum(u*v for u, v in zip(x[a], x[b]))
            yield row


def statistics(rows):
    n = sum(r["stop_exclusive"] - r["start"] for r in rows)
    sums = {a: sum(r["sum_" + a] for r in rows) for a in CHANNELS}
    cov = {}
    for a, b in PAIRS:
        total = sum(r[f"sum_{a}_{b}"] for r in rows)
        cov[a, b] = cov[b, a] = (n*total - sums[a]*sums[b]) / (n*(n-1)*SCALE**2)
    cross = [cov[a, b]/math.sqrt(cov[a, a]*cov[b, b]) for a in CHANNELS[:2] for b in CHANNELS[2:]]
    product = complex(cov["I1", "I2"] - cov["Q1", "Q2"], cov["I1", "Q2"] + cov["Q1", "I2"])
    power = math.sqrt((cov["I1", "I1"] + cov["Q1", "Q1"])*(cov["I2", "I2"] + cov["Q2", "Q2"]))
    lag = []
    for k in CHANNELS:
        sq = sum(r[f"sum_{k}_{k}"] for r in rows)
        first, last = rows[0]["first_" + k], rows[-1]["last_" + k]
        total = sum(r["lag1_" + k] for r in rows)
        total += sum(r["last_" + k]*s["first_" + k] for r, s in zip(rows, rows[1:]))
        left, right = sums[k] - last, sums[k] - first
        var_left = (n-1)*(sq-last*last) - left*left
        var_right = (n-1)*(sq-first*first) - right*right
        lag.append(((n-1)*total-left*right) / math.sqrt(var_left*var_right))
    return cross, abs(product)/power, lag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--verify-source", action="store_true", help="Read 8 indexed ranges from Zenodo")
    group.add_argument("--source-dir", type=Path, help="Verify existing NAME.bin range files")
    args = parser.parse_args()
    with CSV_PATH.open(encoding="ascii", newline="") as f:
        rows = [{k: v if k == "state" else int(v) for k, v in row.items()} for row in csv.DictReader(f)]
    require([(r["state"], r["start"], r["stop_exclusive"]) for r in rows] ==
            [(s, t, t + BLOCK) for s in ("off", "on") for t in range(0, SAMPLES, BLOCK)],
            "Unexpected coverage in the moments table")
    if args.verify_source or args.source_dir:
        require(list(source_rows(args.source_dir)) == rows, "Source and offline moments differ")
        print("Eight SHA-256 byte ranges and all exact block moments verified.")
    expected = {"off": [-.00040, -.00113, -.00014, .00217], "on": [.00883, -.01113, -.00597, -.01052]}
    for state in ("off", "on"):
        selected = [r for r in rows if r["state"] == state]
        cross, pair, lag = statistics(selected)
        require(all(abs(x-y) <= .0000051 for x, y in zip(cross, expected[state])),
                f"{state} correlation disagrees with the published replay")
        print(f"{state:3s} cross Pearson (I1:I2,I1:Q2,Q1:I2,Q1:Q2) =", *(f"{x:+.7f}" for x in cross))
        print(f"    normalized complex pair correlation {pair:.7f}, lag-one range [{min(lag):+.6f}, {max(lag):+.6f}]")
        print("    pair magnitudes in three contiguous blocks:", *(f"{statistics([r])[1]:.7f}" for r in selected))


if __name__ == "__main__":
    main()
