"""Reproduce the measured EPR speedmeter differential response from Zenodo 16880848.

Run with Python 3 in any directory. Bundle both original CSVs beside this file,
or use --download to fetch missing CSVs from the authors' public deposit.
"""

import argparse
import cmath
import csv
import hashlib
import math
from pathlib import Path
import statistics
import urllib.request


HERE = Path(__file__).resolve().parent
BASE = "https://zenodo.org/api/records/16880848/files/"
FILES = {
    "2025-05-20_TFboth-50m-avg1s100cyc-new_Traces.csv":
        "9c22e720198eb653b9c7844962bf14df31ce03799a5a57661d9415fccbdf6dee",
    "2025-05-20_TFp+s-50m-avg1s100cyc-hf_Traces.csv":
        "2802009d7384a0821472f55c0bf71e39ed2704c167ab50a6f03f3efefe8e9f4a",
}


def read_sweep(filename, download):
    path = HERE / filename
    if path.exists():
        contents = path.read_bytes()
    elif download:
        with urllib.request.urlopen(BASE + filename + "/content", timeout=30) as response:
            contents = response.read()
    else:
        raise FileNotFoundError(f"Missing {filename}. Place it beside the checker or use --download.")
    if hashlib.sha256(contents).hexdigest() != FILES[filename]:
        raise ValueError(f"SHA-256 mismatch for {filename}")
    if not path.exists():
        path.write_bytes(contents)
    rows = []
    for row in csv.reader(contents.decode("ascii").splitlines()):
        if not row or row[0].startswith("%"):
            continue
        f, mp, pp, ms, ps = map(float, row[:5])
        rows.append((f, cmath.rect(10**(mp / 20), math.radians(pp)),
                        cmath.rect(10**(ms / 20), math.radians(ps))))
    return sorted(rows)


def regress(data, lower, upper, channel):
    points = [(math.log(row[0]), math.log(abs(row[channel]))) for row in data
              if in_band(row[0], lower, upper)]
    xmean, ymean = map(statistics.mean, zip(*points))
    cov = sum((x-xmean)*(y-ymean) for x, y in points)
    xx = sum((x-xmean)**2 for x, _ in points)
    yy = sum((y-ymean)**2 for _, y in points)
    return len(points), cov / xx, cov**2 / (xx * yy)


def in_band(frequency, lower, upper):
    # The nominal 15 kHz sweep endpoint is stored as 14,999.9997 Hz.
    return lower - 0.01 <= frequency <= upper + 0.01


def main(download=False):
    low, high = [read_sweep(name, download) for name in FILES]
    data = [r for r in low if r[0] < 100_000] + [r for r in high if r[0] > 100_000]
    # Speed_paper.m: all-band real gain; hp' * hs denotes the conjugate product.
    alpha = sum((p.conjugate()*s).real for _, p, s in data) / sum(abs(s)**2 for _, _, s in data)
    raw = []
    for _, hp, hs in data:
        common = (hp + alpha*hs) / 2
        raw.append((hp-alpha*hs) / common)
    # Actual MATLAB function does a trailing seven-record mean on the complex
    # residual; it sets the first six values to the first complete window.
    smooth = [sum(raw[end-6:end+1])/7 for end in range(6, len(raw))]
    smooth = [smooth[0]] * 6 + smooth
    result = [(r[0], dr, ds) for r, dr, ds in zip(data, raw, smooth)]
    print(f"CSV rows: {len(low)}, {len(high)}. Strict 100 kHz splice: {len(data)}.")
    print(f"Real least-squares gain alpha = {alpha:.12f}")
    print("Band (kHz)     rows    raw slope    smooth slope   smooth R^2   median smooth phase")
    for lower, upper in [(15_000,100_000), (15_000,300_000), (100_000,300_000), (15_000,500_000)]:
        n, sraw, _ = regress(result, lower, upper, 1)
        _, ssm, r2 = regress(result, lower, upper, 2)
        phase = statistics.median(math.degrees(cmath.phase(ds)) for f,_,ds in result if in_band(f, lower, upper))
        print(f"{lower/1000:5.0f}–{upper/1000:<5.0f}    {n:4d}   {sraw:10.6f}    "
              f"{ssm:10.6f}    {r2:10.6f}     {phase:.3f} deg")
    print("Nearest Fourier samples: Hz, raw magnitude, smooth magnitude, smooth phase")
    for wanted in (20_000, 25_000, 50_000, 100_000, 200_000, 300_000, 500_000):
        f, dr, ds = min(result, key=lambda row: abs(row[0]-wanted))
        print(f"{f:12.3f} {abs(dr):11.6f} {abs(ds):11.6f} {math.degrees(cmath.phase(ds)):10.3f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="fetch any missing CSV from Zenodo")
    main(parser.parse_args().download)
