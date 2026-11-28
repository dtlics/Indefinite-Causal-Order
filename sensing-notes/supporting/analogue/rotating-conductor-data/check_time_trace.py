"""Reanalyze the Cromb et al. (2025) open-loop oscilloscope trace with Python 3.

Data by Hendrik Ulbricht and Marion Cromb, University of Southampton, CC BY 4.0.
Data DOI 10.5258/SOTON/D3676. Article DOI 10.1126/sciadv.adz4595.
The companion note describes the choice of fit windows and the source analysis.
"""

import argparse
import csv
import hashlib
import io
import math
import statistics
from pathlib import Path
from zipfile import ZipFile


TABLE = Path(__file__).with_name("scope-band.csv")
TABLE_HASH = "6a0be28b6a29a876e02b19e5b4b0288be61b2b8bbeb61372e0f20cfb51238a27"
ARCHIVE_HASH = "4d78c498371d77e6abf89692676285e7d193d58d8ac5db7ea35c677c53160658"
MEMBER = "Data repository-1/T0050ALL.CSV"
MEMBER_HASH = "4ce048b22909ad3a24f68d16137556a7a5066cd535cd124960a31e4a9a73c3bd"
COLUMNS = ("elapsed_midpoint_s", "ch1_band_peak_v", "ch3_band_peak_v")
SAMPLE_RATE = 12_500
BLOCK = 1_000


def band_peak(volts, window, coefficients):
    """Estimate the sinusoidal peak voltage using Hann-windowed in-band power."""
    windowed = [sample * weight for sample, weight in zip(volts, window)]
    power = 0.0
    for coefficient in coefficients:
        previous = older = 0.0
        for sample in windowed:
            current = sample + coefficient * previous - older
            older, previous = previous, current
        power += previous**2 + older**2 - coefficient * previous * older
    # The real signal has matching positive and negative frequencies. The
    # extra factor two converts band-integrated mean-square to peak-squared.
    return math.sqrt(4 * power / (BLOCK * sum(value**2 for value in window)))


def fit_growth(times, amplitudes, first, last):
    samples = [(t, math.log(a)) for t, a in zip(times, amplitudes) if first <= t <= last]
    x, y = zip(*samples)
    xmean, ymean = statistics.mean(x), statistics.mean(y)
    xx = sum((v - xmean)**2 for v in x)
    yy = sum((v - ymean)**2 for v in y)
    xy = sum((t - xmean) * (v - ymean) for t, v in samples)
    return len(samples), xy / xx, xy**2 / (xx * yy)


def extract_blocks(archive):
    """Compute the two channel envelopes from the original oscilloscope CSV."""
    archive = Path(archive)
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_HASH:
        raise ValueError("Archive digest differs from the released dataset")
    window = [0.5 - 0.5 * math.cos(2 * math.pi * i / (BLOCK - 1)) for i in range(BLOCK)]
    coefficients = [2 * math.cos(2 * math.pi * k / BLOCK) for k in range(BLOCK // 2 + 1)
                    if 1100 * BLOCK <= k * SAMPLE_RATE <= 1250 * BLOCK]
    times, ch1, ch3 = [], [], []
    count = 0
    with ZipFile(archive) as data:
        waveform = data.read(MEMBER)
    if hashlib.sha256(waveform).hexdigest() != MEMBER_HASH:
        raise ValueError("Oscilloscope member digest differs from the released dataset")
    with io.TextIOWrapper(io.BytesIO(waveform), encoding="ascii", newline="") as source:
        rows = csv.reader(source)
        for header in rows:
            if header and header[0] == "TIME":
                break
        column1, column3 = header.index("CH1"), header.index("CH3")
        samples1, samples3 = [], []
        for row in rows:
            if abs(float(row[0]) - (count / SAMPLE_RATE - 5.0)) > 1e-7:
                raise ValueError("Unexpected time grid")
            samples1.append(float(row[column1]))
            samples3.append(float(row[column3]))
            count += 1
            if len(samples1) == BLOCK:
                times.append((count - BLOCK / 2) / SAMPLE_RATE)
                ch1.append(band_peak(samples1, window, coefficients))
                ch3.append(band_peak(samples3, window, coefficients))
                samples1, samples3 = [], []
    if count != 125_000 or len(times) != 125:
        raise ValueError("Unexpected oscilloscope record length")
    return list(zip(times, ch1, ch3))


def analyze_trace(archive=None):
    """Read the compact table and optionally verify all entries against the raw trace."""
    table = TABLE.read_bytes()
    if hashlib.sha256(table).hexdigest() != TABLE_HASH:
        raise ValueError("Envelope table digest differs from the released table")
    reader = csv.DictReader(io.StringIO(table.decode("ascii")))
    if tuple(reader.fieldnames) != COLUMNS:
        raise ValueError("Unexpected envelope table columns")
    rows = [tuple(float(row[k]) for k in COLUMNS) for row in reader]
    if len(rows) != 125:
        raise ValueError("Unexpected envelope table length")
    if archive is not None:
        for index, (recorded, recomputed) in enumerate(zip(rows, extract_blocks(archive))):
            if any(not math.isclose(a, b, rel_tol=1e-10, abs_tol=1e-14)
                   for a, b in zip(recorded, recomputed)):
                raise ValueError(f"Source waveform disagrees with envelope block {index}")
    times, ch1, ch3 = zip(*rows)
    peak = max(range(len(ch3)), key=ch3.__getitem__)
    return {
        "sample_count": len(rows) * BLOCK,
        "growth_7_00_to_7_80": fit_growth(times, ch1, 7.00, 7.80),
        "growth_8_16_to_8_56": fit_growth(times, ch1, 8.16, 8.56),
        "ch3_peak_time_s": times[peak],
        "ch3_peak_v": ch3[peak],
        "ch3_early_median_v": statistics.median(a for t, a in zip(times, ch3) if t < 5),
        "ch3_late_median_v": statistics.median(a for t, a in zip(times, ch3) if t > 9.2),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="verify the compact table using the original ZIP")
    result = analyze_trace(parser.parse_args().archive)
    print(f"{result['sample_count']} scope samples, {SAMPLE_RATE} Hz, {BLOCK} samples per block")
    for key in ("growth_7_00_to_7_80", "growth_8_16_to_8_56"):
        n, slope, r2 = result[key]
        print(f"{key}: {n} blocks, log peak voltage slope {slope:.6f} /s, R^2 {r2:.6f}")
    print(f"CH3 maximum {result['ch3_peak_v']:.6f} V at {result['ch3_peak_time_s']:.3f} s elapsed")
    print(f"CH3 median before 5 s: {result['ch3_early_median_v']:.6f} V; "
          f"after 9.2 s: {result['ch3_late_median_v']:.6f} V")


if __name__ == "__main__":
    main()
