"""Reproduce Braidotti et al.'s outer Noether-charge integral on four records.

Default: standard library, supplied annular sums. To recompute the sums from
the authors' unchanged data.zip, pass --archive FILE (requires NumPy/SciPy).
"""
import argparse
import csv
import hashlib
import io
import math
from pathlib import Path
import zipfile


CSV = Path(__file__).with_name("penrose-partner-annuli.csv")
ARCHIVE_SHA = "613271acaac60f5c67ceb7c81600a8d53a69fa3fdfb270176d2bcd1a6fb44412"
FOLDER = "Folder data for uni/FiG2 and FIG3 Pump OAM 1/"
MFILES = {
    "probe2_linear": ("probe2_250msdelay_linear", "502a2b9426b0c47e444c72a08c9870cb9986b8461b703a70759873681c299ba7"),
    "probe2_8mW": ("probe2_250msdelay_252mW_8mW", "36333c9b517e984fe8af052aa6808f93b73d1a903005bf790e02081fb4cc0d28"),
    "probe3_8mW": ("probe3_250msdelay_240mW_8mW", "4315680bd368e87f09347c39a27b41b7f64028ac4ae5503e2ef961c5943d53fa"),
    "probem1_8mW": ("probem1_250msdelay_252mW_8mW", "db264520eacf3c07e1a7318c8dfc5441334c90d6ebc3351ce64eba8af058b88d"),
}
RADII = (30, 60, 90, 105, 118, 135, 160, 225, 300, 450, 650, 1000, 2000)
COLS = ("record", "upper_radius_um", "pixel_count", "signal_sum_sq", "idler_sum_sq")


def from_archive(path):
    import numpy as np
    from scipy.io import loadmat
    with path.open("rb") as file:
        assert hashlib.file_digest(file, "sha256").hexdigest() == ARCHIVE_SHA
    yp, xp = np.ogrid[-400:401, -400:401]
    radius_squared = (xp**2+yp**2)*3.375**2
    bins = np.searchsorted(np.square(RADII), radius_squared, side="left")
    assert bins.max() == len(RADII)-1
    rows = []
    with zipfile.ZipFile(path) as archive:
        for key, (part, fingerprint) in MFILES.items():
            filename = f"Averaged_fields_1a20_pump1_{part}_sample_01_wLG=7.mat"
            raw = archive.read(FOLDER + filename)
            assert hashlib.sha256(raw).hexdigest() == fingerprint
            fields = loadmat(io.BytesIO(raw), variable_names=["av_recEs", "av_recEi"])
            s, i = fields["av_recEs"], fields["av_recEi"]
            assert s.shape == i.shape == (801, 801)
            assert s.dtype == i.dtype == np.float64
            for number, radius in enumerate(RADII):
                mask = bins == number
                rows.append((key, radius, int(mask.sum()), float(np.sum(s[mask]**2)),
                             float(np.sum(i[mask]**2))))
    return rows


def read_sums():
    with CSV.open(newline="", encoding="utf-8") as file:
        reader = csv.reader(file)
        assert tuple(next(reader)) == COLS
        return [(key, int(r), int(k), float(s), float(i)) for key,r,k,s,i in reader]


def report(rows):
    results = {}
    for key in MFILES:
        rings = [(r,k,s,i) for name,r,k,s,i in rows if name == key]
        assert tuple(r for r,k,s,i in rings) == RADII
        assert sum(k for r,k,s,i in rings) == 801**2
        assert all(k>0 and s>=0 and i>=0 for r,k,s,i in rings)
        s_all = math.fsum(s for r,k,s,i in rings)
        i_all = math.fsum(i for r,k,s,i in rings)
        s_in = math.fsum(s for r,k,s,i in rings if r<=118)
        i_in = math.fsum(i for r,k,s,i in rings if r<=118)
        rn = 1-(s_in-i_in)/(s_all-i_all)
        return_values = rn, i_all/s_all, s_in/s_all, i_in/i_all
        print(f"{key:20s} R={rn:.8f} I/S={i_all/s_all:.8f} "
              f"S_core/S={s_in/s_all:.8f} I_core/I={i_in/i_all:.8f}")
        results[key] = return_values
    expected = {
        "probe2_linear": (.9775479,.0618211,.0277838,.1086953),
        "probe2_8mW": (1.0545856,.2461485,.0164596,.2340414),
        "probe3_8mW": (1.0034183,.0901884,.002448,.0616262),
        "probem1_8mW": (.8843231,.003499,.115309,.0105468),
    }
    for key, ref in expected.items():
        assert all(abs(x-y)<5.1e-8 for x,y in zip(results[key],ref))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="authors' unchanged data.zip")
    args = parser.parse_args()
    rows = read_sums()
    if args.archive is not None:
        original = from_archive(args.archive)
        assert len(rows) == len(original)
        for saved, fresh in zip(rows, original):
            assert saved[:3] == fresh[:3]
            assert all(math.isclose(x, y, rel_tol=2e-13, abs_tol=1e-14)
                       for x,y in zip(saved[3:], fresh[3:]))
        print("Original archive and four MATLAB hashes verified; all 52 annuli match.")
    report(rows)


if __name__ == "__main__":
    main()
