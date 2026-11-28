"""Read the two public Sagnac count tables without unpickling any archive object.

Requires numpy and h5py. If no archive path is supplied, this script reads an
adjacent raw.tar.gz if present, or fetches the published Zenodo archive.
"""

import hashlib
import io
import shutil
import ssl
import subprocess
import sys
import tarfile
from pathlib import Path
from urllib.error import URLError
from urllib.request import urlopen

root = Path(__file__).resolve().parent
if (root / "deps").is_dir():
    sys.path.insert(0, str(root / "deps"))

import h5py
import numpy as np


ARCHIVE_URL = "https://zenodo.org/api/records/8171117/files/Archiv.tar.gz/content"
ARCHIVE_SHA256 = "caf46e50e017396210db7ebfc9dd9375f58364bb620da3263bf65be44a4599b5"


def archive_bytes():
    if len(sys.argv) > 1:
        return Path(sys.argv[1]).read_bytes()
    adjacent = root / "raw.tar.gz"
    if adjacent.is_file():
        return adjacent.read_bytes()
    try:
        with urlopen(ARCHIVE_URL, timeout=30) as response:
            return response.read(332001)
    except URLError as error:
        # Some embedded Python installations have no system root certificate
        # bundle. A native curl installation can use its own trusted root store.
        curl = shutil.which("curl")
        if not isinstance(error.reason, ssl.SSLCertVerificationError) or not curl:
            raise
        return subprocess.run(
            [curl, "--fail", "--silent", "--show-error", "--location",
             "--max-time", "30", "--max-filesize", "332000", ARCHIVE_URL],
            check=True, stdout=subprocess.PIPE,
        ).stdout


def columns(raw):
    with h5py.File(io.BytesIO(raw), "r") as hdf:
        frame = hdf["df"]
        result = {}
        for block in (0, 1):
            keys = frame[f"block{block}_items"][:]
            values = frame[f"block{block}_values"][:]
            for k, vals in zip(keys, values.T, strict=True):
                result[k.decode()] = vals
        assert set(result) == {a.decode() for a in frame["axis0"][:]}
        return result


def audit(name, frame):
    def total(output, suffix=""):
        return frame[f"cc_h_{output}{suffix}"] + frame[f"cc_v_{output}{suffix}"]

    com, acom = total("com"), total("acom")
    t_com, t_acom = frame["triggers_com"], frame["triggers_acom"]
    assert np.all(t_acom > 0) and np.array_equal(t_com, t_acom)
    # 'com' is the commutator port in the archive's naming convention. Empirically
    # it is bright for commuting pairs. Using the detector label is unambiguous.
    commute = (frame["i"] == 0) | (frame["j"] == 0) | (frame["i"] == frame["j"])
    assert sum(commute) == 84 and len(set(zip(frame["i"], frame["j"]))) == 52
    t = t_com
    signal = (com + acom) / t
    correct = np.where(commute, com, acom) / t
    wrong = np.where(commute, acom, com) / t
    dark = (total("com", "_dark") + total("acom", "_dark")) / t
    print(f"{name} rows={len(t)} identical trigger counts={sum(t_com==t_acom)} "
          f"range={t.min():.0f}--{t.max():.0f}")
    print(f"  nonintegral sums in 'com'={sum(abs(com-np.rint(com))>1e-7)}; "
          f"dark-series mean ratio={dark.mean():.8f}")
    print(f"  mean coincidence / trigger={signal.mean():.8f}, "
          f"correct channel={correct.mean():.8f}, other channel={wrong.mean():.8f}, "
          f"mean within-row correct coincidence fraction={(correct/signal).mean():.8f}")
    for run in sorted(set(frame["run"])):
        sel = frame["run"] == run
        print(f"  run {run}, mean total coincidence / trigger for commuting / anticommuting = "
              f"{signal[sel & commute].mean():.8f} / {signal[sel & ~commute].mean():.8f}")
    # Diagnostic only. Below is the model with one synchronized trial counter,
    # mutually exclusive physical outcomes, exact integer totals up to documented
    # weighting, and '+' on no click. Those conditions are not all in the archive.
    plus_default = np.where(commute, 1-wrong, correct)
    print(f"  hypothetical '+'-on-empty score under exclusive physical counts={plus_default.mean():.8f}")
    return [signal.mean(), correct.mean(), wrong.mean(), plus_default.mean()]


if __name__ == "__main__":
    raw = archive_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != ARCHIVE_SHA256:
        raise ValueError(f"Unexpected archive SHA256 {digest}")
    print("Archive SHA256", digest)
    stats = []
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for fn in ("datastore_H.h5", "datastore_P.h5"):
            stats.append(audit(fn, columns(tar.extractfile(fn).read())))
    print("Mean of H and P diagnostics:", np.mean(stats, axis=0))
