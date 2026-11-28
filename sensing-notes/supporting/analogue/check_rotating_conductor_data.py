"""Check a P2 voltage/phase table transcribed from the Southampton source archive.

Default mode reads the bundled CSV. --archive PATH re-extracts the table from
the original netCDF files. --verify-hdf5 also checks the indexed file layout.
"""

import argparse
import csv
import hashlib
import io
import math
from pathlib import Path
import struct
import zipfile


TABLE = Path(__file__).with_name('rotating-conductor-data') / 'p2-measurements.csv'
TABLE_SHA = 'c18ee521c77c96e09182992d1794fcf7fc85038dcfc6d398a7cd3986ecad4267'
HEADER = ('carrier_hz', 'no_cylinder_rms_v', 'positive700_rms_v', 'no_cylinder_phase_deg',
          'positive666_667_rms_v', 'negative666_667_rms_v',
          'positive666_667_phase_deg', 'negative666_667_phase_deg')
ARCHIVE_SHA = '4d78c498371d77e6abf89692676285e7d193d58d8ac5db7ea35c677c53160658'
MEMBER_SHA = {
    'HR150_NC.nc': '599d02be1e2c78ee7d3393a0aa416fb9e91e4af5305c3db873b9a2db445885b3',
    'HR150_pos.nc': '12a2ae887a013f8641d20af2de21fcdeaef9ce48e7afe42a94386ce79ccb4b62',
    'HR150_neg.nc': 'ee4fce3c2efbf2e166cb7069d753e7e038277c1b51e1de3bf9b2d3749edb0d54',
}
# For these exact file hashes the numeric arrays are contiguous little-endian
# float64. HDF5 Dataset.id.get_offset() gives the byte offsets below.
ARRAYS = {
    'HR150_NC.nc': {'Amp': (8192, (4, 250)), 'Phase': (16192, (4, 250)),
                    'freq': (24256, (250,))},
    'HR150_pos.nc': {'Amp': (7264, (4, 23, 250)), 'Phase': (192232, (4, 23, 250)),
                     'cylSpeed': (376557, (23,)), 'freq': (378767, (250,))},
    'HR150_neg.nc': {'P2_Amp': (40192, (8, 250)), 'P2_Phase': (56386, (8, 250)),
                     'cylSpeed': (72743, (8,)), 'freq': (74961, (250,))},
}


def check_hash(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'Unexpected SHA-256 for {name}')


def read_sweep(archive, filename, verify_hdf5):
    content = archive.read('Data repository-1/' + filename)
    check_hash(content, MEMBER_SHA[filename], filename)
    layout = ARRAYS[filename]
    if verify_hdf5:
        import h5py
        with h5py.File(io.BytesIO(content), 'r') as source:
            for name, (offset, shape) in layout.items():
                dataset = source[name]
                assert (dataset.id.get_offset(), dataset.shape) == (offset, shape)
                assert dataset.dtype.str == '<f8' and dataset.chunks is None
            if 'Circ' in source:
                assert source['Circ'][1] == b'P2'
    return {name: struct.unpack_from(f'<{math.prod(shape)}d', content, offset)
            for name, (offset, shape) in layout.items()}


def nearest(grid, value):
    return min(range(len(grid)), key=lambda i: abs(grid[i]-value))


def extract_rows(archive_path, verify_hdf5=False):
    checked = archive_path.read_bytes()
    check_hash(checked, ARCHIVE_SHA, archive_path.name)
    with zipfile.ZipFile(io.BytesIO(checked)) as archive:
        baseline, positive, negative = [read_sweep(archive, name, verify_hdf5) for name in MEMBER_SHA]
    freq = baseline['freq']
    assert positive['freq'] == negative['freq'] == freq
    n = len(freq)
    p2 = 1
    baseline_p2 = baseline['Amp'][p2*n:(p2+1)*n]
    pos_speed = positive['cylSpeed']
    neg_speed = negative['cylSpeed']  # stores magnitudes, direction is in the filename
    strong = nearest(pos_speed, 700.)
    assert abs(pos_speed[strong]-700.) < 1e-6
    first = (p2*len(pos_speed)+strong)*n
    strong_p2 = positive['Amp'][first:first+n]
    target = 2000/3
    idx = nearest(freq, 1181.)
    pos_idx = nearest(pos_speed, target)
    neg_idx = nearest(neg_speed, target)
    assert abs(pos_speed[pos_idx]-target) < 1e-6 and abs(neg_speed[neg_idx]-target) < 1e-6
    i = (p2*len(pos_speed)+pos_idx)*n + idx
    j = neg_idx*n + idx
    direction_data = (baseline['Phase'][p2*n+idx], positive['Amp'][i],
                      negative['P2_Amp'][j], positive['Phase'][i], negative['P2_Phase'][j])
    return [(freq[k], baseline_p2[k], strong_p2[k]) + (direction_data if k == idx else (None,)*5)
            for k in range(n)]


def check(archive_path, verify_hdf5=False):
    data = TABLE.read_bytes()
    check_hash(data, TABLE_SHA, TABLE.name)
    reader = csv.reader(io.StringIO(data.decode('ascii')))
    assert tuple(next(reader)) == HEADER
    rows = [tuple(float(number) if number else None for number in row) for row in reader]
    assert len(rows) == 250
    if archive_path is not None:
        if rows != extract_rows(archive_path, verify_hdf5):
            raise ValueError('Bundled table differs from the original netCDF data')
        print('Verified table against all three original netCDF members.')

    bare_peak = max(rows, key=lambda row: row[1])
    rotor_peak = max(rows, key=lambda row: row[2])
    peak_ratio = rotor_peak[2]/bare_peak[1]
    print(f'P2 no-cylinder max {bare_peak[1]:.9f} V at {bare_peak[0]:.6f} Hz')
    print(f'P2 +700 Hz max {rotor_peak[2]:.9f} V at {rotor_peak[0]:.6f} Hz')
    print(f'Ratio of sampled maxima {peak_ratio:.9f}')
    assert 17.758250 < peak_ratio < 17.758253
    matched, = (row for row in rows if row[3] is not None)
    amplitudes = matched[4:6]
    phases = matched[6:8]
    print(f'Common carrier {matched[0]:.9f} Hz, |F| = {2000/3:.9f} Hz')
    print(f'  no cylinder: {matched[1]:.10f} V rms, {matched[3]:.8f} degrees')
    for direction, amp, phase in zip(('+', '-'), amplitudes, phases):
        print(f'  {direction} rotation: {amp:.10f} V rms, {phase:.8f} degrees')
    ratio = amplitudes[0]/amplitudes[1]
    difference = math.remainder(phases[0]-phases[1], 360.)
    print(f'Fixed-carrier amplitude ratio {ratio:.9f}, phase difference {difference:.8f} degrees')
    assert 10.401515 < ratio < 10.401518 and 50.254232 < difference < 50.254235


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path)
    parser.add_argument('--verify-hdf5', action='store_true')
    args = parser.parse_args()
    if args.verify_hdf5 and args.archive is None:
        parser.error('--verify-hdf5 requires --archive')
    check(args.archive, args.verify_hdf5)
