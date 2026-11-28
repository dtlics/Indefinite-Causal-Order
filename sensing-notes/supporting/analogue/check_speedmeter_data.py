"""Offline validation of two Hamburg transfer traces. Optional PNG redigitization uses Pillow."""

import argparse
import csv
import hashlib
import math
import statistics as stat
import tarfile
from io import BytesIO, StringIO
from pathlib import Path


TABLE = Path(__file__).with_name('speedmeter-hamburg.csv')
ART = {
    'optical': ('fit.png', 'b83bf4bfe0c807a934576ceb79bdbef78c73da364a7b3a941067b4812be0fee9'),
    'mechanical': ('TF_both.png', '3b2e071cb27f9eca1ce5c166462beaa90fbf2194b2ca30af561f35a0d9d567f1'),
}


def digitize(section, raw):
    from PIL import Image

    if hashlib.sha256(raw).hexdigest() != ART[section][1]:
        raise ValueError('Source image differs from the named arXiv version.')
    img = Image.open(BytesIO(raw)).convert('RGB')
    if section == 'optical':
        frequencies = range(225, 1000, 25)
        x_base, f_base, x_scale = 472, 200, (3117-472)/800
        y_base, db_base, y_scale = 204, -4, (2127-204)/(-10)
        halfwidth = 7
        colors = ((127,191,127), (127,127,255))  # only pale measurement strokes
    else:
        frequencies = [f for f in range(-180,181,15) if abs(f)>=30]
        x_base, f_base, x_scale = 1817, 0, 6.5
        y_base, db_base, y_scale = 77, 0, (1362-77)/(-60)
        halfwidth = 3
        colors = ((235,169,165), (156,172,200))
    pix = img.load()
    for f in frequencies:
        xc = round(x_base+(f-f_base)*x_scale)
        hw = round(halfwidth*x_scale)
        values = []
        for color in colors:
            centers = []
            for x in range(xc-hw, xc+hw+1):
                # Exclude the legend only where its box reaches this column.
                legend = (section=='optical' and x<1150) or (section=='mechanical' and x>2350)
                top = 510 if legend else 10
                ys = [y for y in range(top,img.height-10) if pix[x,y]==color]
                if ys:
                    centers.append(stat.median(ys))
            values.append('' if not centers else f'{db_base+(stat.median(centers)-y_base)/y_scale:.5f}')
        yield (section, f, *values)


def rebuild(source):
    out = StringIO(newline='')
    writer = csv.writer(out,lineterminator='\n')
    writer.writerow(('trace','frequency_kHz_or_offset_Hz','speed_dB','position_dB'))
    with tarfile.open(source,'r:*') as tar:
        for section, (filename, _) in ART.items():
            with tar.extractfile('images/'+filename) as file:
                writer.writerows(digitize(section,file.read()))
    return out.getvalue()


def check():
    with TABLE.open(newline='',encoding='ascii') as file:
        rows = list(csv.DictReader(file))
    optical = [(float(r['frequency_kHz_or_offset_Hz']),float(r['position_dB'])) for r in rows
               if r['trace']=='optical' and r['position_dB']]
    def pole_fit(fc):
        offsets = [db+10*math.log10(1+(f/fc)**2) for f,db in optical]
        return stat.pstdev(offsets)
    fc = min(range(500,1301),key=pole_fit)
    print(f'Hamburg: {len(optical)} visible position-port bins. Fitted pole {fc} kHz, RMS {pole_fit(fc):.4f} dB.')
    print(f'Independent 840 kHz pole, gain only: RMS {pole_fit(840):.4f} dB.')
    speed = [(float(r['frequency_kHz_or_offset_Hz']),float(r['speed_dB'])) for r in rows
             if r['trace']=='optical' and r['speed_dB']]
    changes=[]
    for data in (speed,optical):
        low=stat.median(y for x,y in data if 225<=x<=325)
        high=stat.median(y for x,y in data if 875<=x<=975)
        changes.append(high-low)
    print(f'Median upper-minus-lower band response: speed {changes[0]:+.3f} dB, position {changes[1]:+.3f} dB.')
    gaps=[float(r['position_dB'])-float(r['speed_dB']) for r in rows if r['trace']=='mechanical']
    print(f'{len(gaps)} membrane bins: median position–speed {stat.median(gaps):.3f} dB, range {min(gaps):.3f} to {max(gaps):.3f}.')
    assert len(optical)==30 and len(gaps)==22
    assert 825<fc<1030 and pole_fit(fc)<.15
    assert 4<changes[0]<7 and -3.4<changes[1]<-2
    assert 7.8<stat.median(gaps)<8.6
    c_light = 299792458
    delay = (1.979-.330)/c_light
    f_peak = 1/(2*delay)
    assert abs(f_peak/1e6-90.9)<.01
    print(f'Stanford Sagnac: optical delay {delay*1e9:.4f} ns gives first peak {f_peak/1e6:.3f} MHz.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-tar',type=Path,help='Re-extract from the original arXiv v1 source (requires Pillow).')
    parser.add_argument('--print-csv',action='store_true',help='Write extracted CSV to stdout when --source-tar is supplied.')
    args=parser.parse_args()
    if args.print_csv and not args.source_tar:
        parser.error('--print-csv requires --source-tar')
    if args.source_tar:
        generated=rebuild(args.source_tar)
        if args.print_csv:
            print(generated,end='')
        else:
            assert generated==TABLE.read_text(encoding='ascii')
            print('Exact redigitization from both hash-pinned source PNGs passed.')
    if not args.print_csv:
        check()
