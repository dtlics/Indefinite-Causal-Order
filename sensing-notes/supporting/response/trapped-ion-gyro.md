# Trapped-ion recoil and the mechanical rotation-sign test

A trapped ion can receive impulses close to the strength required by the [two-window rotation-sign test](../../03-models/dynamical-mechanical-susceptibility.md). The closest sensing experiment detected a **magnetic Aharonov–Bohm phase** in a single orbiting ion. The authors converted its resolution to an equivalent rotation of about **300 rad/s**. The illustrative two-window test at the same trap-frequency scale distinguishes \(\Omega=\pm1.01\times10^6\) rad/s. Direct motional readout would also be available on an ordinary ion platform. At the ideal benchmark, an initial impulse and two independent transverse-position measurements already determine the sign with **96.18% success**.

## Measured capabilities

| Experiment | Demonstrated | Relevance to the model |
|---|---|---|
| Saito and Mukaiyama, single \(^{171}\mathrm{Yb}^+\) | A spin-dependent Raman splitter, an orthogonal electrode displacement and internal-spin readout measured a field-induced phase. Typical trap frequencies were 787.3 and 807.8 kHz in the orbital plane and 1,393 kHz perpendicular to it. The 355 nm Raman splitter used about ten shots at 120 MHz. The reported rotation equivalent is a resolution in rad/s. | The ion was Doppler cooled. The two operations had different physical implementations. Trap anisotropy reversed the orbit, and the smallest measured planar frequency difference was 5 kHz. The authors estimated that 1 ms of orbital integration would require a difference around 0.5 kHz. [Experiment](https://doi.org/10.1103/PhysRevLett.133.143402) · [Apparatus and mode frequencies](https://journals.aps.org/prl/supplemental/10.1103/PhysRevLett.133.143402/SM.pdf) |
| Johnson et al., single \(^{171}\mathrm{Yb}^+\) | At 1 MHz, each 355 nm spin-dependent kick displaced one selected motional branch by \(\eta\simeq0.2\), with opposite displacement on the other spin branch. Consecutive kicks increased the branch separation by about 0.4 per 12 ns. The cooled mode had \(\bar n=0.15\). | Establishes the impulse scale and coherent addition of subpulses on one mode. The opposite kick and spin flip are part of the hardware primitive. The binary port in the sensing model instead needs a coherent zero-kick alternative and a specified optical phase for its active action. [Ultrafast recoil experiment](https://doi.org/10.1038/s41467-017-00682-6) |
| Metzner et al., single \(^{40}\mathrm{Ca}^+\) | Two radial modes at 1.80 and 1.83 MHz were both cooled to \(\bar n<0.1\), coupled by an electrical drive with \(g/(2\pi)=0.64\) kHz, and read through sideband transitions on the same internal spin. | Two cold motional coordinates and a conventional phase-sensitive mode interferometer are experimentally established. A resonantly driven mode mixer can emulate rotation in a calibrated rotating frame. Its drive settings and observed outputs also provide ordinary references. [Two-mode experiment](https://doi.org/10.1103/PhysRevA.110.022613) |

An earlier \(^{171}\mathrm{Yb}^+\) experiment used a diagonal kick and detected three-dimensional matter-wave revivals. On a separate single-ion apparatus, Valahu et al. reported mean occupation 0.04 and two simultaneous spin-dependent couplings matched within 2%, each at a quoted \(\sqrt2\kappa/(2\pi)=1.42\) kHz. They measured interference around an engineered conical intersection. A trapped-ion Sagnac proposal projected \(1.4\times10^{-6}\ {\rm rad\,s^{-1}/\sqrt{Hz}}\) with repeated orbits and a large enclosed area. The latter figure is a design estimate involving a different integration protocol. [Shinjo et al.](https://doi.org/10.1103/PhysRevLett.126.153604) · [Valahu et al.](https://doi.org/10.1038/s41557-023-01300-3) · [Campbell and Hamilton](https://doi.org/10.1088/1361-6455/aa5a8f)

## Kick strength and rate scale

For \(M=171\,{\rm u}\), a rounded \(f=\omega/(2\pi)=800\) kHz and counterpropagating light at 355 nm,

\[
x_{\rm zpf}=\sqrt{\hbar/(2M\omega)}=6.078\ {\rm nm},\qquad
\eta_1=(4\pi/355\,{\rm nm})x_{\rm zpf}=0.2152 .
\]

The target is \(\eta=kx_{\rm zpf}=\sqrt{\pi/8}=0.6267\). Three equal kicks along the selected axis separated by 12 ns have net magnitude \(\eta_1|1+e^{i\omega\Delta t}+e^{2i\omega\Delta t}|=0.6447\) in a single harmonic mode. A projection of 0.972 onto that axis would give the target. This is a kinematic calculation. It combines frequencies and timing from different experiments. A physical sequence needs control of the transverse impulse, spin flips, optical path phases and timing relative to the gyroscopic evolution. If each composite port takes three Raman kicks, a full two-port packet uses **six** elementary kicks. The chronological comparator must have the same subpulse access allowed by the apparatus.

At the proposed pulse separation \(\tau=5\pi/(2\omega)=1.5625\,\mu{\rm s}\), \(\Omega\tau=\pm\pi/2\) requires \(|\Omega|=1.0053\times10^6\,{\rm rad/s}\). For a singly charged ion, a uniform magnetic field produces \(-[eB/(2M)]L_z\) and an accompanying isotropic quadratic term. Matching the rotation coefficient would require **3.56 T**, with confinement adjusted for that quadratic term. A driven emulator would test sensitivity to an engineered coupling. In a field-reversal experiment, a calibrated Zeeman-sensitive transition or a separate field probe is an ordinary comparator. True mechanical rotation requires independent field control.

At fixed \(\omega\tau=5\pi/2\), zero temperature and \(\chi=2\eta^2=\pi/4\), the signed switch contrast is \(e^{-\chi}\sin[\chi\sin(\Omega\tau)]\). Its slope near zero is \(5.60\times10^{-7}\ {\rm s}\). At \(300\ {\rm rad/s}\) the contrast would be \(1.68\times10^{-4}\). Lengthening the evolution can increase the slope. Achieving \(\Omega\tau=\pi/2\) at that rate takes 5.24 ms, as well as a suitable trap phase and coherence time. The published 25-packet count applies to the strong sign pair.

## An ordinary readout for the same prepared ion

Apply the early \(x\)-impulse without a bypass superposition. Its unknown scalar port phase becomes global. Starting in the motional vacuum, the kick creates \(\lvert i\eta\rangle_x\lvert0\rangle_y\). Free evolution rotates the displacement vector and multiplies it by \(e^{-i\omega\tau}\). At the chosen timing the two hypotheses therefore give \(\lvert0\rangle_x\lvert+\eta\rangle_y\) and \(\lvert0\rangle_x\lvert-\eta\rangle_y\), up to relabeling.

* An ideal signed position measurement on \(y\) has means \(\pm2\eta x_{\rm zpf}\) and standard deviation \(x_{\rm zpf}\sqrt{2\bar n+1}\) for equal thermal occupations. The success after \(N\) independent preparations is \(\Phi(2\eta\sqrt{N/(2\bar n+1)})\). At this trap scale the required resolution is nanometric.
* A second method displaces the \(y\) mode by a known \(-\eta\), then asks whether it is in the vacuum. The two vacuum probabilities are \(p_+=(1+\bar n)^{-1}\) and \(p_-=p_+\exp[-4\eta^2/(1+\bar n)]\). For the ground state, observing any excited outcome identifies one sign without error. A two-preparation equal-prior test succeeds with **97.84%**. Direct spin-assisted measurements of both quadratures of a trapped-ion motional characteristic function provide one experimental route to a phase reference. A two-outcome ground-state projector with the assumed ideal efficiency has to be separately verified. [Spin-assisted motional readout](https://doi.org/10.1103/PhysRevLett.125.043602)

| Equal initial occupation per mode | Switched order, ideal contrast | Ordinary ideal \(y\) quadrature | Ordinary displaced vacuum test |
|---|---:|---:|---:|
| 0 | 25 | 2 | 2 |
| 0.10 | 35 | 3 | 4 |
| 0.15 | 41 | 3 | 5 |

Entries are independent preparations for at least 95% success with two equally likely signs. The switched column uses balanced majority readout at the fixed \(\chi=\pi/4\). The two ordinary columns assume access to the outgoing mechanics, which the original two-port theorem excludes. The temperatures in the second and third rows illustrate the scale of measured occupations in other ion setups. The table contains model predictions for ideal readouts.

If preparation of the motion itself is free, an additional ordinary Ramsey experiment is possible. Prepare an equal superposition of the vacuum and one circular phonon of \(L_z=+\hbar\). The known isotropic evolution contributes a relative phase \(-\omega\tau\). The two signs of \(\Omega\) add \(\pm\pi/2\) to that phase, making the two outputs orthogonal. Preparation before the unknown evolution and a calibrated joint measurement in that motional basis are extra controls.

The remaining experimental question is whether a specimen can supply two binary, phase-uncertain impulse ports while keeping its transverse motion and phase references inaccessible. A trapped-ion apparatus can test the underlying response and the loss of contrast with temperature. Its routine laser and electrode controls also enable the ordinary readouts above. Establishing an intrinsic packet advantage requires measuring the local bypass visibility, stability of the order fringe, component costs and the actual access to the motion in the same experiment.

[Check the recoil, rate conversion and packet counts](check_trapped_ion_gyro.py)
