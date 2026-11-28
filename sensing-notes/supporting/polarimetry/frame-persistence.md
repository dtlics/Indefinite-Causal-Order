# How much orientation information can a polarization experiment tolerate?

For two elliptical quarter-wave retarders at 95% intensity transmission, a finite switch advantage survives some persistence of their common orientation. With two captures and a 5% probability that the second pair keeps the first frame, the switch still reduces mean squared error more than any definite-order receiver that measures each capture and adapts from its classical record. Conversely, **one sample-bypassing pilot photon polarized along the first film's signed eigenaxis lets an ordinary receiver beat the switched information per absorbed photon.** A polarization reference kept in the laboratory is useful only insofar as it identifies that material axis. [Fresh-pair certificate](../optical-dose/quarter-wave-dose.md) · [Numerical verification](check_frame_persistence.py)

## The finite experiment

The two Jones matrices are \(U_n=(I-i\,n\cdot\sigma)/\sqrt2\) and \(U_m=(I-i\,m\cdot\sigma)/\sqrt2\). The signal is their signed Stokes-axis overlap \(x=n\cdot m\). Give \(x=\pm h\) equal prior probability. The first pair receives a common Haar frame. At each subsequent boundary, independently keep the same frame with probability \(\epsilon\), or draw a new Haar frame. The receiver sees neither the frame nor the reset flag. Each capture allows one photon, one opening of each film, a lossless bypass, and arbitrary ancillas. A lost photon cannot be replaced within its capture. The per-film intensity transmission is \(\tau\). Across captures, the finite numerical result permits arbitrary classical feedback.

The switched Bell receiver reports probabilities \(\tau^2(1-x)^2/4,\ \tau^2(1+x)/2,\ \tau^2(1-x^2)/4,\ 1-\tau^2\). They depend only on \(x\). Each switch result therefore has the same independent distribution conditional on \(x\), for **every** frame history, including a fixed frame. Write \(S=E[(E[\operatorname{sign}(x)\mid{\rm data}])^2]\). The reduction from the prior mean squared error is \(h^2S\). The table compares this reduction divided by \(h^4\), at \(h=0.025,\ \tau=0.95\). Each protocol has the same number of pair openings. Its sample dose per capture is at most \(1-\tau^2\), attained by the switch.

| Captures | Persistence probability | Switch | Ordinary upper bound | Largest persistence certified by this bound |
|---:|---:|---:|---:|---:|
| 2 | 5% | 2.70409 | 2.64873 | 9.32% |
| 4 | 2% | 5.39908 | 5.32575 | 3.90% |
| 6 | 2% | 8.08506 | 8.08306 | 2.03% |

For the upper bound, reveal the reset pattern and the rotation of every run containing more than one pair. Choose local coordinates \(n=e_z,\ m=\sqrt{1-x^2}\,e_x+xe_z\) before applying that rotation. The extra data are independent of the signal. Given the pattern, a frame used only once is fresh. For any ordinary measurement on such a capture, let \(\bar p=(p_++p_-)/2\) and \(z=(p_+-p_-)/(p_++p_-)\) for the two hypotheses. The fresh certificate bounds \(\sum\bar p z^2\) by

\[
A_{\rm fresh}=\frac{h^2}{1-h^2}\frac{11}{16}\tau(1+\tau).
\]

Indeed, if the probability of entering the first film is \(u\), at most \(1-(1-\tau)u\) can enter the second, so their sum is at most \(1+\tau\). For a revealed repeated frame only the second film depends on the label. Its two relative Jones eigenphases have cosine \(1-h^2\). Moving scalar loss before the ideal rotation, the real overlap between the two output purifications is at least \(1-\tau h^2\), even on a coherent bypass. Consequently \(\sum\bar p z^2\le A_{\rm known}=1-(1-\tau h^2)^2\). Here \(1-\sum\bar p z^2=\sum 2p_+p_-/(p_++p_-)\) is at least the squared classical root affinity, which in turn is at least the squared purification overlap.

If the current posterior sign mean is \(b\), the next mean is \((b+z)/(1+bz)\). Its conditional variance increment is \((1-b^2)^2\sum\bar p z^2/(1+bz)\le(1+|b|)A\). Thus for each revealed pattern iterate \(S\gets S+(1+\sqrt S)A\), starting at zero and using the appropriate bound at each capture. Average over the independent repeat flags. The switch column is the exact likelihood sum over all readouts. The percentages are sufficient persistence thresholds for this bound. They quantify a small finite effect, and do not establish a separation against coherent memory spanning captures.

For any protocol, including arbitrary coherent memory, a separate transfer is available if a genuinely multipair fresh-frame converse is known. The event that every frame is refreshed has probability \(q=(1-\epsilon)^{N-1}\). The ordinary Bayes risk for any nonnegative loss is at least \(q\) times the best fresh-frame risk, by conditioning on this event. For any chosen tester the output state also lies within trace distance \(1-q\) of its completely refreshed state. These transfers require hypotheses to share the same frame law. [Original limits of the one-pair certificate](../optical-dose/quarter-wave-dose.md)

## One signed axis is enough for an ordinary readout

Suppose a classical pilot reports a unit vector \(u\) at angle \(\alpha\) from \(n\). Conditional on \(\alpha,n\), its azimuth is uniform relative to \(m\). Write \(C=E\cos\alpha,\ a=E\cos^2\alpha,\ b=(1-a)/2\). An ordinary photon visits only the second film. Its surviving Bell state is the Jones operator \(U_m\) written as a normalized vector. Measure the two projections onto \((|I\rangle\pm|-i\,u\cdot\sigma\rangle)/\sqrt2\), using normalized operator vectors, and their complement. Conditional on the actual \(u,m\), the two probabilities are \((1\pm u\cdot m)^2/4\). Averaging uses \(E[u\cdot m]=Cx\) and \(E[(u\cdot m)^2]=b+(a-b)x^2\). On surviving the film,

\[
F(0)=\frac{2C^2}{1+b},\qquad
\frac{\text{two-point risk reduction}}{h^4}
=\frac{2C^2}{1+b+(a-b)h^2}.
\]

Multiply by \(\tau/(1-\tau)\) for the rate per sample absorption. At \(\tau=.95\), an exact classical direction gives **38** local information per absorbed photon. The switched Bell receiver gives **13.8846**. For a fixed cone half-angle \(\alpha\), the ordinary receiver wins if \(\cos^2\alpha>9\tau/(8+11\tau)\), or \(\alpha<47.10^\circ\) in the signed, positively correlated case. This number is a fixed tilt with uniform azimuth. For distributed tilts use the two moments above. A known preferred laboratory direction can replace the pilot if the material's \(n\) has the specified cone about it and \(m\) has uniform conditional azimuth about \(n\). In that case the ordinary receiver needs no additional photons.

A physical polarization token offers an even simpler experiment. Let one external photon have polarization \((I+s\,n\cdot\sigma)/2\), where \(s\) is its signed degree of polarization along the material axis. Use that photon as the probe. Put a fraction \(f\) of its intensity through the second film and the remainder through a bypass. Since \(\operatorname{Tr}(\rho U_m)=(1-isx)/\sqrt2\), a phase-quadrature measurement at the output ports gives

\[
p_\pm=(1-f+f\tau)/2\ \pm\ s\sqrt{f(1-f)\tau/2}\,x,\qquad
p_{\rm abs}=f(1-\tau).
\]

The information per absorbed sample photon is \(2s^2\tau(1-f)/[(1-\tau)(1-f+f\tau)]\). This also equals the finite two-point risk reduction per \(h^4\) per absorbed photon since the probabilities are linear in \(x\). At \(f=1/2,\ \tau=.95,\ s=1\), the ordinary value is **19.4872**. Even \(s>0.8441\) suffices for a local advantage over the switched Bell receiver. This comparison prices sample absorption. The ordinary trial uses only one film and may need more launches to spend a given dose. Producing the tagged polarization by probing the sample would add those contacts and their dose.

## What the fiber evidence supports

Relative eigenaxis orientation is a physical observable. Park and colleagues recovered relative optic-axis directions in fiber-based polarization-sensitive optical coherence tomography. Their measured reference-surface and deeper-sample Jones matrices shared an output-path similarity transform after calibration. For example, \(M_S=F_{\rm out}SF_{\rm in}\) and \(M_I=F_{\rm out}F_{\rm in}\) give \(M_S M_I^{-1}=F_{\rm out}SF_{\rm out}^{-1}\). This normalized tomography record is already an ordinary sensing route. A one-way drifting fiber placed after a sample instead outputs \(F_{\rm out}S\). It does not implement a pair of conjugated sample gates on the signal photon. [Park et al., relative optic-axis imaging](https://pmc.ncbi.nlm.nih.gov/articles/PMC2693253/)

Measurements on a 127-km buried fiber support a temporally correlated polarization-drift model. Xavier and colleagues demonstrated polarization tracking with multiplexed references, including a two-reference experiment with a response below 10 ms. For a proposed retarder specimen, the missing physical quantities are the conditional distribution of the two axes, the frame correlation across capture intervals, and the alignment information available from reference light without traversing the specimen. The cited demonstrations establish feasible calibration and drift mechanisms. A passive source that refreshes a common, nearly isotropic frame on the required timescale while keeping the relative angle fixed has yet to be identified here. [Measured fiber drift](https://doi.org/10.1038/srep21217) · [Two optical reference states](https://arxiv.org/abs/0710.4093) · [Continuous compensation under imposed stress](https://arxiv.org/abs/0905.0394)
