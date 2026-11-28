# Detecting a weak spectral line in a multimode Wilson loop

A single second of routed measurements can distinguish a quiet loop from a line **anywhere from 8 to 39 Hz** at 95% sensitivity and 95% specificity in the model below. It takes **18,500 launches** with 80% survival and 90% visibility. If the source frequencies are integers in hertz, **17,500 launches** identify the correct one of 32 bins, with at most 5% error for every amplitude and phase in the specified range. The lower bound for an ideal 16-mode receiver committed to a spatial order is **64,199 launches** at any preassigned sampling times. Even if it can choose sampling times classically based on earlier results, it needs **32,100**. The gain comes from observing a waveform encoded in the transport around a loop. A conventional interferometer traversing the same two full routes obtains the same data.

## The source, the clock and the observable

During packet \(j\) the early links at sites \(A,B\) are \(X_j,Y_j\). The late links are \(Z_jY_j^\dagger,Z_j H_j X_j^\dagger\). The three masks are fresh independent Haar matrices in \(U(d)\). The rotation \(H_j\) has equal numbers of eigenvalues \(e^{i\theta_j}, e^{-i\theta_j}\) in a fresh hidden eigenbasis, so \(d\) is even. A weak time-dependent retardance perturbs a calibrated bias,

\[
 \theta_j=\pi/2+s(t_j),\qquad
 s(t)=A\cos(2\pi f t+\phi),\qquad .10\le A\le .12 \ {\rm radians}.
\]

The null has \(A=0\). The phase is arbitrary, remains coherent for the one-second observation, and need not be known to the receiver. The two traversals \(A_E B_L\) and \(B_E A_L\), written in visit order, have output matrices \(Z_jH_j\) and \(Z_j\). Interfering them on a balanced route gives the real fringe \(w_j=\cos\theta_j=-\sin s(t_j)\). Code a surviving count as its reversed detector sign \(Y_j=\pm1\), and a flagged loss as \(Y_j=0\). With signal-independent survival \(\eta=.8\) and visibility \(V=.9\), \(\mathbb E Y_j=\eta V\sin s(t_j)\), \(\mathbb E Y_j^2=\eta\). Conditional independence of losses and counts across launches is assumed; any stationary angle or detector offset must be calibrated for this test. The real fringe holds even for a fixed pure input mode because \(H_j+H_j^\dagger=2\cos\theta_j I\). [Loop model and access requirements](../03-models/noncentral-wilson-sensing.md)

## Three finite decisions

Space \(N\) launches uniformly at \(t_j=(j-(N-1)/2)/N\) seconds, \(j=0,\ldots,N-1\). For each test frequency \(u\) and one of 16 phases \(\psi=2\pi l/16\), form \(S=\sum_jY_jh_j\) with \(h_j=\cos(2\pi u t_j+\psi)\). Report quiet if every score is below threshold. Otherwise report the frequency of a highest score. A quarter-hertz bank contains 125 test frequencies including the two endpoints.

| Frequency promise and decision | Launches | Score threshold | Worst-case error guarantee |
|---|---:|---:|---|
| Integer 8–39 Hz, identify the bin or report quiet | 17,500 | 380.042 | False alarm ≤2.5%, wrong or missed bin ≤5% |
| Any frequency in 8–39 Hz, detect presence | 18,500 | 403.793 | False alarm ≤5%, miss ≤5% |
| Any frequency in 8–39 Hz, locate within 1 Hz or report quiet | 66,000 | 1,761.790 | False alarm ≤2.5%, missed or mislocated line ≤5% |

The table rounds each exact cutoff upward by less than .001, inside the margins verified below. Counts include every loss. These are sufficient sample sizes for explicit tests. For continuous frequencies no finite record can uniformly differentiate two candidates of arbitrarily small separation.

**Finite-sample calculation.** Put \(g=\eta V\), \(a=.10,\ A_* =.12,\ R=A_*^3/6\), \(b=1+g\sin A_*\). Since \(|\sin x-x|\le |x|^3/6\), the nonlinear error in any mean score is at most \(NgR\). For integer frequencies, \(\sum h_j^2=N/2\) and distinct bins are orthogonal. The nearest phase lies within \(\pi/16\). Its mean is at least \(N g[a\cos(\pi/16)/2-R]\), and each wrong-bin mean is at most \(NgR\).

For a continuous tone the nearest frequency is within \(1/8\) Hz. Write \(D_N(x)=\sin(\pi x)/(N\sin(\pi x/N))\), with continuous value 1 at zero. The average of two real templates is

\[
 \tfrac12 D_N(f-u)\cos(\phi-\psi)+\tfrac12 D_N(f+u)\cos(\phi+\psi).
\]

Throughout the band \(|D_N(f+u)|\le B=1/[N\sin(16\pi/N)]\), and \(\sum h_j^2\le N(1+B)/2\). The nearest-template mean divided by \(N\) is at least \(g\{a[\operatorname{sinc}(\pi/8)\cos(\pi/16)-B]/2-R\}\), where \(\operatorname{sinc}(x)=\sin(x)/x\). For a candidate at least 1 Hz from the true line, \(|D_N(f-u)|\le C=1/[N\sin(\pi/N)]\), so its mean divided by \(N\) is at most \(g[A_*(C+B)/2+R]\).

Each score is a sum of independent variables with total variance at most \(\eta\sum h_j^2\) and centered absolute bound \(b\). In either tail Bernstein's inequality gives excess probability at most \(e^{-L}\) beyond the width

\[
 t(L)=bL/3+\sqrt{(bL/3)^2+2\eta L\sum h_j^2}.
\]

For presence choose threshold \(t(\ln(2000/.05))\) and allow a miss width \(t(\ln(1/.05))\) at the nearest template. For identification use the upper bound on a wrong-template mean plus \(t(\ln(K/.025))\), \(K=512\) or 2000, and allow a miss width \(t(\ln(1/.025))\). A union bound over wrong scores plus the one nearest-template miss gives the risks in the table. For instantaneous sampling these certificates first hold at 17,182, 18,386 and 65,880 in the three respective cases. The rounded table also covers a rectangular 5 µs gate averaging the physical angle before the rotation. The amplitude acquires a factor \(\operatorname{sinc}(\pi f\,5{\rm\ \mu s})\); the maximum attenuation over the band is \(6.26\times10^{-8}\). This assumes the eigenbasis and link matrices are held through each gate. [Reproduce the bounds, thresholds and kernel checks](check_wilson_spectrum.py)

## An unknown static bias of up to 23 degrees

The experiment can dispense with precise bias calibration. Let \(\theta_j=\pi/2+\beta+s(t_j)\), where the same unknown \(\beta\in[-.4,.4]\) radians is present throughout the observation. Replace each template by \(h_j-\bar h\), using its known time average over the sample grid. Under every quiet hypothesis the score then has exactly zero expectation, including when the two output ports have unequal mean counts from the bias.

| Decision with unknown bias | Launches | Score threshold | Worst-case error guarantee |
|---|---:|---:|---|
| Identify the correct integer bin in 8–39 Hz or report quiet | 27,000 | 527.683 | False alarm ≤2.5%, missed or wrong bin ≤5% |
| Detect a line anywhere in 8–39 Hz | 25,500 | 474.558 | False alarm ≤5%, miss ≤5% |

These figures include the 5 µs rectangular exposure, \(\eta=.8\) survival and \(V=.9\) visibility, the same 16 modes, modulation amplitudes, sampling clock and unknown phase. The ideal-gate certificates first hold at 26,555 and 25,225 launches respectively. The peak ideal fixed-order lower bound of 32,100 still applies, since the allowed offsets include zero.

The alternative obeys \(\sin(\beta+s)=\sin\beta+s\cos\beta+r\), with \(|r|\le R_\beta=\sin(.4)A_*^2/2+A_*^3/6\). The minimum linear response is therefore \(\cos(.4)\) times the on-bias response. On the integer grid \(\bar h=0\) identically. On the quarter-hertz grid, every in-band sinusoid has time average of absolute value at most \(U=1/[N\sin(8\pi/N)]\). Centering changes any linear overlap divided by \(N\) by at most \(U^2\). The residual mean for a centered score is bounded by \(gNR_\beta(1+U)\). Its variance bound stays at \(\eta\sum h_j^2\) because centering reduces the sum of squares. Use centered increment bound \((1+U)[1+g\sin(.4+A_*)]\) in the same finite-sample calculation, taking \(U=0\) for the integer bank. The finite gate multiplies only the sinusoidal amplitude by its stated sinc factor. A bias that drifts within the record can itself create spectral power; the bounds here assume a constant offset. [Numerical verification](check_wilson_spectrum.py)

## What an ideal receiver can do with a definite spatial order

Allow arbitrary registers, ancillas, local feedback, coherent early/late scheduling, adjoints, bypasses and both contacts in the same opening. Every occupied history of a packet can use each site once, with its first site chosen classically before contact. If the waveform times are preassigned, packets may overlap and their four-link contacts can be interleaved. Along any preassigned waveform path \(s_j(\lambda)\) the [interleaved channel bound](../supporting/response/interleaved-holonomy.md) gives \(F_\lambda\le 4d^{-2}\sum_j(\partial_\lambda s_j)^2\) when \(|s_j|<\pi/2\). Thus the Bures angle from quiet to a line is at most \(\sqrt{\sum_j s(t_j)^2}/d\) by taking the straight amplitude path. A decision with sensitivity and specificity both at least 95% requires trace distance at least .9, hence angle at least \(\arcsin(.9)\).

- For any preassigned times and any fixed candidate frequency, average \(\sum_j\cos^2(2\pi f t_j+\phi)\) over \(\phi\). Its value is \(N/2\), so at least one phase costs \(N\ge 2d^2\arcsin^2(.9)/a^2\). This also holds for preassigned randomized times independent of the signal, by retaining the schedule as a classical register. For \(d=16\) the result is **64,199**. Giving the receiver a single candidate frequency only makes the lower-bound problem easier.
- Even if each sampling time is chosen classically before its packet, a source with peak mean \(\sin a\) against the neutral mean 0 can simulate the chosen times for any fixed candidate tone and phase. Multiply the occupied late \(B\) link by an unrecorded random sign of expectation \(w(t)/\sin a\). The real-mean link reduction gives exactly the physical process at every requested time under either hypothesis. This adapter preserves a definite first site and can act on interleaved packets. The peak-source bound requires **32,100** launches. For fully completed consecutive packets, the [finite overlap recurrence](../supporting/response/fixed-order-holonomy.md) strengthens this to **33,960**. A device offering a coherent superposition of different waveform sampling times would have an additional input port.

**Two stations without communication during a packet.** The entire ideal experiment is equivalent to a classical erasure of probability \(1-p\), \(p=d^{-2}\), followed on success by a bit of mean \(w(t)\). Arbitrary shared entanglement and joint final readout are included. For a fixed frequency grant even its value to the experimenter, and let \(P_0,P_\phi\) denote the neutral and signal records. Under the neutral process, every adaptively selected time is independent of the unknown phase. The conditional relative entropy under the null per packet is \(p[-\ln\cos(a\cos(2\pi f t+\phi))]\). By the classical chain rule and phase averaging, some \(\phi\) obeys

\[
 D(P_0\Vert P_\phi)\le Np\,c(a),\qquad
 c(a)=\frac1{2\pi}\int_0^{2\pi}-\ln\cos(a\cos x)\,dx.
\]

The test output alone has relative entropy at least \(.9\ln19\) if both errors are at most .05. Since \(-\ln\cos x\) has a positive even Taylor series for \(|x|<\pi/2\), \(c(a)\le-\tfrac12\ln\cos a\). This already requires **270,907** ideal stationary packets; bounding the integral by its positive series gives **271,020**. The argument allows feedback across completed independent packets and a classical waveform clock. It bounds signal detection with unknown phase even before requiring a frequency estimate. [Stationary channel equivalence](../supporting/response/four-link-holonomy.md)

**Cost of the unknown frequency at uniformly spaced times.** On the same uniform clock as the routed spectral bank, the ideal stationary detector needs **at least 329,541 launches**. To see the frequency penalty directly, mix the \(M=32\) signal bins uniformly with independent uniform phase. For two independent draws \((k,\phi),(l,\psi)\) from this prior, write \(w_j,w'_j\) for their bit means. The erasure likelihood under the null gives

\[
 1+\chi^2(P_{\rm mix}\Vert P_0)
   =\mathbb E_{k,l,\phi,\psi}\prod_j(1+p w_jw'_j)
   \le \frac{e^e I_0(x)+(M-1)\cosh e}{M},\qquad
 x=Npa^2/2,\quad e=Np(a^4/3+a^6/36).
\]

Indeed \(\prod_j(1+pw_jw'_j)\le\exp(p\sum_jw_j w'_j)\). Replacing the two sines by linear angles changes its exponent by at most \(e\). For distinct bins the linear cross term is zero. Shifting one phase by \(\pi\) reverses the full exponent, giving the tighter \(\cosh e\). For coincident bins the linear exponent is \(x\cos(\phi-\psi)\), whose exponential averages to \(I_0(x)\), the modified Bessel function. A valid uniform detector requires mixture trace distance at least .9, hence \(\chi^2\ge4(.9)^2\); the displayed upper bound is too small through 329,540. This calculation fixes the uniformly spaced times. The preceding 271,020 lower bound permits them to adapt.

## How much information one completed packet can give about a frequency label

There is also a frequency-count penalty for a general receiver with fixed spatial order when it must finish each packet before starting another. Write \(h(q)=-q\ln q-(1-q)\ln(1-q)\). For \(M\) equiprobable frequency labels tested at amplitude \(a\), error at most \(\delta\) requires

\[
 N\ \ge\ \frac{\ln M-h(\delta)-\delta\ln(M-1)}{f_p(\sin^2a)},\quad
 f_p(u)=h(p)-h\!\left(\frac{1-\sqrt{(1-2p)^2+4p(1-p)u}}2\right).
\]

To see this, the single-packet dilation gives signal-independent maps \(R,L,S\) with \(L^\dagger S=0\), \(S^\dagger S\preceq pI\), and \(J=R\oplus(L+S)\) an isometry. Let \(\Pi\) select the range of \(S\) in the second summand. The neutral experiment pinches \(J\rho J^\dagger\) across \(\Pi,I-\Pi\); a signal multiplies the surviving coherence by \(w\) before identical output processing. The pinched signal equals the pinched neutral. Relative entropy to a pinched reference splits into the cost of this coherence and the relative entropy between pinched states, which is at most the input relative entropy. For a pure input (including any reference) the former cost is \(f_q(w^2)\), where \(q=\operatorname{Tr}(\Pi J\rho J^\dagger)\le p\). Purification gives the same upper bound for mixed inputs. The function \(f_q(u)\) is the conditional entropy of a classical binary label of prior \(q\) encoded in two pure environmental states of overlap \(\sqrt u\). Concavity in the prior and symmetry make it nondecreasing on \(0\le q\le1/2\); the expression is also nondecreasing in \(u\). Thus each complete packet adds at most \(f_p(\sin^2 a)\) nats to relative entropy against the common neutral experiment, even with different signal and neutral input memories and classically chosen times. Summing, taking the label average and applying Fano's inequality proves the bound. For \(M=32,\ d=16,\ \delta=.05\) it gives **14,281** launches. Its value is its explicit dependence on \(M\); the binary power lower bound above is stronger at these parameters. [Complete-packet dilation](../supporting/response/fixed-order-holonomy.md)

## Laboratory resources

The continuous presence test requires 18,500 independently refreshed 16-mode packets per second and two occupied traversals per launch. Every packet has four available link-time openings, matched forward and inverse mixers, and a phase-coherent readout of both complete trajectories. Its packet spacing is 54.1 µs; the 5 µs example leaves the remaining time for propagation, switching and refresh. These are required settings and rates for the stated one-second design. Published optical transport experiments established access to reversed noncommuting paths. Realizing these particular fresh masks, matched return links, rates, losses and signal encoding together remains an experimental requirement. A link transpose, live mask settings, an independent port exposing the bare retarder, or reusable masks could improve another receiver. A bright probe traversing both routes also senses this line; input photons, exposed packets and physical observation time must be reported separately. [Yang et al., optical reversed-path experiment](https://doi.org/10.1126/science.aay3183) · [Full-route and calibration alternatives](../03-models/noncentral-wilson-sensing.md)

The spectral bank here is computed from an ordinary sequence of counts. Allen, Machado, Chuang, Huang and Choi study a different access model in which a controlled quantum sensor digitizes a weak field into a coherent computational oracle. The shared physical question is whether a line is present at unknown frequency. The proven resource saving here concerns access to its loop-encoded amplitude. [Quantum Computing Enhanced Sensing](https://arxiv.org/abs/2501.07625)
