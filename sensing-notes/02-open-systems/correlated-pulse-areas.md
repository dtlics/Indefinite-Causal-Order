# Estimating a noise linewidth with two correlated spin rotations

A spin-½ quantum switch can resolve the strength of an anticorrelation between two magnetic pulse areas. At the working point below, one Bell pair and a binary order readout give **0.149601 units of Fisher information per pulse pair** about the covariance. Every definite-order receiver has at most **0.10501** for one pair, even with arbitrary input polarization, entangled ancillas and adaptive intermediate control. The bound for a coherent adaptive experiment on \(N\) independent pairs is **\(0.13833N\)**. This yields **over 8.14% more information** against the stronger comparator, or **at least 7.53% fewer pairs** at matched local precision before rounding to whole pairs. A separate single-pair decision below distinguishes two finite linewidths. These are model predictions with exact matrix certificates. [Proof and verifier](../supporting/correlated-rotations/certificate.md)

## What the pulses sample

Two fixed windows produce zero-mean jointly Gaussian areas \(\alpha,\beta\) with common known variance \(v\) and unknown covariance \(c\). A packet holds these two values, which drive the forward spin rotations

\[
 U_A=e^{-i\alpha\,\mathbf n\cdot\boldsymbol\sigma/2},\qquad
 U_B=e^{-i\beta\,\mathbf m\cdot\boldsymbol\sigma/2}.
\]

The specimen fixes the oriented angle \(\mathbf n\cdot\mathbf m=x\). The complete pair of axes takes a uniformly random common spatial rotation on each fresh packet, independently of the areas. Both routes see the same axes and stored values. Each party can use each entire spin-½ contact once. A chronological receiver may send different entangled probes into the two contacts, choose either order, manipulate the probe and its memory between contacts, and measure jointly. A switch coherently routes a single spin through both orders. The two delivered fields have classical correlations. Multiplying their separately averaged channels would erase the signal.

A concrete linewidth parameter is the decay rate \(\Gamma\) in \(c(\tau)=v e^{-\Gamma\tau}\cos(\omega\tau)\), the covariance of a stationary narrowband Gaussian field with two Lorentzian spectral peaks. Take \(v=2\ln2\), \(x=1/2\), \(\omega\tau=\pi\) and \(\Gamma\tau=\ln2\). Then \(c=-\ln2\) and \(dc/d\Gamma=\tau\ln2\). Multiplying every covariance information in this note by \((\tau\ln2)^2\) gives the linewidth information at known \(v,\omega,\tau\). If \(v\) must also be estimated, the three-flag efficient information for \(\Gamma\tau\) falls from \(0.07188\) to \(0.05377\). The certified linewidth comparison assumes calibrated pulse power. For finite-width acquisition windows the area covariance is the window-integrated field covariance and must be calibrated accordingly.

One possible realization would sample the waveform at two times and hold those values in separate, sealed spin-rotation elements. Both orders then access the same records without reversing the original sampling times. The comparison assumes no external waveform tap, no directional pilot, and no second use of a stored contact. Independent packets require independent excitation records or adequate separation on the correlation timescale. Two-qubit experiments have measured environmental cross spectra with calibrated control axes. They establish the sensing application, while the hidden common frame and coherent access to the captured field are additional implementation requirements here. [von Lüpke et al., experimental two-qubit noise spectroscopy](https://doi.org/10.1103/PRXQuantum.1.010305) · [Szańkowski et al., cross-correlation spectroscopy](https://doi.org/10.1103/PhysRevA.94.012109)

## Three outcomes carry the information

Prepare the sensing spin and a retained ancilla in a Bell state. Prepare the order control in \(|+\rangle\). At the output test whether the Bell state returned, and measure \(X\) on the order. The antisymmetric combination \((U_BU_A-U_AU_B)/2\) is traceless. Its action on half a Bell pair therefore always leaves the Bell-return subspace. The receiver can split two events that an ordinary sequential Bell-return measurement merges.

Write \(a=(1-e^{-v/2})/2\), \(t=(1-2e^{-v/2}+e^{-v}\cosh c)/4\) and \(s=e^{-v}\sinh c/4\). Here \(t=\mathbb E[\sin^2(\alpha/2)\sin^2(\beta/2)]\) and \(s=\mathbb E[\sin\alpha\sin\beta]/4\). Multiplication of the two Pauli rotations gives

| Outcome | Probability | At the working point | Derivative with respect to \(c\) |
|---|---|---:|---:|
| Bell returns | \(1-2a+(1+x^2)t-2xs\) | \(165/256\) | \(-35/256\) |
| Bell changes, order \(+\) | \(2a-2t+2xs\) | \(76/256\) | \(44/256\) |
| Bell changes, order \(-\) | \((1-x^2)t\) | \(15/256\) | \(-9/256\) |

The three derivatives sum to zero. The Fisher information \(F=\sum_i(p_i')^2/p_i\) is \(0.1496012759\). There is also an explicit finite-sample interpretation. At the design value \(c_0=-\ln2\), the estimate \(c_0+(NF)^{-1}\sum_{k=1}^N p'_{i_k}(c_0)/p_{i_k}(c_0)\) has mean \(c_0\), unit local slope, and variance \(1/(NF)\) for every \(N\). Every ordinary estimator with those same local unbiasedness conditions has variance at least \(1/(0.13833N)\). Estimation over an unknown wide linewidth range requires additional working points.

## A finite two-linewidth decision

Take equal priors on \(c_0-u\) and \(c_0+u\), where \(c_0=-\ln 2\). A choice \(u=(\ln2)/2\) tests Pearson correlations \(-3/4\) and \(-1/4\). They represent the finite linewidths \(\Gamma\tau=\ln(4/3)\) and \(\ln4\) at the same carrier, variance and capture delay. The three switched outcomes attain **56.0767%** correct in one pair. Every ordinary adaptive receiver achieves **at most 55.7285%**. At the endpoints \(u=\ln2\), perfect anticorrelation versus independent pulse areas gives **62.890625%** against **at most 62.1520%**. The independent endpoint is the broad-line limit of the fixed-half-period linewidth model.

For any fixed receiver its probability vector \(p(c)\) is affine in \(\cosh c,\sinh c\), as follows directly from the process matrix. Therefore \(p(c_0+u)-p(c_0-u)=2\sinh(u)\,p'(c_0)\) exactly. Its total variation distance is \(\sinh(u)\sum_i|p_i'(c_0)|\), bounded for ordinary receivers by \(\sinh(u)\sqrt{0.10501}\) using Cauchy–Schwarz with the probabilities at \(c_0\). The switched table gives \((88/256)\sinh u\), strictly larger. The optimal success for these observed data is half of one plus the distance.

## Readout errors and competing controls

One fixed binary decision survives simultaneous uncertainty in the signal and coupling angles. At the two finite linewidths above, allow ±1% pulse variance, ±5° carrier phase and ±0.5° relative axis angle. Even with an additional 1% of trials erased, the switched success probability is at least 55.7454% throughout the uncertainty range. The worst-case ordinary ceiling is 55.7285%. A second lag also separates carrier and linewidth derivatives for local estimation. [Uncertain carrier and pulse power](../supporting/correlated-rotations/uncertain-carrier.md)

Independent order-sign flips of probability \((1-V)/2\) mix the last two rows and leave the Bell-return event intact. At \(V=0.98\) the resulting information is \(0.1448631\). With an additional 4% independent flagged packet loss it is \(0.1390685\) per attempted pair, still above the ideal ordinary bound. At \(V=0.95\) the margin is small, \(0.1384458\) versus \(0.13833\). These numbers assume ideal Bell discrimination, known visibility and parameter-independent loss. They also bound the allowable extra cycle time for an information-per-time claim. At ideal readout the switched cycle may take at most \(0.1496013/0.13833\approx1.0815\) times the ordinary cycle to retain the certified gain.

An ordinary directional reference can be more valuable than coherent order here. Knowing the bisector line of the *current* axes suffices. Conjugating the second spin contact by a known \(\pi\) rotation about this line aligns the axes. Sending half a Bell pair through both aligned contacts gives return probability \((1+\mathbb{E}\cos(\alpha+\beta))/2\), independent of their absolute axis. The contrast is \(\mathbb{E}\cos(\alpha+\beta)=e^{-v-c}=1/2\) and information \(1/3\). A stable specimen that permits frame calibration, directly readable area records, coherent control over applying or omitting a contact, extra contacts, and receivers free to optimize lag or interaction strength all require new comparisons. The bounds are per fixed pair at the specified lag and exposure.

The simpler question “is the covariance \(+|c|\) or \(-|c|\)?” also has a different answer. At equal priors an ordinary sequential Bell return already attains the optimal one-pair discrimination probability \((1+|x|e^{-v}\sinh|c|)/2\), including comparison to a switch. The local linewidth result exploits the variation of both \(\cosh c\) and \(\sinh c\) as the anticorrelation strength changes. [Sign-discrimination proof and exact computation](../supporting/correlated-rotations/certificate.md)
