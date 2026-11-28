# Reading the logarithmic phase of a laboratory horizon

Rozenman and colleagues propagated a tailored surface-water wave and measured its envelope amplitude and phase near a phase-space horizon. Their example with dimensionless inverted-oscillator energy \(\epsilon=0.25\) focused at 10.4 m. The observable is the coefficient of a logarithmic phase on one side of the horizon. A dilation interferometer can measure that coefficient, and an ordinary transform of the wave field can extract more information from the same prepared mode. [Laboratory experiment, Fig. 3 and Methods](https://doi.org/10.1038/s42005-024-01616-7)

## Readout on a finite aperture

Let \(x>0\) denote the calibrated normal coordinate measured from the horizon. Remove the known quadratic propagation phase. The ideal profile on the positive side is proportional to \(x^{-1/2}e^{i\epsilon\log(x/x_0)}\). For a calculation with a finite measurement window, retain \(a\le x\le b\) and normalize one excitation in that window. Let \(L=\log(b/a)\) and \(u=\log(x/a)\). Multiplication by \(\sqrt{x}\) accounts for the change of measure from \(dx\) to \(du\). The normalized wave in \(u\) is

\[
g_\epsilon(u)=L^{-1/2} e^{i\epsilon u},\qquad 0\le u\le L.
\]

Ordinary Fourier measurement of \(u\), equivalently a Mellin-mode measurement on \(x\), gives a translated squared-sinc distribution. Its classical Fisher information is exactly \(4\operatorname{Var}(u)=L^2/3\), the pure-state quantum Fisher information. To see attainability, center the interval before taking the transform. Its amplitude is then real apart from an outcome-independent phase convention for differentiation, and Parseval's identity gives four times the squared norm of \((u-L/2)g_\epsilon\). At the classical wave level the experiment already measures a complex envelope. With circular white additive readout noise of variance \(N_0\) per orthonormal complex mode, signal energy \(E\) in the window and an unknown global phase, the information in the full complex waveform is \(2(E/N_0)\operatorname{Var}(u)\). Inferring the tank's precision would require its noise covariance and actual window.

## What an order comparison measures

In a phase-contact model write \(U_\epsilon f(x)=e^{i\epsilon\log(x/a)}f(x)\) and let \(D_s f(x)=e^{-s/2}f(e^{-s}x)\) be a calibrated dilation. Their commutation phase is \(\epsilon s\), so the switch gives a clean route phase if both histories stay inside the aperture. A chronological receiver can implement the identical transformation with a controlled dilation before the single unknown phase contact on one branch, and after it on the other branch. With one public phase contact and a known dilation, this reproduces the joint target–route output even with ancillas or downstream collective measurements. Two arbitrarily narrow packets at opposite aperture edges also approach the single-contact Fisher supremum \(L^2\) if the input can be shaped. This extra input control changes the prepared-mode model above.

The water-wave source supplies a prepared mode. An ordinary controlled dilation of that mode measures the overlap \(\langle g_\epsilon|D_s g_\epsilon\rangle=(1-s/L)e^{-i\epsilon s}\) for \(0\le s\le L\). Keeping only the route bit gives local information \(s^2(1-s/L)^2\), maximized at \(s=L/2\). An instrument that flags membership in the common log-coordinate interval succeeds with probability \(1-s/L\). Keeping the accepted route bit and the flag gives \(s^2(1-s/L)\) per original packet, maximized at \(s=2L/3\). Both limits include the aperture cost. A material supplying two unknown boxes, one of which changes scale by an uncalibrated amount, would require a different comparison.

## How truncation changes the sign-of-momentum statistic

For the unbounded ideal power law the two signs of the Fourier momentum in \(x\) have probability difference \(\tanh(\pi\epsilon)\). A finite aperture rounds this curve. The sign operator has kernel \(i\,\mathrm{PV}[1/(x-y)]/\pi\) for the Fourier convention \(e^{-ikx}\). Inserting the normalized finite mode and integrating over the difference \(r=\log(x/y)\) gives

\[
S_L(\epsilon)=\frac1\pi\int_0^L\left(1-\frac rL\right)\frac{\sin(\epsilon r)}{\sinh(r/2)}\,dr,
\qquad F_{\rm sign}=\frac{(\partial_\epsilon S_L)^2}{1-S_L^2}.
\]

For an **illustrative** aperture ratio \(b/a=16\) and \(\epsilon=0.25\), the sign contrast falls from the infinite-window value **0.65579 to 0.20723**. These numbers benchmark an explicitly clipped and dechirped mode. The experiment extracted transmission and reflection from separate fits to propagated wave amplitudes. Its particular preparation truncation and fit should be modeled before comparing experimental coefficients to this curve. [Experiment, Fig. 4 and discussion of truncation](https://elib.dlr.de/204660/1/s42005-024-01616-7.pdf)

| Readout of one window-normalized excitation | Local Fisher information at this example |
|---|---:|
| Ordinary log-coordinate Fourier measurement | 2.56242 |
| Two-path dilation, with common-interval acceptance flag | 1.13885 |
| Ordinary sign of the physical Fourier momentum | 0.68289 |
| Two-path dilation, route bit alone | 0.48045 |

For the binary hypotheses \(\epsilon=\pm0.25\), the two normalized modes have overlap magnitude \(\left|\operatorname{sinc}(0.25L)\right|=0.9218263\), using \(\operatorname{sinc}(z)=\sin z/z\). An ideal ordinary receiver retaining the full modes and making a collective measurement reaches **95.639%** equal-prior success in 11 independent packets. The optimal ten-packet success is **94.824%**. These resource counts apply to a quantized mode with the stated aperture and lossless readout. The water-tank measurements used classical waves. [Numerical verifier](check_log_horizon.py)
