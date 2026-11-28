# Reading the polarity of a spatial noise echo

Two sites receive a common prompt noise field and a second field that reaches the other site later. The sign of this delayed contribution is invisible to any two spin contacts with classically selected sites and times, at **every** sampling lag, including two visits to the same site. Coherently routing a spin through \(AB\) and \(BA\) reads the sign at **54.3945%** success in one shot, and over **95%** in 347 independent shots. **Two stationary probes with coherent early/late clocks match the one-shot success and reach 95% in 339 shots.** The advantage here is a measurement of coherence across two sampling histories. Transferring a common spin between sites is optional.

## A stationary spatial cross spectrum

Let \(U,V\) be independent, real, stationary zero-mean Gaussian fields with the same covariance \(K(\ell)\), variance \(v=K(0)\), and correlation support \([-L,L]\). At the two sites define

\[
 A(t)=[U(t)+V(t)]/\sqrt2,\qquad
 B_s(t)=[U(t)+sV(t-T)]/\sqrt2,\qquad s=\pm1,\quad T>2L .
\]

Both local auto-spectra equal \(S_K\) under either sign. With \(C_s(\ell)=\mathbb E[A(t)B_s(t+\ell)]\), the cross spectrum is \(S_K(\omega)(1+s e^{-i\omega T})/2\). The prompt and delayed peaks of \(C_s=[K(\ell)+sK(\ell-T)]/2\) have disjoint supports. Therefore \(|C_+(\ell)|=|C_-(\ell)|\) for every signed lag. The sought property is the relative phase, \(0\) or \(\pi\), of the prompt and echo contributions. Reversing the entire field at one site would reverse both contributions.

A continuous example is \(K(\ell)=v(1-|\ell|/L)_+\cos(\omega_0\ell)\). It is obtained by integrating independent white Gaussian in-phase and quadrature drives against a causal sinusoidal kernel of duration \(L\). Its two spectral peaks have sinc-squared envelopes. Finite spin gates integrate the field against the same fixed envelope at either site. A gate of width \(w\) extends the covariance support to \(L+w\), leaving the calculation intact for \(T>2(L+w)\) after calibrating the actual area variance. For example, a 100 kHz carrier, \(L=100\,\mu\mathrm{s}\), \(w=1\,\mu\mathrm{s}\) and \(T=250\,\mu\mathrm{s}\) satisfy these conditions. Tapped-delay RF hardware can implement a phase-inverting delayed path, and ordinary two-qubit cross spectroscopy is an established probe of propagation correlations. The isotropic hidden spatial frame, its refresh, and mutual coherence of the interrogations are further apparatus requirements. [Hardware delay and reflection-phase example](https://www.cs.cmu.edu/~andersoe/papers/if-scale-delay-wintech.pdf) · [Two-site noise cross spectroscopy](https://doi.org/10.1103/PhysRevA.94.012109) · [Experimental cross-spectral measurement](https://doi.org/10.1103/PRXQuantum.1.010305)

## Why classical choices of sites and times give zero information

An area \(a\) rotates the spin by \(R_{\mathbf n}(a)=e^{-ia\mathbf n\cdot\boldsymbol\sigma/2}\) at \(A\), and by the corresponding rotation about \(\mathbf m\) at \(B\). The **oriented** axes are perpendicular and jointly Haar rotated on each fresh packet. They are independent of the fields and fixed during the packet. Two reads of one site use the same axis. The ordinary receiver has arbitrary entangled probes, intermediate operations and quantum memory, and can choose its second site and waiting time from the first measurement. The sites supply complete spin contacts. There is no directional pilot or separate classical field record.

For two visits to one site the whole local field law is independent of \(s\). For different sites, condition even on the first *signed* area \(a\) and first oriented axis. Their joint law is sign independent. At any chosen lag, the second area is Gaussian with mean \(\rho_s a\) and variance \(v(1-\rho_s^2)\), with \(\rho_s=C_s(\ell)/v\) or \(C_s(-\ell)/v\) according to first site. If \(\rho_s\) changes sign between hypotheses, reverse both the second area and the unknown perpendicular axis. The axis conditional on the first is uniformly distributed in its perpendicular plane, and the spin gate is exactly unchanged. Thus the conditional **law of the second gate** agrees pointwise for every candidate lag. This also covers continuous first outcomes, adaptive waiting, same-site versus cross-site feedback, and simultaneous site-definite calls on two entangled probes. Independent fresh packets preserve equality under arbitrary coherent memory and joint final measurements. Equal priors then give exactly 50% success at every packet count. Coherent superpositions of different sampling schedules retain additional phase relations.

## Four amplitudes in a live route

At times 0 and \(T\), write \((a,b,c,d)=(A_0,B_0,A_T,B_T)\). Each variance is \(v\). The only nonzero off-diagonal covariances form the chain \(b-a-d-c\), with values \(v/2,\,sv/2,\,v/2\), respectively. Two balanced paths implement

\[
 W_0=R_{\mathbf m}(d)R_{\mathbf n}(a),\qquad
 W_1=R_{\mathbf n}(c)R_{\mathbf m}(b).
\]

With a maximally mixed spin, the route \(X\) mean is \(\mu_s=\mathbb E\,\mathrm{Re}\operatorname{Tr}(W_1^\dagger W_0)/2\). No spin readout is required. Put \(q=v/8,\ C_j=\cos(j/2),\ S_j=\sin(j/2)\). The fringe before averaging is

\[
 C_a C_b C_c C_d+S_a C_b S_c C_d
       + C_a S_b C_c S_d-S_a S_b S_c S_d .
\]

To average, expand each sine and cosine into the two half-angle exponentials. Their common Gaussian weight for signs \(\epsilon_i=\pm1\) is \(e^{-v/2}\exp[-q(\epsilon_b\epsilon_a+s\epsilon_a\epsilon_d+\epsilon_d\epsilon_c)]\). The three edge-sign products are independent fair signs under the uniform sum. Each cosine sum and each sine-weighted sum thus factors into three elementary hyperbolic functions, giving

\[
 \mu_s=e^{-v/2}\cosh q\,[1-2s\sinh^2 q],\qquad
 D=\frac{|\mu_+-\mu_-|}{2}=2e^{-v/2}\cosh q\,\sinh^2 q .
\]

At \(v=8\ln2\) the \(X=+1\) probabilities are \(507/1024\) and \(597/1024\) under the plus and minus hypotheses. Maximum-likelihood counting gives **81.1200%** success in 100 independent shots, **94.9937%** in 346 and **95.0050%** in 347. These figures use just the specified bit. Among equal prompt/echo powers its one-shot distance is maximized at \(v=5.36982\), yielding \(D=0.087956\), close to \(90/1024\) at the rational setting. Independent real-fringe visibility \(V\) multiplies \(D\) by \(V\), and an independent flagged erasure with survival \(\eta\) multiplies it by \(\eta\) per attempted shot.

## Ordinary interferometers and extra contacts

**Two stationary spin probes can use the same exposures.** Prepare their clocks in \((|\mathrm{early}_A,\mathrm{late}_B\rangle+|\mathrm{late}_A,\mathrm{early}_B\rangle)/\sqrt2\). Each spin starts maximally mixed and remains at its own site. Every history visits each site once and uses one contact per time. The joint clock coherence is

\[
 \mathbb E\!\left[\cos((a-c)/2)\cos((b-d)/2)\right]
 =e^{-v/2}\cosh[(2-s)v/8] .
\]

The measured clock-bit probabilities are \(552/1024\) and \(642/1024\). The one-shot distance equals the moving-spin value for every \(v\). Its different offset improves the 95% count to **339 independent shots** at \(v=8\ln2\). This arrangement requires early and late alternatives at both sites and coherent recombination. With independent local clock superpositions, the product of their two \(X\) results has the same expectation, although individual histories can put both contacts in the same time bin. A single probe in a coherent superposition of staying at \(A\) for both visits or at \(B\) for both has mean \(e^{-v/2}\cosh[(2+s)v/8]\) and also matches the distance. That last arrangement uses one site twice on each occupied history.

**Three site-definite contacts suffice.** At \(A(t)\), measure a Bell return using one Bell half. Send another Bell half successively through \(B(t+\delta)\) and \(B(t+\delta+T)\), then measure its Bell return. For \(0<\delta<L\), let \(c_0=K(\delta)/2\). The two signed Bell results have product mean \(e^{-3v/2}\cosh[c_0(1+s)]\). This identifies the sign when \(K(\delta)\ne0\). A classical field tap or a calibrated directional reference also changes the comparator. If the same field continues across packet boundaries, ordinary receivers can combine a two-read sum at \(A\) on one packet with a single read at \(B\) on the next. Refreshing only the hidden axes is insufficient.

Fresh waveform shots give independence. In the compact-support source, buffers between the raw sampling intervals of successive packets longer than \(T+L+w\) are also sufficient for independence, since all inter-packet Gaussian covariances then vanish. The delay and guard count toward elapsed time. An oscillator with decaying but nonzero correlation tails generally retains correlations through any finite wait. [Finite guards in a damped oscillator](finite-capture-and-reset.md)

The standard-library check expands explicit spin matrices, evaluates all four-dimensional Gaussian half-angle moments, and computes finite decision errors by exact integer binomial sums. [Spatial echo check](check_spatial_echo_sign.py)
