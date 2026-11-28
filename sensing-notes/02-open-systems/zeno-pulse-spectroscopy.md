# Two noisy polarization pulses and the Zeno correlation test

A single polarized photon can extract all the one-pair information about whether two calibrated weak rotation kicks tend to agree or oppose. For the 4° kicks used by Virzì and colleagues, the best single-pair success in distinguishing their $C=0.4$ and $C=-0.6$ settings is **50.4842%**, including receivers that coherently switch the two rotations. More strongly, adding a reference qubit to an ordinary chronological receiver lets it reproduce the **entire output state family** of any fixed one-pair switched protocol as the correlation varies. The optimal Fisher information and the integrated-drive example below quantify which improvements remain possible by changing pulse area, readout or filtering. [Virzì et al., *Physical Review Letters* (2022)](https://doi.org/10.1103/PhysRevLett.129.030401)

## Optical measurement and statistical question

The experiment used seven polarization-rotation stages programmed with signs $s_j=\pm1$. The next rotation had the same sign with probability $(1+C)/2$. Intervening polarizers changed the survival of horizontal polarization. In that apparatus, positive temporal correlations were associated with measurement-induced suppression of decay and negative correlations with enhancement. We ask a narrower spectroscopy question: distinguish correlations from **two** signed rotations, with one passage through each. The seven-stage experiment measured survival with and without interventions. Our two-stage precision figures are model predictions for a different readout.

For a stationary fair sign pair write $p_C(s,t)=(1+Cst)/4$. The physical qubit rotations are $U_s=\exp(i s g P)$ and $V_t=\exp(i t h Q)$, where $P,Q$ are known Pauli axes. Here $g,h$ are the integrated rotation angles in the unitary exponent. Both circuits get arbitrary known external rotations and one use of each full pulse. The two signs are the only shared randomness. Loss flags count as outcomes. A real-time source supplies successive samples at their actual times. Treating the samples as named devices that can be reordered requires that their assigned values be held in the two devices. For the same-axis signal, the two sample unitaries commute on every realization.

### An optimal single-probe measurement

Align the pulse axes by a calibrated qubit rotation, initialize a state perpendicular to the common axis and measure its return. With $S=\sin(2g)\sin(2h)$ and $L=\cos(2g)\cos(2h)$, the return probability is $(1+L-CS)/2$. A known intervening sign flip changes the last sign. The two probabilities for $C_0,C_1$ differ by $|C_1-C_0||S|/2$, so the optimal equal-prior success is

$$
P_{\rm opt}=\tfrac12+\tfrac14|C_1-C_0|\,|\sin(2g)\sin(2h)|.
$$

The optimum has an explanation independent of polarization. For arbitrary two binary channels at each port let $d_A=\|\mathcal A_+-\mathcal A_-\|_\diamond/2$ and define $d_B$ likewise. For any deterministic, multilinear higher-order protocol using each port once, the maximum output trace distance is $|C_1-C_0|d_A d_B/2$. Indeed each local difference can be written $d_A(\Phi_+-\Phi_-)$ for normalized quantum channels $\Phi_\pm$, by the diamond-norm characterization of a trace-annihilating map. Expanding the protocol's output difference gives four normalized states; the triangle inequality gives the bound. Applying each channel to its own optimal probe and reporting the parity of the two Helstrom readouts attains it. For the signed rotations $d_A=|\sin(2g)|$ and $d_B=|\sin(2h)|$, and the one-photon readout above attains it directly. Unconditional outcome probabilities are essential in this comparison. [Regula, Takagi and Gu, Theorem 3](https://doi.org/10.22331/q-2021-08-09-522) · [Hayashi, Hashimoto and Horibe on minimum-error comparison of two known states](https://doi.org/10.1103/PhysRevA.97.052323)

## Why a chronological receiver can reproduce the switched output

Fix any normalized one-pair tester, its input and its external controls. Purify the tester so that its conditional output for signs $s,t$ is a vector. Linearity in the inserted gate amplitudes gives

$$
|\psi_{st}\rangle=v_0+st\,v_{st}+s\,v_s+t\,v_t .
$$

The respective norms are $|\cos g\cos h|$, $|\sin g\sin h|$, $|\sin g\cos h|$, $|\cos g\sin h|$. Each coefficient is its indicated scalar times the normalized output obtained on substituting either identity or the known Pauli for each gate. Conditional on hidden parity $z=st$, averaging over $s$ eliminates interference between two groups. The result is a sum of projectors onto $v_0+zv_{st}$ and $v_s+zv_t$. Normalization for both values of $z$ gives opposite real overlaps in the two groups.

An ordinary receiver prepares a pair of qubits in a Bell state, keeps one as a reference, and passes the other through the pulses in fixed order. It can choose the relative axes by inserting known rotations. Under the usual Bell-state matrix representation the even group is spanned by $I,QP$ and the odd group by $P,Q$. These spaces are orthogonal since $QP$ has a scalar part and a Pauli part normal to both axes. The receiver can read the group without disturbing its state. Writing $u=|\sin g\cos g\sin h\cos h|$, the two within-group overlaps are real, opposite, and tunable over $[-u,u]$ by varying the axis dot product. Choose them to match the target tester's real overlaps. The group probabilities at each hidden parity then also match.

Within a group, call the target's two coefficient vectors $v,w$ with lengths $a,b$ and overlap $R+iJ$. Its conditional pure rays are $v+w,v-w$. Their squared norms are $p_\pm=a^2+b^2\pm2R$. The normalized overlap modulus is

$$
\frac{\sqrt{(a^2-b^2)^2+4J^2}}{\sqrt{p_+p_-}} .
$$

For the ordinary source the same expression has $J=0$. A fixed quantum channel maps two source rays to two target rays whenever the target overlap modulus is greater or equal: append two environment states whose overlap supplies the ratio, extend the resulting inner-product-preserving map to an isometry, then discard the environment. Apply this construction separately in each measured group and discard the group flag. This reproduces the target output for either parity and hence for **every $C$ with the same postprocessing**. Zero-probability groups only require reproducing the occupied ray. The argument also covers joint final measurements on separately prepared output pairs. A collective input entangled across different pulse pairs, access to a pulse's physical dilation or coherent routing through an independently exposed bypass changes the experiment.

## Optimal Fisher information

For $0<g,h\le\pi/4$ and $|C|<1$, the optimal per-pair quantum Fisher information for estimating $C$ is

$$
F_{\rm opt}(C)=
\max_{|x|\le |C|S}
\frac{S^2-x^2}{(1-C^2)[1-(L+x)^2]} .
$$

To obtain it, use the Bell source above. For a single group with positive unnormalized density $|v\rangle\langle v|+|w\rangle\langle w|+C(|v\rangle\langle w|+\mathrm{h.c.})$ and real overlap $R$, its contribution to the Fisher information, including the probability of observing the group, is $4(a^2b^2-C^2R^2)/[(1-C^2)(a^2+b^2+2CR)]$. Summing the two orthogonal groups and setting $x=4CR$ gives the formula. At equal areas $g=h$, $L+S=1$ and the maximum is attained at $x=|C|S$. A single polarized target already suffices: use the ordinary aligned or sign-flipped readout that gives the larger absolute return fringe.

At $g=h=4^\circ$, the optimal Fisher informations are **0.02431, 0.009779 and 0.01624** at $C=-0.6,0,0.4$ respectively. For a concrete repeated-sample comparison, the ordinary aligned readout flips with probabilities 0.003874 and 0.013558 at $C=-0.6$ and $0.4$. With **548 independent pairs**, guessing $C=0.4$ upon at least five flips gives 90.023% equal-prior success. A return measurement that projects after each individual pulse erases its sign and has zero information about $C$. The reported experimental protocol used partially selective measurements and longer sequences, which address the change in decay under monitoring.

## A stationary, broadband field with finite integration time

The same decision bound has a continuous-drive counterpart. Let $(\theta_0,\theta_1)$ be the phase angles integrated over two pulse envelopes. Suppose the plus hypothesis has joint centered Gaussian law with variance $v$ at both ports and covariance $k$, while the minus hypothesis has covariance $-k$. Inverting one angle interchanges the laws. In the product of the two signed-rotation channels only the part odd in both angles changes, with coefficient

$$
D_{\rm opt}=\big|\mathbb E_+[\sin(2\theta_0)\sin(2\theta_1)]\big|
=e^{-4v}|\sinh(4k)|.
$$

Indeed the odd part of the rotation channel is $\tfrac12\sin(2\theta)(\mathcal U_{\pi/4}-\mathcal U_{-\pi/4})$, independently of the angle magnitude. The normalized-channel expansion bounds the distance by the displayed coefficient, and chronological return probabilities $(1+\exp[-4(v\pm k)])/2$ attain it.

One translation-invariant example starts with stationary Gaussian noise $\xi(t)$ obtained by filtering white noise with a real, finite-support impulse response. Drive the probe with $\xi(t)\pm b\xi(t-\tau)$. With finite pulse windows separated by $\tau$ exceeding the combined filter and window duration, the sampled angles are $I_j\pm b I_{j-1}$ for independent Gaussian $I_j$ of variance $v_0$. Thus $v=(1+b^2)v_0$, $k=bv_0$ and the two driving spectra are proportional to $S_\xi(\omega)|1\pm b e^{-i\omega\tau}|^2$. For $b=1$, optimizing the pulse amplitude gives $v=(\log3)/4$ and **59.6225%** optimal one-pair success. A practical correlation experiment encounters the same storage requirement for the switched proposal and the same direct Ramsey comparison. [Reproduce the state simulations, Fisher information and Gaussian integration](../supporting/zeno-pulses/check_pulses.py)
