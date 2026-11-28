# Locating loss with a coherent bypass and 10% preparation detuning

In a 16-band parity sensor, **209 switched specimens suffice for 95% localization throughout a 10% interval of preparation variance**. Every ordinary parity receiver needs **at least 1,173 specimens** at the same confidence, even with perfect readout, coherent control over applying the attenuator, and knowledge of the actual variance. The switched receiver pays 20% independent readout loss and uses 90% interference visibility. Both bounds compare fresh specimens with one parity contact and one attenuation contact. [Coherent-address sensor model](frequency-parity-address.md) · [Exact interval check](check_parity_band_detuning.py)

## Physical access

Each specimen contains 16 independent signal–partner pairs. Every pair starts in two independent thermal modes of mean occupation one and undergoes the same two-mode squeezing. The common post-squeeze variance is \(b=2N_a+1=2N_b+1\), with \(8.1\le b\le9.9\). The nominal variance is 9. This is a 10% tolerance on variance. The hidden band \(h\) is fixed. Its signal arm passes through a beam splitter of power transmission \(\tau=0.8\) with vacuum in the unused input. A separate contact applies the joint parity of each band in any selected subset, including coherently selected subsets.

Preparation precedes both contacts. An ordinary receiver can coherently route between applying this attenuator and doing nothing, with a common calibrated path phase and an inaccessible loss port. The no-loss amplitude on the applied path is \(K_0=(\sqrt{\tau})^{\hat n_a}\), so ordinary interference with the vacuum bypass is retained. Bypassing the common squeezers as well would implement a different optical dilation. Direct measurements of signal intensity or the emitted field also supply different observations. The comparison counts broadband specimens, each containing all 32 prepared modes.

## What chronological access can reveal

Let \(j=0,1\) denote even or odd parity at the marked band. Write \(P_j\) for its initial distribution, \(Q_j\) for its final distribution and \(R_j\) for the real bypass overlap weighted by the initial parity. Unmarked bands have independent distribution \(P\). With \(D=9,\ \beta=1/D,\ \omega=\sqrt{\tau}\), these quantities are

\[
\begin{aligned}
P_j&=[1+(-1)^j\beta]/2,&
Q_j&=[1+(-1)^j/(\tau D+(1-\tau)b)]/2,\\
R_j&=[g+(-1)^j c]/2,&
g&=[1+(b-1)(1-\omega)/2]^{-1},\\
c&=[(1+\omega)D/2+(1-\omega)b/2]^{-1}.
\end{aligned}
\]

Here \(g=\mathbb E[\omega^{n_a}]\) is the generating function of the thermal signal marginal. The signed generating function \(c=\mathbb E[(-1)^j\omega^{n_a}]\) equals the final joint parity for a fictitious transmission \((1+\omega)/2\), because binomial loss from \(n_a\) photons at that transmission has mean loss-parity sign \(\omega^{n_a}\). The final parity formula follows from the two-mode Gaussian covariance. [Photon-loss and thermal-parity derivation](frequency-parity-address.md)

Grant the ordinary receiver the entire vector \(t\) of parities at its diagonal phase contact. If attenuation precedes parity, conditional on \(t_h=j\) the unnormalized map on the bypass flag multiplies its density matrix entrywise by the matrix below, times the background probability of \(t_{\ne h}\).

\[
J_j=\begin{pmatrix}P_j&R_j\\ R_j&Q_j\end{pmatrix}.
\]

The two diagonal entries give the skipped and applied endpoint probabilities. In the cross term only emission into the vacuum can interfere with the skipped path, giving \(R_j=\mathbb E[1_{\{z_h=j\}}\omega^{n_a}]\). For parity first, both diagonal entries become \(P_j\) while the same \(R_j\) governs the later bypass. The incident squeezed state has no coherences between different initial joint parity sectors. The final parity can also be measured in this simulation because the only remaining contact is diagonal in it. These descriptions therefore allow an arbitrary intermediate operation on the exposed systems and quantum memory.

Cover the variance range with 360 equal closed intervals. On each interval \(I\), choose \(m_j=\min(P_j,\min_{b\in I}Q_j)\) and \(a=m_0+m_1\). The formulas above certify \(0\le R_j\le m_j\) across each interval. Split each matrix into a common part with both diagonal entries \(m_j\) and off-diagonal entries \(R_j\), plus its remaining nonnegative diagonal. This gives a simulation with a common-branch probability \(a\) in either order. On that branch sample the exposed parity vector and a phase-flip bit \(d\) on the bypass flag. The exceptional band has joint law

\[
M(j,d)=\frac{m_j+(-1)^d R_j}{2a}.
\]

All other parities have law \(P\). Apply the sampled phase flip when the receiver uses its bypass and the parity phases when it uses the contact. On the remaining branch the simulator measures the applied/skipped bit. For attenuation first, it draws \(t_h\) from the normalized residual \(P-m\) or \(Q-m\) according to that bit. For parity first it draws from the normalized residual \(P-m\) and dephases the bypass upon its later visit. Giving the receiver the simulation records only strengthens it.

For each interval use a reference independent of the hidden band and fixed throughout that interval. It uses the same branch probabilities, draws every parity with law \(P\), and draws \(d\) independently with probability \(s_I=(1-g_I/a)/2\) on the common branch. Here \(g_I\) is the midpoint of the certified enclosure of \(g\) on \(I\). Giving the calibrated variance to the ordinary receiver permits this choice for every possible band. The information increase per fresh specimen is bounded in nats by

\[
 a\,D_{\rm KL}\!\left(M\middle\|P\otimes{\rm Bern}(s_I)\right)
 +(1-a)\log(1/\min_jP_j)\ <\ 0.002079629 .
\]

On the residual branch either marked-bit distribution has relative entropy to \(P\) at most \(\log(1/\min_jP_j)\), including after adaptive choice of the bypass bit. Conditioning on the classical records and applying data processing gives the same bound with quantum memory, adaptive chronological order and interleaved visits. The check encloses \(M\) on each **closed interval** using rational arithmetic, bounds the power-series remainder of \(x\log x-x+1\), and takes the largest of the 360 bounds. For a uniform label, Fano's inequality requires \(2.4386709688\) nats at 5% error. This yields the stated 1,173-specimen floor.

## A switch readout calibrated at the worst endpoint

Choose each band's inclusion in each parity subset with probability \(1/2\), independently of all other choices. In an included band the odd-loss probability is \(\ell=(1-\tau)N_a/[1+2(1-\tau)N_a]\), which increases with \(b\). Given a surviving readout, the dark probabilities are \(s_0=0.05\) outside the subset and \(s_1=0.05+0.9\ell\) inside. Use maximum likelihood calibrated once at \(b=8.1\). Increasing \(\ell\) can only turn included-band bright outcomes into dark ones. Each such change increases the true score against every rival excluded from that subset and leaves every other score difference unchanged.

Let \(F=\sqrt{s_0s_1}+\sqrt{(1-s_0)(1-s_1)}\) at that lower endpoint. Two labels occur on different sides of a random subset with probability \(1/2\). With readout survival \(0.8\), the per-attempt Bhattacharyya coefficient is \(1-0.8(1-F)/2\). The union bound over 15 rivals gives error at most **0.049421** after 209 attempts for every label and every variance in the interval. The resulting guaranteed specimen ratio is at least **5.61**. Its physical value depends on the cost of producing whole-mask visibility, providing the shared time reference and preparing fresh broadband pairs. The interval applies to common squeezing variation with fixed seed occupancy and attenuation.
