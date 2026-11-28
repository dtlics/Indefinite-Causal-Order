# Detecting loss from a thermally seeded analogue-horizon pair

In a model of Hawking-like pair production, creating a pair preserves joint photon or phonon parity. Losing one outgoing quantum changes it. A quantum switch can detect this change even when the entering modes have uncertain occupations. In a finite two-mode example with 2% outgoing-mode loss, 90% interference visibility and 80% throughput, **1,500 switched specimens suffice** to reach 82.20% detection with 4.10% false alarms. A receiver granted the complete final two-mode quantum state needs **at least 9,939 specimens** for 80% detection at 5% false alarms. This is a diagnostic for odd loss across a specified boundary. The result depends on being able to interrogate the internal modes at only one boundary of each specimen.

## The two contacts and the physical question

The private input modes \(a,b\) start in independent thermal states of common mean \(n>0\). Inside the first device \(A\), a calibrated two-mode squeezer \(S_2(r)\) creates or annihilates quanta in pairs. A pure-loss channel of power loss \(\ell\) then acts on \(a\), coupling to an inaccessible vacuum environment. Test \(\ell=0\) against \(\ell>0\). The second device \(B=\Pi=(-1)^{N_a+N_b}\) supplies a single global phase contact. The switch places this same contact on either side of \(A\), with indistinguishable environmental histories on the two order paths. A conventional interrogation may inspect the initial pair or the final pair once. Grant it the **complete final two-mode state** as a stronger endpoint measurement, including storage and collective measurements over specimens. If it uses its contact before the process, the initial readout is independent of the loss. It cannot retain a tag of the initial parity and then read the outgoing pair as well. Preparation is private and independently renewed. There is no coherent bypass of the process.

This two-mode transformation describes one possible band of a parametric analogue. A Bose–Einstein condensate experiment inferred a Hawking correlation spectrum from spatial density correlations of the outgoing radiation and its partners. A fiber experiment studied emission stimulated by a single photon and used a two-mode squeezer followed by a beamsplitter in its model. Neither experiment established a once-only routable joint parity operation across the two modes. The calculation here asks whether a selected pair suffers extra attenuation. An attribution of that loss to the horizon would require separating other attenuation along the same path. [Acoustic-horizon measurements](https://www.nature.com/articles/s41586-019-1241-0) · [Optical single-photon stimulation](https://www.nature.com/articles/s41467-026-73812-8) · [Related sensing models](analogue-horizon-and-gravity.md)

## What the order control measures

The squeezer commutes with joint parity. A pure-loss Kraus operator that transfers \(k\) quanta to the environment commutes or anticommutes according to \((-1)^k\). The switch's order control therefore returns exactly the parity of the lost excitation count. The marginal of the outgoing mode just after squeezing is thermal, with mean \(m=n+(2n+1)\sinh^2r\). Passing a thermal mode through a beamsplitter with a vacuum input gives a lost-mode thermal marginal of mean \(\ell m\). Its odd-count probability is

\[
p_{\rm odd}=\frac{\ell m}{1+2\ell m}.
\]

With calibrated, independent visibility \(v\) and flagged throughput \(\eta\), each attempted specimen produces a registered dark result with probability \(q_\ell=\eta[(1-v)/2+vp_{\rm odd}]\). This formula only depends on the detected parity change. Unmonitored conversion of a partner into a third mode can give the same signature for the selected pair. At ideal visibility and fixed throughput, detecting a weak loss at fixed power requires \(O(1/\ell)\) specimens. At fixed \(v<1\) the dark background is nonzero and the asymptotic requirement of this simple binary record becomes \(O(1/\ell^2)\).

## Bounding even collective final-state measurements

Let \(\rho_0=S_2(r)(\tau_n\otimes\tau_n)S_2(r)^\dagger\) and let \(\rho_\ell\) be its image under loss. The null has full support for \(n>0\). Any measurement of the final state that has exactly zero false alarms also has zero detection probability. A finite false-alarm rate requires a quantitative bound. Use relative entropy in natural units. With \(g(x)=(x+1)\log(x+1)-x\log x\), the null entropy is \(2g(n)\). Put \(t=n+1/2,\ C=\cosh(2r),\ S=\sinh(2r)\), so \(m=tC-1/2\). In vacuum-variance-\(1/2\) units the two marginal covariance scalars and the correlation amplitude after loss are

\[
a=(1-\ell)tC+\ell/2,\qquad b=tC,\qquad k=\sqrt{1-\ell}\,tS.
\]

The two symplectic eigenvalues are \(\nu_\pm=(\sqrt{(a+b)^2-4k^2}\pm\ell m)/2\). The entropy of \(\rho_\ell\) is \(S_\ell=g(\nu_+-1/2)+g(\nu_--1/2)\). Undoing the calibrated squeezing on \(\rho_\ell\) changes the mean total number, relative to \(2n\), by

\[
\Delta=-\ell C m+2tS^2(1-\sqrt{1-\ell})
       =\ell(\sinh^2r-n)+t S^2(1-\sqrt{1-\ell})^2.
\]

Since \(-\log\tau_n\) is affine in number, the relative entropy is exactly

\[
D(\rho_\ell\|\rho_0)=2g(n)-S_\ell+\log[(n+1)/n]\,\Delta.
\]

The underlying Gaussian entropy formula follows from the thermal normal modes of the covariance matrix. At fixed \(n>0,r\), both symplectic occupations stay positive near \(\ell=0\), and the relative entropy is analytic with zero first derivative there. Thus \(D=O(\ell^2)\). An ideal final-state receiver requires \(\Omega(1/\ell^2)\) independent specimens for fixed separated detection and false-alarm probabilities. Directly observing the mean outgoing occupation, which shifts by \(-\ell m\) and has finite variance, attains this sample-size order. [Serafini, Illuminati and De Siena, two-mode Gaussian entropy](https://arxiv.org/abs/quant-ph/0307073)

For \(M\) independent specimens, the relative entropy of the endpoint states is \(M D\). Data processing through an arbitrary collective decision implies \(M D\ge d(p\|f)\) when its detection probability is at least \(p\) and its false-alarm probability is at most \(f<p\), where \(d\) is binary relative entropy. Initial-only inspections and ordinary adaptive processing are simulable from the endpoint specimens and independent null-preparation data.

## One finite model with realistic readout penalties

Take \(n=0.5,\ r=0.5,\ \ell=0.02\). Then \(m=1.0430806,\ p_{\rm odd}=0.0200261\), and \(D=0.00019182324\). Any conventional endpoint protocol reaching \(p=0.80,\ f=0.05\) requires at least **9,939** independent specimens. The following simple switch rules all use \(\eta=0.80\) and include failed attempts. At each setting, classify the sample source as lossy when the accumulated registered dark results reach the chosen threshold.

| Visibility | Attempted specimens | Dark results required | False alarms | Detection |
|---:|---:|---:|---:|---:|
| 100% | 100 | 1 | 0 | 80.11% |
| 98% | 500 | 9 | 2.09% | 83.81% |
| 95% | 1,000 | 29 | 3.29% | 87.77% |
| 90% | 1,500 | 74 | 4.10% | 82.20% |

The 90% visibility example gives a sample ratio above 6.62. Exposure time, reset cost, creation of the two-mode phase contact, calibration of \(n,r\), and competing loss inside the parity-interrogation interval still need pricing for a device. The same coherent area works for other calibrated thermal occupations, but an unknown \(m\) makes a single dark probability identify \(\ell m\).

The ideal endpoint receiver's exact one-sided local quantum Fisher information at zero loss is

\[
F_{\rm end}(0)=\frac{(\sinh^2r-n)^2+m^2}{2n(n+1)}
  +\frac{\sinh^2(2r)}{4[(n+1)^2+n^2]}.
\]

The covariance has thermal eigenmodes rotated by a two-mode squeezer of parameter \(R\), with \(\tanh(2R)=2k/(a+b)\). At zero loss \(R'=-\sinh(2r)/[8(n+1/2)]\). The two thermal occupations have derivatives \((\sinh^2r-n\pm m)/2\), giving the first term. The second follows by summing the squeeze generator's adjacent transitions \((i,j)\leftrightarrow(i+1,j+1)\). Their population ratio is \([n/(n+1)]^2\) and their squared matrix element is \((i+1)(j+1)\). The flagged switch gives \(F_{\rm sw}(0)=4\eta v^2m^2/(1-v^2)\) for \(v<1\) when all erasure flags are used. At the stated \(n,r\), this is 14.8428 versus 0.89825 for the endpoint, a **16.52-fold** local information gain at \(v=0.90,\eta=0.80\). The switch already exceeds the endpoint information at \(v>0.45287\) with this throughput. This local statement and the finite decision count above use different accuracy criteria.

## Two controls that decide whether the gap applies

1. A chronological nondemolition measurement of total parity before and after \(A\) gives the same lost-parity bit, whatever the initial thermal occupation. If the public output is readable after a precontact parity tag, a conventional receiver already has both records.
2. With two vacuum inputs the outgoing pair has a known number difference of zero before loss. Counting both final modes gives the entire lost number as \(N_b-N_a\). It detects any loss with probability \(\ell m/(1+\ell m)\), exceeding the ideal parity-only switched probability. A cold, well-characterized pair source can therefore favor ordinary counters. Initial number tags, or access to the loss environment, change the thermal comparison in the same way.

In particular, the squeezer preserves \(N_a-N_b\) even for thermal inputs. An ordinary tag of this difference before the device, followed by a difference measurement after it, counts all losses in this one-arm model. Collecting and counting the loss port of a deliberately inserted beamsplitter does the same with a single output detector. If that detector collects a fraction \(w\) of the lost quanta and has no dark background, its probability of missing the signal in \(M\) specimens is \((1+w\ell m)^{-M}\). At the stated operating point, just **5.15% collection from the loss port** gives an ordinary 1,500-specimen test with at least 80% power and zero false alarms. The finite advantage therefore addresses loss into an inaccessible channel.

Joint-parity measurements on two microwave cavities provide a hardware precedent for the contact. A thermally seeded pulsed two-mode amplifier with a known removable attenuator would test the count law. Real acoustic or optical horizon devices would additionally have to establish which partner modes are collected and whether two chronological boundary interrogations are feasible at the same cost. [Microwave two-mode measurements](https://arxiv.org/abs/2209.11643) · [Numerical and limiting-case checks](check_horizon_partner_loss.py)

## Can the accepted output serve as a coherent oracle?

An ideal bright result accepts even environment occupation. For the thermal marginal, the conditional probability that any excitation was lost in an accepted run is exactly \((x/(1+x))^2\), where \(x=\ell m\). This follows by conditioning a geometric count of mean \(x\) on even parity. At the operating point above, about 0.042% of accepted runs contain a loss. If an application only asks whether a loss occurred, this is a second-order error.

Using the surviving pair in a quantum computation requires a stronger guarantee. The no-loss Kraus operator after squeezing contains \((1-\ell)^{N_a/2}\). For an ideal outgoing superposition \((|0,0\rangle+|2,2\rangle)/\sqrt2\), this changes the relative amplitude of \(|2,2\rangle\) to \(1-\ell\), even when no loss occurs. The distance between the normalized no-loss state and its ideal value is \(\ell/\sqrt{2[1+(1-\ell)^2]}\), linear in loss. Rare accepted two-loss events have only quadratic probability and cannot cancel this leading error. An actual distillation theorem would have to control this amplitude change on the entire logical space and preserve coherence with a reference. [Shen and Choi, oracle distillation](https://arxiv.org/abs/2609.31596) · [Earlier coherent-program calculations](../05-oracles/flagged-phase-programs.md)
