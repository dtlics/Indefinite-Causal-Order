# How many signal photons can a chronological pump-phase test use?

At gain \(G=2\), consider two pumps with relative phase \(\pi\pm 1/1000\) rad and a fresh thermal idler of mean occupation 1,000 per packet. A chronological receiver with **at most one signal photon on average before each first contact needs at least 52 packets for 95% success**. This covers entanglement with a memory, arbitrary feedback, number distributions with unbounded tails, and unrestricted processing after the first contact. With vacuum signal the same argument gives 208 packets. An ordinary interferometer that can coherently store the incoming idler can reach 95% in nine packets; whether the incoming thermal mode must enter the first contact is therefore an essential experimental distinction. [Switched pump-phase signal and vacuum comparison](../../03-models/pump-phase-chirality.md)

## Which part of a chronological packet contains the unknown parameter?

Let \(S_\theta=\exp[r(e^{i\theta}a^\dagger b^\dagger-e^{-i\theta}ab)]\) for signal \(a\) and idler \(b\), with \(c=\cosh r,\ s=\sinh r,\ G=c^2\). The two named pumps have phases \(\Phi\) and \(\Phi+\pi\pm\epsilon\); the common phase \(\Phi\) is uniform and fresh in each packet. One may choose the first named port classically, including by feedback. After that choice, grant the phase of the *second* pump, even before the first contact. This phase is uniform under both hypotheses. Conditional on the granted value, the first pump has two candidate phases separated by \(\Delta=2\epsilon\); the sign convention reverses with the first-port choice. The known second pump and any later controls or measurements can now be supplied free. This gives a stronger receiver than one observing only the actual chronological output.

In each first encounter, the independent thermal mode \(b\) must enter the full squeezer with the chosen input \(a\). The signal can be entangled with stored systems; it can even be vacuum on one arm of an interferometer if the thermal idler still experiences squeezing there. The receiver may access both output modes after this encounter. Coherently diverting the incoming idler, omitting the entire squeezer on a branch, or borrowing photons from the incoming idler to populate the signal changes the input resources.

## An exact overlap operator

Purify the independent thermal idler of mean \(\bar n\) by a private record of its initial number \(\ell\), distributed as \((1-\lambda)\lambda^\ell\) with \(\lambda=\bar n/(1+\bar n)\). An arbitrary phase operation on this inaccessible record preserves the physical output. Let

\[
 u=c^2-s^2e^{i\Delta},\qquad y=|u|,\qquad
 \zeta=\arg u,\qquad x=1/y.
\]

Changing the sign convention for \(\Delta\) conjugates the formulas. The pair \(S_+^\dagger S_-\) is a two-mode squeeze with effective \(\cosh t=y=\sqrt{1+4c^2s^2\sin^2(\Delta/2)}\), accompanied by number rotations. Its Fock diagonal equals \(e^{i\zeta(k+\ell+1)}d_{k\ell}\) in one convention, where

\[
 d_{k\ell}=x^{k+\ell+1}\sum_{m=0}^{\min(k,\ell)}
          {k\choose m}{\ell\choose m}(-\sinh^2 t)^m .
\]

This follows by putting pair creation to the left of a diagonal number factor and pair annihilation to the right. Only equal numbers of created and removed pairs contribute. Cancel the phase of \(\ell+1\) in the private record. Conservation of \(N_a-N_b\) makes the overlap between the two modified first-visit isometries diagonal on \(a\). It is **exactly**

\[
 M=A b^{N_a},\qquad A=\frac{(1-\lambda)x}{1-\lambda x},\qquad
 b=e^{i\zeta}\frac{x-\lambda}{1-\lambda x}.
\]

Indeed, summing each term over \(\ell\) uses \(\sum_{\ell\ge m}{\ell\choose m}h^\ell=h^m/(1-h)^{m+1}\). The remaining sum over \(m\le k\) is a binomial. Here \(0<A\le1,\ |b|\le1\). Revealing the thermal label for the mathematical proof is unnecessary; the phase is a choice of purification.

## A binary bound with a mean photon budget

Let \(z_j\) be the overlap of the two complete, purified receiver states after the \(j\)th unknown contact, with \(z_0=1\). Let \(d_j^\pm\) be the actual mean signal photon numbers immediately before that contact under the respective hypotheses. Identical intervening isometries preserve overlaps. At the next contact,

\[
 |z_j-Az_{j-1}|\le A |1-b|\sqrt{d_j^+d_j^-}.
\]

For a number eigenstate with \(k\) signal photons, \(|1-b^k|\le k|1-b|\) by a geometric sum. Applying Cauchy–Schwarz to its positive diagonal absolute value gives the stated inequality even for entangled inputs. A classical choice of first port can replace \(b\) by its conjugate on that record, preserving the bound. A private copy of each classical choice can be retained in the purification. Known operations of other packets may be interleaved.

For equal-prior success \(P\ge1/2\), put \(s_P=\sqrt{1-(2P-1)^2}\). The two accessible outputs must have trace distance at least \(2P-1\); consequently every pair of purifications must have overlap at most \(s_P\). A necessary condition with \(T\) packets is therefore

\[
 A^T-A|1-b|\sum_{j=1}^{T}A^{T-j}\frac{d_j^++d_j^-}{2}\ \le\ s_P .
\]

This also gives a bound when only the **total** expected seed photons \(D=\sum_j(d_j^++d_j^-)/2\) are specified, by dropping the weights \(A^{T-j}\). If each packet's mean is limited to \(K\), set \(w=A|1-b|K/(1-A)\). Then \(A^T\le(s_P+w)/(1+w)\). A hard photon-number cutoff is one way to meet this condition. At \(\epsilon=1/\bar n\) and fixed nonzero gain, \(1-A=O(1/\bar n)\) and \(|1-b|=O(1/\bar n)\). Fixed confidence requires \(T=\Omega(\bar n/(K+1))\), including under an average seed budget \(D\le TK\).

| Thermal mean \(\bar n\) | Signal allowance \(K\) | Minimum packets, mean bound on each input | Minimum packets, total mean \(D\le TK\) |
|---:|---:|---:|---:|
| 100 | 0 | 21 | 21 |
| 100 | 1 | 6 | 6 |
| 1,000 | 0 | 208 | 208 |
| 1,000 | 1 | 52 | 48 |
| 1,000 | 4 | 16 | 16 |

The entries are necessary counts at \(P=0.95,\ G=2,\ \epsilon=1/\bar n\). They are not claimed to be the optimal finite counts.

## Local information with a hard cutoff

For a separate differential bound, assume each unknown first input is supported on \(0,\ldots,K\) signal photons. Choose the thermal-record phase convention so the derivative of the isometry is \(\dot V=iVH+D_\perp\), where

\[
 H=s^2(N_a-K/2),\quad V^\dagger D_\perp=0,\quad
 D_\perp^\dagger D_\perp=c^2s^2[(2\bar n+1)N_a+\bar n+1].
\]

To obtain this, differentiate the pump-phase conjugation by \(N_a\). The generator contains \(s^2(N_a+N_b+1)\) and a pair term \(cs(e^{i\theta}a^\dagger b^\dagger+e^{-i\theta}ab)\), up to a common sign convention. Subtract \(s^2(\ell+1+K/2)\) in the private number record. The pair term has zero thermal first moment, and its second moment is the displayed positive operator. Over \(T\) adaptive contacts the \(D_\perp\) contributions to the purified derivative are mutually orthogonal: the last differing insertion has \(V^\dagger D_\perp=0\). The \(H\) contributions have total norm at most \(Ts^2K/2\). Thus

\[
 F_T\le4\left[cs\sqrt{T((2\bar n+1)K+\bar n+1)}+Ts^2K/2\right]^2 .
\]

For a number-state seed \(|K\rangle\), one full-output first contact has exactly \(4c^2s^2[(2\bar n+1)K+\bar n+1]\) quantum Fisher information. The outgoing number difference tags \(\ell\), and the conditional pure-state generator variance gives this expression. A mean-only constraint can permit large photon-number variances; the finite binary proof above avoids using that variance. The purification method is related to channel-extension bounds for noisy quantum metrology. [Demkowicz-Dobrzański, Kołodyński and Guţă](https://arxiv.org/abs/1201.3940)

## An ordinary interferometer with pre-contact idler storage

Use one control qubit. On one arm, send the thermal idler through both squeezers in their ordinary order. On the other, swap the idler into a degenerate vacuum memory **before the first contact**, send vacuum through both squeezers, and swap back afterward. The signal starts in vacuum on both arms. This control needs a coherent conditional transfer of the whole incoming mode. It supplies a protected phase reference while conserving the total photon number in the swaps.

For the actual pump gap \(\pi\pm\epsilon\), put \(u_\pm=c^2-s^2e^{\pm i\epsilon}\). A vacuum signal paired with \(\ell\) idler photons has no-created-pair amplitude \((u_\pm^*)^{-(\ell+1)}\), up to conjugating both hypotheses. Only this component overlaps between the two arms: any created pairs on the storage arm leave photons in the memory after the swap back. Averaging over \(\ell\) gives the order-preserving receiver's coherence

\[
 \xi_\pm=\frac{|u_\pm|^{-2}}{1+\bar n(1-1/u_\pm^*)}.
\]

It uses the same thermal source, requires no common pump phase record and returns opposite \(Y\) biases. At \(\epsilon=1/\bar n\), the absolute bias approaches \(s^2/(1+s^4)\). For \(G=2,\ \bar n=1000\) its finite value is 0.499250, giving **95.0780%** success in nine launches by majority. On the storage branch the incoming thermal photons avoid both contacts. The two experiments consequently have different sample illumination and pre-contact hardware. [Check the Fock sums, adaptive bounds and storage receiver](check_squeezer_seed_bound.py)

**Redistributing the same photons.** A different ordinary receiver first mixes the thermal idler and vacuum signal on a balanced beam splitter, giving the signal mean \(\bar n/2\). Record the initial signal photon parity without destroying the field. Add a known signal phase between squeezers so that one hypothesis gives exact cancellation and the other has residual pump mismatch \(2\epsilon\). Read the final signal parity. A change certifies the second hypothesis. The test uses no absolute pump phase record and requires no idler readout. With degenerate modes it preserves the input's total photon number; conversion between distinct frequencies would also consume a pump resource. The mean total occupation entering the second squeezer is \((1+2s^2)\bar n+2s^2\) both before and after this redistribution, since the initial \(\langle ab\rangle\) vanishes.

For the noncancelling hypothesis put \(h=\sinh^2(2r)\sin^2\epsilon\). Up to phases that preserve photon number, the net squeeze is \(t\) with \(\sinh^2t=h\). The parity product has mean

\[
 C_{\rm par}=\{(1+2h)[1+2h((\bar n+1)^2+\bar n^2)]\}^{-1/2}.
\]

To verify this, parity reverses the sign of the two-mode squeezing generator. The real interfering operator in the two-time parity average therefore has the Fock diagonal of a squeeze of strength \(2t\), up to number rotations that conjugate it. Conditional on initial total number \(m\), the beam splitter has binomial populations in \(|k,m-k\rangle\). Coherences between different \(k\) have different conserved number differences and drop out. Equivalently, integrate the diagonal coherent-state expectation of this squeeze over the initially thermal supermode. With \(x=\operatorname{sech}(2t)\), this Gaussian integral is \(x/\sqrt{[1+\bar n(1-x)]^2+\bar n^2(1-x^2)}\), giving the displayed result. For \(G=2,\ \bar n=1000\), a change occurs with probability \((1-C_{\rm par})/2=0.413004\). **Five launches reach 96.5155% success** with no false changes in the cancelling hypothesis. This receiver purchases its sensitivity by putting half of the external thermal field into the signal before the first sample. Two-port input occupation also enters conventional SU(1,1) phase-estimation bounds. [You et al.](https://arxiv.org/abs/1810.08242) · [Fock-seeded SU(1,1) phase estimation](https://arxiv.org/abs/2105.03820)
