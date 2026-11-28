# Two ordinary squeezer packets with access to a thermal purification

A receiver given a coherent reference for the incident thermal idler can read the sign of a nearly canceled pair of squeezers in fixed chronological order. At power gain $G=2$, mean thermal occupation $N=1000$ and pump offsets $\pi\pm0.001$ radians, this receiver achieves **94.7165% success in one packet and 98.9881% in two**. It sends vacuum into the signal port and leaves both incident modes untouched. Its extra resource is access after the contacts to a mode that retains coherence between different initial idler occupations. [Squeezer sign experiment with an inaccessible thermal purification](../../03-models/pump-phase-chirality.md)

## What the final measurement uses

Prepare the idler $b$ and reference $R$ in the standard two-mode purification

$$
|\Psi\rangle_{bR}=\sqrt{1-q}\sum_{j\ge0}q^{j/2}|j\rangle_b|j\rangle_R,
\qquad q=N/(N+1).
$$

The reduced state entering port $b$ is thermal under both signs. The reference stays outside both squeezers. Each pair shares a fresh uniform common pump phase and has relative phase $\pi\pm\epsilon$. At the output, measure the signal photon number $k$ and retain $b,R$ coherently. Write

$$
z=G-(G-1)e^{i\epsilon},\quad
w=|z|^2-1=4G(G-1)\sin^2(\epsilon/2),\quad
h=|z|^2-q,\quad a=w/h,\quad f=h/|z^2-q|.
$$

The two hypotheses use $z$ and $\bar z$, up to conjugating the phase convention of the apparatus. Conditional on $k$, the unnormalized $b,R$ vector has terms proportional to

$$
\sqrt{(1-q)q^j {j+k\choose k}}\,
\frac{w^{k/2}}{z^{j+k+1}}\,|j+k\rangle_b|j\rangle_R .
$$

The common pump phase gives only an overall phase within the $k$ sector. Summing the binomial series gives $\Pr(k)=(1-a)a^k$ under either sign. The magnitude of the inner product of the two normalized conditional vectors is $f^{k+1}$. Independent common pump phases erase coherence between different signal counts, so the count followed by the conditional pure-state Helstrom measurement attains the optimum for this input and fixed circuit.

For $t$ independent packets let $K$ be the sum of their signal counts. A joint measurement of the retained idlers and references has equal-prior success

$$
P_{\rm succ}(t)=\frac12\left[
1+\sum_{K\ge0}{t+K-1\choose K}(1-a)^t a^K
                  \sqrt{1-f^{2(t+K)}}\right].
$$

At the example above, the signal is vacuum with probability $0.99800200$. Even within that one sector the root fidelity is only $0.44775056$. The two-packet result uses a joint measurement conditioned on both signal counts. Two independently thresholded decisions with a fair tie would have the same success as one. [Numerical and Fock-state checks](check_pump_phase_purification.py)

## Why a classical occupation tag gives a different answer

The sign is carried by relative phases between different $j$ amplitudes of the same $k$ sector. Reading the initial idler number, or reading the final idler number alongside the signal count, resolves $j$. In particular, for $k=0$ each resulting component differs only by a global phase. The lower bound for an initially mixed, untouchable idler tolerates a classical initial-number record. A coherent purifier preserves information that such a record removes. For fixed $G$ and $\epsilon=\kappa/N$, the one-packet success with a purifier tends to

$$
\frac12\left[1+
\frac{2\kappa(G-1)}{\sqrt{1+4\kappa^2(G-1)^2}}\right] \quad(\kappa\ge0).
$$

For the twin-beam purification written above, the final receiver must measure coherences across different total $b,R$ photon numbers. An optical implementation needs a phase reference relative to the preparation, or an equivalent coherent number reference. The realization of the purifier also uses a system with mean occupation $N$. A different ordinary counterexample is available when the apparatus can coherently route the unpurified native idler into protected storage before the first contact. The two paths can then have equal total number, and the comparison can use a relative path phase. Both access models change the physical comparison. [Seeded probes and pre-contact idler routing](squeezer-seed-bound.md)
