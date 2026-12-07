# Deterministic port-based teleportation and the Gaussian resource certificate

## Matched target

With \(N\) physical output ports of local dimension \(d\), Bob can keep the announced port and discard the others. The depth target is an efficient deterministic protocol at the optimized port/error scaling, charging preparation of its shared resource separately from the online Alice circuit. At fixed \(d\), Christandl et al. prove optimal entanglement infidelity \(\Theta(N^{-2})\) with optimized resources and standard Bell-pair infidelity \((d^2-1)/(4N)+o(N^{-1})\). Covariance gives half-diamond error equal to the infidelity in these protocols. The 2026 Yoshida et al. correspondence with unitary estimation gives the \(d^4\) dependence in its asymptotic upper and lower bounds. [Christandl et al., Theorems 1.1–1.2 and Prop. 1.7](https://arxiv.org/abs/1809.10751) · [Yoshida et al., v3](https://arxiv.org/abs/2408.11902v3)

Grinko–Burchardt–Ozols give, at constant \(d\) and target implementation error, \(\widetilde O(N)\) time with \(O(N\log N)\) space, or \(\widetilde O(N^2)\) time with \(O(\log N)\) auxiliary space, as well as efficient optimized-state preparation. Wills–Hsieh–Strelchuk give qubit circuits with both resource types and track work versus ancillas. Anshu–Nguyen Theorem 1 gives polylogarithmic circuit depth with unrestricted connectivity, polynomial width and arbitrary rotations for \(N\) a multiple of \(d\), with full diamond error at most \(2(d^2-1)/N+\delta\). That theorem uses \(N\) independent Bell pairs. It does not establish the optimized error at that same depth and port count. The repo’s exact optimized recycling result concerns a conclusive probabilistic multi-port instrument and has a different output and success requirement. [Grinko–Burchardt–Ozols](https://arxiv.org/abs/2312.03188v2) · [Wills–Hsieh–Strelchuk, Table 1](https://arxiv.org/abs/2311.12012v2) · [Polylogarithmic circuit, Theorem 1](https://arxiv.org/abs/2610.30761v2) · [Repo multi-port result](../../../results/optimal-probabilistic-multi-port-teleportation-circuit.md)

## An exact stop for high-stable-rank resource rounding

Anthropic P04 Proposition 7.3 gives a primal covariance or a low-dimensional dual witness. Lemma 7.4 turns a primal covariance into a Gaussian matrix with large stable rank and small quadratic penalty. The proposed interface would round such a matrix to shared entanglement suitable for deterministic port selection. The following code support makes every normalized Gaussian output in it unusable, even with arbitrary instruments on Alice's entire register. [P04, Sec. 7.2](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/papers/04-pke-from-gapsvp-classical.pdf)

For even \(N\ge4\), let \(D=2^N\) and let \(P\) be the joint \(+1\) projector of \(X^{\otimes N}\) and \(Z^{\otimes N}\) on Bob's \(N\) qubit ports. It has rank \(D/4\). Every nontrivial weight-one Pauli anticommutes with at least one stabilizer. For each port \(j\) and single-qubit operator \(E_j\) this gives
\[
P E_j P=\tfrac12\operatorname{tr}(E_j)P.
\]
Consequently, for every state \(\sigma_{RB}\) supported on that code at \(B\), the one-port reduction is \(\sigma_R\otimes I/2\). Alice's operations leave Bob's conditional states supported on the code, including for input entangled with \(R\). After Bob selects the announced port, summing the subnormalized reference states gives \(\rho_R\) by no-signaling. The deterministic channel is exactly the completely depolarizing qubit channel, with entanglement fidelity \(1/4\) and half-diamond error \(3/4\). Bob's ability to decode the entire code block would change the fixed-port model.

On the real coefficient space \(\mathbb R^D\otimes\mathbb R^D\), put \(\Sigma=I_A\otimes P\), \(Q=I-\Sigma\), and use \(f=D\) and \(h\ge\max(8,N)\) in Proposition 7.3. The code has a real projector. Then
\[
0\preceq\Sigma\preceq I,\qquad
\operatorname{tr}_A\Sigma=D P\preceq 2fI,\qquad
\operatorname{tr}[(I-Q)\Sigma]=D^2/4.
\]
The score exceeds the primal threshold \(\Psi/2\), since \(d_1=\lceil f/h\rceil\le f\) and \(\Psi=f d_1/(200 h(16h)^2)\). Every Gaussian matrix with this covariance vectorizes into Alice's space tensored with the code. Thus even the full proposed primal certificate, with zero sample penalty under \(Q\), leaves the port information entirely inaccessible.

For a direct resource comparison, Alice and Bob can share either a maximally entangled state of rank \(D/4\) encoded into the code on Bob's side, or \(N-2\) ordinary Alice–Bob Bell pairs and a Bell pair local to Bob on his other two ports. Both pure states have the same Schmidt spectrum across Alice and Bob, the same stable rank \(D/4\), and every Bob port has reduced state \(I/2\). In the latter case Alice can ignore the two extra ports, giving entanglement fidelity \(1-O(N^{-1})\) with standard deterministic PBT. Information available after Alice's measurement distinguishes the two cases.

A rotation-invariant variant uses Bob's total-spin-zero subspace. Every single-port operator compresses to its normalized trace there, by Haar averaging over collective rotations that act identically on the subspace. The subspace has rank \(\binom{N}{N/2}/(N/2+1)=\Theta(2^N/N^{3/2})\). The maximally entangled state on two copies of that subspace, written in conjugate bases, has collective \(U(2)\) and joint port-permutation invariance. It also implements only the depolarizing channel under fixed-port selection. A covariance with Bob supported there still exceeds the P04 primal score threshold at \(h=\max(8,N)\). The obstruction is the single-port action, even in a symmetry sector used by the target problem.

Exact symbolic checks at 4 and 6 ports confirmed the ranks, all weight-one compressions, the individual port marginals and the primal inequality. The weekly tail and covariance bounds supply no estimate of conditional input transfer to any individual output. The fixed-qubit and high-dimensional fidelity baselines already exploit that access directly. The tested route gives no improved port count or circuit depth.
