# Eight pairs locate a tone at 95% accuracy with unrestricted sampling delays

A magnetic noise director precesses at either \(\omega\) or \(2\omega\), with equal prior probabilities. A switched receiver identifies the tone with **95.210% success in eight pairs** at 98% survival and 99.5% order-readout visibility. Every ideal chronological receiver in the fixed-pulse model succeeds with probability **at most 94.849%** in eight pairs, even when it chooses each delay after the first contact and retains quantum memory across all eight. It therefore needs at least nine pairs for 95% accuracy. This particular comparison prices the number of captured pairs and grants both receivers any nonnegative sampling delay. [Director waveform and physical contacts](../../01-waveforms/precessing-noise-director.md)

## Receiver and assumptions

Each independent specimen has the same tone and cone angle, a fresh unobserved uniform spatial orientation, and two held spin rotations with independent fair polarities. Both orders see the same polarity at each contact. The fixed rotation has half-angle \(\vartheta\) with \(q=\sin^2\vartheta=8/9\). A bypass lets amplitudes propagate in vacuum with unit phase. The model supplies one forward opening per held sample. A learnable common frame, inverses, repeated openings and coherent superpositions of different nonzero pulse areas change the comparison.

For cone parameter \(s=\sin^2\beta\), a tone \(\nu\) and delay \(l\) give \(t=4sz(1-sz)\), where \(z=\sin^2(\nu l/2)\). Choose \(s=(1-\sqrt{2/3})/2\), so \(0\le t\le T=1/3\). At delay \(l=\pi/\omega\), the higher tone has \(t=0\) and the lower has \(t=T\). One balanced order control and a Bell target/reference give a changed-Bell, minus-order count. Its probability is \(f=\eta(1-V)q(1-q)\) at the higher tone and \(b=f+\eta(1+V)q^2T/2\) at the lower tone. Loss is flagged and produces no count. Report the lower tone on any count. Conditional independence of the specimens gives equal-prior success \([(1-f)^N+1-(1-b)^N]/2\).

| Pairs | Switch survival and visibility | Switched success | Ideal chronological ceiling |
|---:|---:|---:|---:|
| 8 | 98%, 99.5% | 95.2099% | 94.8488% |
| 10 | 98%, 99.5% | 97.2273% | 96.6384% |
| 10 | 95%, 99.5% | 96.9521% | 96.6384% |

With one ideal pair the optimal equal-prior success is the same in both orders. A chronological Bell-return test attains the same one-shot total variation as the switch. Multiple fresh pairs allow a different comparison of error probabilities.

## A lower bound on fidelity for every ordinary receiver

Let \(J_t\) be the two-slot Choi matrix for the averaged, fixed-area spin-plus-vacuum contacts. It is affine in \(t\). Its first contact has Choi matrix \(J_A\), independent of \(t\), so \({\rm Tr}_{B_o}J_t=J_A\otimes I_{B_i}\). The core certificate is a real cross matrix \(X\) and the rational number \(c=903/1000\) satisfying

\[
\begin{pmatrix}J_0&X\\ X^\dagger&J_T\end{pmatrix}\succeq0,\qquad
{\rm Tr}_{B_o}X=cJ_A\otimes I_{B_i}.
\]

These properties suffice for **every delay**, including cases where the lower tone changes the axis less. For any pair \(0\le x\le y\le T\) of possible \(t\)'s, let \(w=(y-x)/T\). For \(w<1\) set \(u=x/(1-w)\), which belongs to \([0,T]\). Then \((J_x,J_y)\) is the mixture of \((J_0,J_T)\) with weight \(w\) and \((J_u,J_u)\) with weight \(1-w\). Its positive block matrix has cross term \(wX+(1-w)J_u\). Multiply that term by \(c/[wc+(1-w)]\), a number in \([0,1]\), to give it precisely the required marginal \(cJ_A\otimes I\) while preserving positivity. At \(w=1\) use the endpoint certificate itself. Reversing \(x,y\) takes the adjoint of the cross term. Each allowed delay now has a certificate with the **same marginal**.

A classical delay choice can be included as a dephased register at the second input. The block matrices for each register value form a direct sum, with an identity on that register in the marginal. This permits choosing the lag based on the first output and on earlier packets. For \(N\) specimens, tensor the positive block matrices and retain the two label strings corresponding to all higher tones and all lower tones. Applying any chronological circuit to that positive principal block gives a positive output block with diagonal states \(\rho_0,\rho_1\). Its off-diagonal block has trace \(c^N\). To see this, trace over the last contact using the displayed marginal identity. The circuit's normalization removes the packet's remaining first contact since \(J_A\) is a channel. Iterating removes all \(N\) packets, including their feedback registers.

For any positive block with diagonal states \(\rho_0,\rho_1\), the magnitude of the trace of its off-diagonal block is at most the root fidelity \(F=\|\sqrt{\rho_0}\sqrt{\rho_1}\|_1\). This follows by factoring the off-diagonal block as \(\sqrt{\rho_0}K\sqrt{\rho_1}\) with \(\|K\|\le1\). Thus \(F\ge c^N\). The fidelity bound on trace distance gives the chronological success ceiling \((1+\sqrt{1-c^{2N}})/2\) used in the table. The ideal switch also has a larger asymptotic error exponent in this model since \(c^2>1-q^2T\). [Fidelity and trace distance](https://arxiv.org/abs/quant-ph/9712042)

## Reproducing the cross matrix

Use the real virtual-spin convention and leg order \(A_i,A_o,B_i,B_o\) in the [rotational-channel certificate](../../02-open-systems/check_rotational_linewidth.py). On the occupied spins, let \(P_1\) project the two spin-one Choi sectors onto their antisymmetric component. Index the four-leg permutation matrices \(S_i\) in lexicographic order starting at zero. An explicit occupied-space cross matrix is \(cW\), where

\[
W=\frac{I-P_1}{6075}\big(1404S_0+604S_7-1886S_3-671S_{12}
 -671S_4+854S_{19}-1215S_{15}+1525S_{11}+2740S_1\big).
\]

The checker verifies positivity by a rational Schur complement on the 16-dimensional spin space. Congruence with the same local Choi lift on each leg pair appends the calibrated vacuum response and preserves positivity. The checker verifies the full spin-plus-vacuum marginal of both \(W\) and \(W^\dagger\), and verifies the accuracy thresholds by rational squared inequalities. It runs with the Python standard library. [Exact certificate and ten-pair scores](check_two_tone_affinity.py)
