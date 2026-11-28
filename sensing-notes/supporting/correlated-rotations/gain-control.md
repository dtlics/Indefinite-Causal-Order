# Independently adjustable strengths for both magnetic rotations

Giving an ordinary receiver control of both pulse amplitudes preserves a switch advantage at the half-period linewidth setting. The areas actually applied to the spin are \(f\alpha\) and \(h\beta\), with each amplitude chosen independently before using the packet. The [noise and contact model](../../02-open-systems/correlated-pulse-areas.md) has known variance \(v=\ln4\), covariance \(c=-\ln2\) and axis dot product \(1/2\). Fisher information here is with respect to the **source covariance before attenuation**. The same multiplicative factor converts both sides to local linewidth information at this fixed lag.

| Matched resource | Ordinary, all allowed settings and quantum memory | One switched setting |
|---|---:|---:|
| Fixed number of captured pairs, \(1/2\le \lvert f\rvert,\lvert h\rvert\le1\) | \(F_c/N\le0.14600\) | \(0.1496013\) at \(f=h=1\) |
| Total delivered squared amplitude \(\sum_j(f_j^2+h_j^2)\), \(0.9\le\lvert f\rvert,\lvert h\rvert\le1\) | \(F_c/\sum_j(f_j^2+h_j^2)\le0.08090\) | \(>0.08185\) at \(f=h=0.9\) |

Thus the per-packet gain exceeds **2.46%** with a twofold choice of either pulse amplitude. The second row permits the ordinary receiver to acquire extra fresh pairs with the same delivered quadratic exposure. The switch gains **over 1.17%** by that metric even after both receivers may vary each amplitude over the stated range. Both signs of the covariance are covered on the ordinary side, allowing preselected polarity reversal. Fully discarding a contact on a packet is also harmless since its other contact has a parameter-independent marginal. Gains between zero and the tabulated lower endpoint are open. The certificate concerns separate choices of either strength at this lag. The [adjustable-lag certificate](adjustable-lag.md) treats delay optimization at unit strength.

Each measured nonzero contact acts once on a spin-½. Input states, quantum memory, intervening operations and final measurements are free. The hidden axes and field values are renewed independently for the next packet. Successive complete-pair settings may be updated based on previously observed data. The second row charges fixed-duration pulse power. Shorter interaction time at constant amplitude changes that price, and changing the waveform's capture window can change its spectrum. The two rows answer different resource questions when capture cost dominates transduction or the reverse.

## How the ordinary bounds cover every amplitude in the square

Put \(\lambda=\ln2,\ A=2^{-f^2},\ B=2^{-h^2},\ u=|fh|\). Write \(H=AB\cosh(\lambda u)\), \(S=AB\sinh(\lambda u)/4\), and let \(\epsilon\) be the sign of the effective covariance, including the chosen polarities. Use the positive matrices \(P\otimes P,Q\otimes P,P\otimes Q,Z\) from the [two-rotation proof](certificate.md) and abbreviate them \(J_1,\ldots,J_4\). Put \(K=xL,\ D=J_1-J_2-J_3+J_4\). The four positive-term coefficients of the process \(J\), in order, are

\[
 \tfrac14(1+A+B+H),\quad \tfrac14(1-A+B-H),\quad
 \tfrac14(1+A-B-H),\quad \tfrac14(1-A-B+H).
\]

The remaining term is \(\epsilon S K\). Up to an overall derivative sign, which leaves Fisher information unchanged, \(\dot J=u(\epsilon S D+HK/4)\). The derivative factor \(u\) matters when the reader is estimating the original covariance.

On each rectangular amplitude cell the checker obtains outward rational intervals for these scalar coefficients. For each of the four positive matrices it substitutes the coefficient's lower endpoint. It replaces \(\epsilon S K\) by \(\epsilon S_{\rm mid}K-\Delta S\,(3K^2/2)\), where \(\Delta S\) is the interval half-width. This is a uniform matrix lower bound because \(|K|\preceq3K^2/2\). In the normalized Pauli basis the nonzero eigenvalue magnitudes of \(K=L/2\) are \(2/\sqrt3\) on the span coupling the identity pair to the isotropic two-Pauli sector, and \(2/3\) on the one-Pauli sectors. The resulting matrix \(J_{\rm low}\) is checked strictly positive on every cell.

Only two scalar coefficients enter \(\dot J\). Given these intervals, the four vertices of their rectangle suffice. For each vertex the checker sets \(M=\dot J/2+A_{\rm skew}\) with a common rational skew matrix for the cell, verifies \(\operatorname{Tr}_{B_o}M=0\), and checks the ordinary purification inequalities with \(J_{\rm low}^{-1}\). This upper-bounds the Fisher information throughout the cell by convexity in \(M\) and the inverse ordering \(J^{-1}\preceq J_{\rm low}^{-1}\). The zero-overlap condition gives additive bounds for different-strength fresh packets with arbitrary intervening quantum memory. For the exposure comparison each cell's upper is divided by its smallest possible \(f^2+h^2\). The verifier confirms that the cells tile their entire squares without gaps or overlap. [Standard-library verifier](check_gain.py) · [1,758 per-packet cells](gain-cover.json) · [397 exposure cells](dose-cover.json)

## Extra copies of the stored pulses change the comparison

Allow three ordinary Bell probes to experience each of the two held field values on the same packet. Count how many of the Bell pairs return on each side. Conditional on \(\alpha,\beta\), the return counts are independent binomials with success probabilities \((1+\cos\alpha)/2\) and \((1+\cos\beta)/2\), regardless of the rotation axes. Averaging these 16 outcome probabilities gives **\(F_c=0.167523\)**, above the one-contact switch. The exact checker expands the two binomial likelihoods into Fourier modes and uses \(\mathbb E e^{i(k\alpha+l\beta)}=2^{-k^2-l^2+kl}\), whose covariance derivative is \(-kl\) times this value. The ordinary receiver uses six spin–field interactions per captured pair. This distinguishes a limit on interactions from a limit on sampling windows.
