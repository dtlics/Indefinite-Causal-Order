# What a switched nuclear quench measures in a diamond spin bath

A conventional Hahn echo on a nitrogen-vacancy (NV) electron reproduces both the signal **and the nuclear state left after each readout** of a coherent exchange of its two conditional bath evolutions. This equality holds for a correlated, non-Gaussian nuclear bath. At equal dwell times it requires one electron and one intermediate microwave inversion. Under an additional preparation condition, the same signal has a direct interpretation as a characteristic function of energy transferred to the nuclei.

## Two different meanings of identical contacts

In the secular NV model the electron level selects the nuclear Hamiltonian. In units with \(\hbar=1\), write \(H_0\) for the nuclear Hamiltonian at electron level \(0\) and \(H_1\) for the Hamiltonian at level \(-1\). For two dwells of duration \(t\), set \(A=e^{-itH_0}\) and \(B=e^{-itH_1}\). An ordinary electron superposition, followed by a microwave inversion halfway through, produces the two nuclear histories \(W_0=BA\) and \(W_1=AB\). After a known relabeling of the electron, its phase-resolved readout gives the nuclear measurement operators

\[
 M_\pm(\theta)=\tfrac12(W_0\pm e^{i\theta}W_1),\qquad
 z=\operatorname{tr}(\rho W_0^\dagger W_1).
\]

These are exactly the operators for an order qubit that chooses between the two histories and is measured in the same basis. Every conditional update \(M_\pm\rho M_\pm^\dagger\), and therefore every later measurement after identical feedback or compensation, agrees. If the physical interaction acts identically on either of two accessible meter registers and a shared sample, controlled exchange of the meter registers before and after the fixed chronology similarly reproduces a coherent exchange of their labels. This last construction requires coherent access to both meters.

If a fresh, independently reset nuclear bath is used on each contact, the reduced NV channel instead has diagonal Kraus operators in the electron level basis. Indeed, all matrix elements of the joint controlled evolution taken between initial and final bath basis states are diagonal on the NV. All Kraus products commute, so the switch of two such channels is just their ordinary composition tensored with the identity on the order control, even on entangled inputs. Swapping two copies of exactly the same microscopic unitary on the same degrees of freedom likewise leaves the two paths identical. The Hahn signal comes from the two different *conditional* Hamiltonians of the shared interaction. [Chronological response spectroscopy](../../02-open-systems/chronological-response.md) · [Two contacts to shared nuclei](../../02-open-systems/shared-spin-sources.md)

Jerger et al. prepared polarized \(^{13}\mathrm C\) baths and used ordinary phase-resolved echoes to reconstruct axial and transverse polarization. At their measured Larmor frequency of 335 kHz and total echo time near \(1.5\,\mu\mathrm s\), the Gaussian theory gives an axial phase \(\bar p_z\epsilon/2\). They measured coupling strengths \(\epsilon=0.110(9)\) and \(0.68(5)\) on two NV centers. They also applied a compensating echo on the opposite NV transition to reduce preparation drift over repeated measurements. This matters for a comparison on the same repeatedly polarized specimen. [Jerger et al., experiment](https://journals.aps.org/prxquantum/abstract/10.1103/PRXQuantum.4.040315) · [Pulse details, fitted couplings and compensation](https://arxiv.org/html/2303.02233)

## Energy transferred by a fixed quench

Let \(A=e^{-iuH_0}\) and \(B=e^{-itH_1}\), and suppose the prepared bath obeys \([\rho,H_0]=0\). Choose a joint eigenbasis of \(\rho,H_0\), with energy \(E_n\) and population \(p_n\). Exact expansion gives

\[
 z(u,t)=\operatorname{tr}(\rho A^\dagger B^\dagger AB)
 =\sum_{mn}p_n |B_{mn}|^2 e^{-iu(E_m-E_n)}.
\]

The distribution is that of two projective measurements of \(H_0\), before and after applying the same quench \(B\). For an externally driven cycle that starts and ends at \(H_0\), this energy difference is the inclusive two-measurement work. With coherent superpositions between distinct initial energies, the echo generally gives complex Fourier weights, and the probability interpretation requires initial energy dephasing. Jerger et al. explicitly observed transverse nuclear polarization. Their equal-duration Hahn sequence measures only \(z(t,t)\). Varying its duration changes the quench and the counting time together. Ancilla interferometers for work distributions have independent precedents. [Dorner et al.](https://arxiv.org/abs/1301.7021) · [Mazzola, De Chiara and Paternostro](https://arxiv.org/abs/1301.7030)

An ordinary extension separates the two times. Store the branch bit in a protected ancilla and use it to set the electron level. Branch zero holds level \(0\) until time \(u\) and level \(-1\) thereafter. Branch one holds level \(-1\) until time \(t\) and level \(0\) thereafter. At time \(u+t\), reversibly reset the electron to a common level and read the ancilla in two equatorial bases. If \(u\ne t\), two branch-selective level changes occur at the two distinct clock times. In the middle interval the electron levels agree, so the ancilla must retain the branch coherence. This construction uses known conditional controls, stationary Hamiltonians throughout the sequence and total free-evolution time \(u+t\), plus control overhead. A single common mid-sequence inversion implements the equal-duration case. For seven spin-\(1/2\) nuclei with \(H_0=\omega\sum_j I_{z,j}\), the energy changes have fifteen possible values. Seven complex settings \(u_k=2\pi k/(15\omega)\), \(k=1,\ldots,7\), together with normalization and conjugation determine the ideal distribution by Fourier inversion. The longest extra dwell is \(1.39\,\mu\mathrm s\) at 335 kHz. Reconstruction accuracy still depends on the number of independent preparations and readout contrast.

## A four-nucleus signal at measured coupling strengths

Take the seven hyperfine couplings fitted for NV B in Table 1 of Jerger et al. and neglect internuclear interactions during the echo, as in their model. For nucleus \(j\) in its local transverse frame, \(H_{0j}=\omega Z/2\) and \(H_{1j}=[(\omega-A_{\parallel j})Z-A_{\perp j}X]/2\). At total echo time \(\tau=2t\), write \(K_j=A_j^\dagger B_j^\dagger A_jB_j=a_jI+i\mathbf b_j\cdot\boldsymbol\sigma\). With \(\Omega_j^2=(\omega-A_{\parallel j})^2+A_{\perp j}^2\) and \(q_j=(A_{\perp j}/\Omega_j)^2\sin^2(\Omega_j\tau/4)\), direct multiplication gives

\[
 a_j=1-2\sin^2(\omega\tau/4)q_j,\qquad b_{jz}=\sin(\omega\tau/2)q_j,\qquad |\mathbf b_j|=\sqrt{1-a_j^2}.
\]

Compare two hypothetical states \(\rho_\pm=2^{-7}(I\pm P)\), where \(P\) is a product of four single-nucleus Pauli operators \(\mathbf n_j\cdot\boldsymbol\sigma\) on the four strongest transverse couplings and identity elsewhere. Every one-, two- and three-nucleus marginal agrees. The two echo outputs have trace distance

\[
 D=\left|\prod_{j=1}^4(\mathbf b_j\cdot\mathbf n_j)\prod_{j=5}^7a_j\right|.
\]

An ordinary electron \(X\) measurement attains it, with equal-prior success \((1+D)/2\). At \(\tau=1.5\,\mu\mathrm s\), choosing four axial parities gives \(D=0.00002224\). Choosing each local parity axis along its calibrated \(\mathbf b_j\) gives \(D=0.01722\). At \(2.5\,\mu\mathrm s\), axes selected for that time give \(D=0.12785\), or **56.39%** success in one ideal shot. The axis-aligned hypothetical states change with the selected time and need local preparation. Only the coupling parameters were experimentally fitted. The echo expression applies directly to these correlated nuclear states without a Gaussian expansion. The small axial result illustrates why a sharp distinction between higher-order correlations need not produce a large measured fringe. Ordinary sequential NV measurements have also resolved fourth-order nuclear-spin correlations experimentally. [NV B coupling table](https://arxiv.org/html/2303.02233#S2) · [Conventional nonlinear spectroscopy](https://doi.org/10.1038/s41467-022-32610-8) · [Numerical and operator checks](check_nv_quench_work.py)
