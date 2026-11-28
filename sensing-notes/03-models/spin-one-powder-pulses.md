# A relative pulse sign in a randomly oriented spin-1 specimen

A spin-1 probe can read the relative sign of two specified pulses without knowing the specimen's orientation. Routing the **same spin** through both sites in a superposition of orders gives **93.301%** equal-prior success in one packet. Two stationary spin-1 probes attain **at most 91.042%**, even with entangled reference systems, a joint measurement and coherent choices of pulse time, inverse and bypass. The moving readout reduces one-packet error by **at least 25.2%**. This comparison allows only one encounter at each site and excludes communication between the two local contacts. The optimum for a moving receiver with a definite order remains open for this powder.

## A specified pair of magnetic and quadrupolar couplings

Use the three-dimensional Cartesian representation of spin one. A physical rotation acts as a **real** $R\in SO(3)$. In the body frame write $\omega=e^{2\pi i/3}$, $Z=\operatorname{diag}(1,\omega,\omega^2)$ and $X|j\rangle=|j+1\bmod 3\rangle$. The two field patterns share a fixed complex matrix

\[
v=(-2-i,\ 1+2i,\ -1-2i)^T,\qquad W=I-2vv^\dagger/15 .
\]

The specimen takes a uniformly unknown physical orientation $R$ that stays constant through both contacts. The first contact applies $A=RWZW^\dagger R^T$. The other applies $B_h=RWX^h W^\dagger R^T$, where $h=+1$ or $-1$ is unknown. A single setting uses one intact pulse at each site. Polarity reversal is available to the stationary receiver even coherently. There is no independent random scalar phase at either site. The matrix $W$ specifies the body-frame tensors once, so the only rotational nuisance in an acquisition has three real parameters.

These gates have explicit spin Hamiltonians. For $V=Z,X$, the traceless Hermitian generator $D_V=(V-V^\dagger)/(i\sqrt3)$ has eigenvalues $0,\pm1$ and $\exp[i(2\pi/3)D_V]=V$. Each pulse integrates the dimensionless generator $(2\pi/3)RW D_VW^\dagger R^T$, with an additional factor $h$ at the second site. In the Cartesian spin basis, the imaginary antisymmetric part of a Hermitian generator is a magnetic dipole term and its real symmetric traceless part is a quadrupole term. Each body-frame generator above contains both. A magnetic field and a biaxial electric-field gradient or tensor light shift can represent these two terms. In this decision, reversing $h$ reverses the entire second generator, and its eigenvalue spacings stay fixed. A sign reversal just of the Zeeman field specifies another sensing task.

Spin-triplet magnetic and electric couplings have been measured with single NV defects, and vector and tensor light shifts have been separated by multistate atomic interferometry. Neither experiment realizes these two prescribed field tensors on one coherently routed spin. An implementation needs them on a common body frame, the stated integrated strengths, matched route phases, and an orientation that is unmeasured during the packet. A calibrated, programmed random mount provides a possible model test. [Dolde et al., single-spin electric-field sensing](https://arxiv.org/abs/1103.3432) · [Multistate tensor light-shift measurement](https://doi.org/10.1103/PhysRevA.107.053308)

## Readout and comparisons

Because $AB_h=\omega^h B_hA$, the target in the two moving histories ends in the same state up to phase. Equal order amplitudes give a control qubit $(|0\rangle+\omega^h|1\rangle)/\sqrt2$. Measuring its $Y$ quadrature gives success $(2+\sqrt3)/4$ for **every** body orientation. The trace distance of this direct readout is $\sqrt3/2$. Independent loss and symmetric fringe noise scale its distance by the product of retained throughput and visibility. A product above **0.94782** still beats the certified ideal stationary bound. The many-packet optimum for a specimen that retains its orientation across runs remains open.

The physical choice of tensors matters. With $W=I$, real rotations leave $A^T=A$ and $B_h^T=B_h^\dagger$. Stationary probes can then put the gates on opposite halves of a maximally entangled qutrit pair, choose the local inverses by branch, and transpose one output branch by swapping its registers. This supplies both order amplitudes. Pure electric-quadrupole or pure magnetic pulses likewise have special time-reversal properties. The mixed tensors in the specified $W$ give a finite separation even when polarity reversal is free. A source that directly supplies transposed actions opens the same stationary simulation. Two-way messages and shared entanglement between the contacts can instead teleport the internal state, recovering the transported experiment at the price of communication and entangled pairs. [Powder quadrupole comparison](powder-axes.md) · [Complex three-mode model with a definite-order bound](../supporting/response/stationary-qutrit-weyl.md)

If this **same orientation** can be reused, two inverse calls at one site suffice to select coherently between $U$ and $U^T$ for either native qutrit gate. To produce $U$, run both inverse calls in series, since $U^3=I$. To produce $U^T$, apply the inverse calls on the two factors of the antisymmetric two-qutrit code. On this three-dimensional subspace $\bigwedge^2 U^\dagger$ acts as $U^T$ because $\det U=1$. A known local decoder recovers the qutrit. With two contacts per site one can therefore synthesize the moving phase qubit using fixed probes, and four contacts per site suffice for a perfect two-phase decision. How long the orientation persists relative to the repetition period is a physical resource.

The order phase itself has precedents. Fourier promises for permutations of gates, a photonic one-use commutation test, and optical estimation of a continuous Weyl-displacement phase all use order interference. The finite comparison here concerns two mixed spin-1 couplings, physical powder averaging, and stationary probes with coherent inverses. [Araújo, Costa and Brukner, gate-order promises](https://arxiv.org/abs/1401.8127) · [Procopio et al., photonic commutation test](https://doi.org/10.1038/ncomms8913) · [Optical displacement-phase experiment](https://doi.org/10.1038/s41567-023-02046-y)

## How the stationary upper bound is certified

At each stationary site a complete static encounter is equivalent to a coherently controlled choice of $I,U,U^\dagger$ followed by unrestricted local processing. The early and late copies of the same choice can be recorded in an ancillary register. Interactions and measurements within a station can be deferred around its one unknown call, and there is no data transfer from the other station before that call. The pair is therefore one parallel controlled channel with nine possible pairs of local labels $s$. For a fixed input marginal, keep its purification and optimize the final measurement. The resulting output trace distance is concave in the input marginal, since a purification of a mixture can retain the component label. Averaging the marginal over known local label phases and common physical rotations incurs no loss. The two spin-1 inputs decompose into total spins $j=0,1,2$ with multiplicity one. Every relevant marginal thus has the form

\[
\sigma=\bigoplus_s\sum_{j=0}^{2}\frac{q_{sj}}{2j+1}P_j,\qquad q_{sj}\geq0,\qquad\sum_{sj}q_{sj}=1 .
\]

The coherences of the clock remain accessible in the purification. To bound this experiment, first draw the orientation from a finite distribution $\mu$. Use $R=GTH$ with $G,H$ independent uniform proper signed coordinate permutations, $t=(1,2,3)^T$ and $T=tt^T/7-I$. There are $24^2=576$ equally weighted draws. An independent common left Haar rotation of this finite ensemble produces the actual powder. On the physical output and purifying reference it acts by a known joint unitary for each rotation, since $\sigma$ is rotation invariant. Averaging can only decrease trace distance. This proves an upper bound using the finite distribution, without requiring it to integrate Haar moments exactly.

Let $\Delta$ be the difference of the two unnormalized Choi matrices of this finite ensemble, with the matching input and output control labels stored as one block index $s$. Each word has output and input spin dimensions nine. Choose a strictly positive filter $S$ that multiplies input sector $(s,j)$ by $k_{sj}$ and acts trivially on the output. If $Y\succeq\pm S\Delta S$, then

\[
D_{\rm stationary}\leq \max_{s,j}
\frac{\operatorname{Tr}[(|s\rangle\langle s|\otimes I_{\rm out}\otimes P_j)Y]}
{2(2j+1)k_{sj}^2}.
\]

Indeed, congruence by $\sqrt{\sigma^T}S^{-1}$ supplies a common upper and lower envelope for the output Choi difference on a purified probe. Its trace bounds the trace norm, and maximizing the resulting linear functional of $q$ yields the displayed expression. The Cartesian total-spin projectors used here are real.

The checker constructs all 576 orientations from rational rotations, uses a rational bracket for $\sqrt3$ and rounds the filtered amplitudes to an integer grid. A numerical eigendecomposition proposes two factors, which are rounded to integers. Their positive Gram matrices give a dual envelope. Exact integer residuals and an analytic bound on the initial rounding error inflate this envelope to cover the physical channels. The certified **trace distance is below 0.82083**. The eigensolver does not decide whether the certificate passes. [Run the independent NumPy certificate](check_spin_one_powder_pulses.py)
