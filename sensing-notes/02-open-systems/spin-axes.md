# Detecting misalignment between two magnetic axes

**A spin-1 sensor can detect a change in field direction even when the precession angle through each field region is completely randomized.** When the axes differ by \(36.87^\circ\), a quantum switch with 90% interference visibility raises an alarm on **22.23%** of pairs. Every ordinary strategy using each region once and allowing the same **5% false-alarm rate** succeeds on at most **18.43%** of misaligned pairs. Each strategy can prepare an entangled probe, retain quantum memory, and use both contacts for their full duration. The result is a finite-resource calculation. Coherent routing and a wall-clock advantage still need experimental tests. [Derivation](../supporting/symmetry/spin_certificate.tex) · [Exact upper-bound checker](../supporting/symmetry/verify_duals.py)

## What the probe senses

Consider two magnetic regions with local directions \(\boldsymbol n\) and \(\boldsymbol m\). A spin \(j\) crossing a region precesses by an unknown angle \(\chi\) about its local direction. Uniformly randomizing \(\chi\) gives the channel

\[
\Delta_{\boldsymbol n}(\rho)=\frac{1}{2\pi}\int_0^{2\pi}
      e^{-i\chi J_{\boldsymbol n}}\rho\,e^{i\chi J_{\boldsymbol n}}\,d\chi
    =\sum_{m=-j}^{j}P_{m,\boldsymbol n}\rho P_{m,\boldsymbol n}.
\]

This is also the channel of an unread projective spin measurement. The pulse area and individual magnetic outcome are inaccessible. The two regions have independent pulse areas. In the switched experiment, each region supplies the same pulse-area realization on both possible order paths. The common external orientation is isotropic and unknown. The relative angle \(\theta\) is fixed within the pair. The task is to decide whether the axes have departed from alignment. It senses an unoriented axis, so reversing a magnetic axis gives the same dephaser.

The switch uses a maximally mixed spin and a control qubit initially in \(|+\rangle\). Its \(|-\rangle\) output is dark under perfect alignment and full visibility. With \(d=2j+1\) and \(P_L\) the Legendre polynomial of degree \(L\), its ideal alarm probability is

\[
p_{\rm sw}(\theta)=\frac12\left[1-\frac1d
   \sum_{L=0}^{d-1}P_L(\cos\theta)^2\right].
\]

The formula follows because an unread spin measurement preserves only the axis-aligned component of each tensor rank. The overlap of two such rank-\(L\) components is \(P_L(\cos\theta)\). Your earlier incompatibility measurement supplies the switch observable. The ordinary converse below specializes the comparison to physical spin rotations and includes a finite false-alarm allowance. [Gao, Li et al.](https://doi.org/10.1103/PhysRevLett.130.170201)

## Results at the same false-alarm rate

Let \(\eta\) be the calibrated visibility of the order control. The observed alarm probability is \(\alpha+\eta p_{\rm sw}(\theta)\), with \(\alpha=(1-\eta)/2\) on aligned pairs. The ordinary receiver can use ideal readout and optimize its entire decision rule under the same allowance \(\alpha\). The table rounds ordinary upper bounds upward.

| Spin | Misalignment | Switch visibility | False-alarm allowance | Switch true positives | Ordinary true positives, at most | Detection probability gain, at least |
|---|---:|---:|---:|---:|---:|---:|
| 1 | \(16.26^\circ\) | 100% | 0% | 4.996% | 2.872% | 1.7396× |
| 1 | \(16.26^\circ\) | 99% | 0.5% | 5.446% | 3.614% | 1.5072× |
| 1 | \(36.87^\circ\) | 90% | 5% | 22.226% | 18.427% | 1.2062× |
| 1 | \(36.87^\circ\) | 80% | 10% | 25.312% | 24.041% | 1.0528× |
| \(3/2\) | \(16.26^\circ\) | 98% | 1% | 9.624% | 6.627% | 1.4524× |

The two angles use \(\cos\theta=24/25\) and \(4/5\). At spin 1, full visibility and \(16.26^\circ\), the exact switch probability is \(468391/9375000\). The ordinary upper bound is the rational number \(8615893541/300000000000\). The checker verifies the dual inequalities using exact rational arithmetic and rigorous bounds on the angular-momentum coefficients. The finite-angle gains are per pair. Converting them into sensitivity per second requires apparatus efficiency and cycle times. [Exact results](../supporting/symmetry/exact-results.txt)

## How close can an ordinary probe get?

An explicit ordinary strategy sends one member of a spin singlet through each region and keeps its entangled partner. After the first contact, a measurement can identify a tensor rank \(a\), uniformly distributed from \(0\) to \(d-1\), and leave a directional state \(|a,0;\boldsymbol n\rangle\). The second contact independently supplies \(b\) and \(|b,0;\boldsymbol m\rangle\). Couple these two states and measure their total angular momentum \(K\). An odd value of \(a+b-K\) rules out alignment.

This readout has ideal small-angle alarm probability \((d^2-1)\theta^2/24+O_d(\theta^4)\). The switch gives \((d^2-1)\theta^2/12+O_d(\theta^4)\). A fixed-order receiver can therefore collect at least half of the switch's local angular signal for every spin size. Optimizing over all one-pair testers gives certified switch gains of at least 1.7503×, 1.7386×, 1.7328×, and 1.7295× in the ideal zero-false-alarm quadratic coefficient for spins \(1,3/2,2,5/2\), respectively. The spin-\(1/2\) calculation recovers the earlier project benchmark of \(9/64\) for ordinary detection and \(1/4\) for the switch. [Angular-momentum derivation](../supporting/symmetry/symmetry.tex) · [Earlier qubit calculation](https://github.com/dtlics/Indefinite-Causal-Order/blob/358bc83a999e6f9e406d2716cae73f935017d8ed/research/topics/nr-noisy-recovery/alignment.md)

## Which laboratory controls change the conclusion?

For magnetic regions of finite length, the tilt remains detectable while neighboring spin levels retain some coherence. At 25% retained coherence, a 36.87° tilt and 90% visibility, switched detection is 15.198%, above the ordinary ceiling of 13.207% at the same 5% false-alarm allowance. For sufficiently short exposures, a conventional spin-singlet measurement wins. [Finite-duration magnetic contacts](finite-dephasing.md)

- **An exposed measurement record changes the sensor.** A receiver that sees the magnetic projection labels or can probe each field before its random phase has accumulated has a richer experiment. The bound applies to two intact, unread contacts.
- **Bidirectional optics needs an extra benchmark.** In reciprocal optics, going backward through a device can transpose its forward transmission matrix. Given coherent forward and reverse choices, an ordinary receiver can apply \(A\) to one arm of a Bell pair, then route \(B\) forward through that arm or \(B^T\) backward through the other. These paths produce \(BA\) and \(AB\) in the same temporal order of device use. For noisy contacts this also requires the appropriate transpose on the same individual environmental branches. The hardware comparison must establish exactly which directional controls are present. [Measured multimode-fiber reciprocity](https://arxiv.org/abs/2007.06996)
- **A fixed plane of axes can remove the gain.** For linear polarization analyzers with axes on one known great circle, a common basis makes all their projectors real symmetric. The Bell-pair routing strategy can then reproduce the switch measurement with forward passages alone. The finite-spin advantage uses a genuinely three-dimensional unknown orientation.
- **Visibility is one specific noise model.** The finite-error table covers calibrated attenuation of the order coherence, equivalently a symmetric readout-bit error. Angle-dependent leakage, unequal losses, dephaser drift between the two paths, and persistent axes across many pairs require new comparisons.
