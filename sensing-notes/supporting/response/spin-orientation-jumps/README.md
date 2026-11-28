# Can an unknown spin orientation hide the direction of a jump?

**Yes, for sufficiently rare jumps.** Three visits to a spin-one system can give a sensing advantage even if the only hidden variable is its physical orientation. At 0.02 jumps per visit in the Cartesian encoding below, the three-route switch identifies the direction with **52.7406%** success. Every receiver using the three visits in definite order, with any quantum memory and adaptive operations, achieves **at most 52.5162%**. The relative increase in binary discrimination bias, \(2P-1\), is at least 8.9%. At 0.20 jumps per visit an ordinary receiver overtakes the cyclic count measurement. The operating point and the physical meaning of the clock both matter.

## Two realizations of a spin-one clock

A cell applies \(Z X^{hN}\), where \(Z|j\rangle=\omega^j|j\rangle\), \(X|j\rangle=|j+1\bmod3\rangle\), \(\omega=e^{2\pi i/3}\), and \(N\) is a Poisson count with mean \(\lambda\). Compare directions \(h=\pm1\) with equal priors. Three independent cells share one unknown spatial orientation throughout the packet. The actual matrices are conjugated by the spin-one representation of that rotation. Haar averaging over \(SO(3)\) gives the minimax comparison: a receiver can randomize its own reference orientation to make its average performance uniform. Each opaque cell offers one forward contact of fixed duration. Access to its physical jump records, a calibration probe, or distinguishable emission times can change the result. [Poisson sensing model and emission-timing comparison](../../../02-open-systems/poisson-qutrit-noise.md)

| Encoding of \(j=0,1,2\) | Physical clock \(Z\) | Physical shift \(X\) |
|---|---|---|
| Magnetic states \(m=-1,0,+1\) | A \(120^\circ\) axial spin rotation, up to sign convention and global phase | Cyclic population and coherence transfer through all three magnetic levels |
| Cartesian vector states \(x,y,z\) | Three different phases along the orthogonal axes, obtainable from a spin-quadrupole Hamiltonian | A real \(120^\circ\) rotation around \((1,1,1)\) |

In the Cartesian spin-one representation \(J_a^2=I-|a\rangle\langle a|\); hence weighted squared spin components implement the clock. A magnetic Zeeman field alone gives different hardware. Strain-mediated spin control and coherent cyclic driving of the three levels of a single diamond defect have been demonstrated. Turning these controls into three matched cells with independent, orientation-fixed stochastic kicks remains an experimental requirement. A single propagating light ray has two transverse polarizations, so a three-mode optical implementation would need an actual vector representation across its modes. [Single-spin strain coupling](https://doi.org/10.1038/ncomms5429) · [Three-level closed-loop spin experiment](https://doi.org/10.1038/s41567-018-0231-8)

## Counting rare jumps

One call contains no sign information after averaging the orientation. Under spin rotations a single operator separates into scalar, vector and quadrupole components, each occurring once. The normalized squared lengths of these components for \(ZX\) and \(ZX^{-1}\) agree: \((0,1/6,5/6)\) in the magnetic basis and \((0,1/2,1/2)\) in the Cartesian basis. The rotation average depends only on those lengths. Two or more calls share the same frame, which allows an ordinary receiver to compare components across calls.

The three cyclic orders reveal the total signed count modulo three. This follows from the Weyl commutation phase independently of the spin orientation. With \(u=3\lambda\), their trace distance near zero is

\[
D_3=\frac{2}{\sqrt3}e^{-3u/2}\sin(\sqrt3 u/2).
\]

A two-route switch of one cell with a two-cell block gives \(D_2=\sqrt3 D_3/2\). Both experiments use three elementary cells per packet. Let \(C\) bound the best ordinary trace distance *conditional on exactly one jump*, with its cell uniformly random. An ordinary receiver may be given that flag, and even the correct hypothesis whenever two or more jumps occur. A zero-jump packet is common to both hypotheses. This gives

\[
D_{\rm fixed}\le u e^{-u} C+1-(1+u)e^{-u}.
\]

The certified bounds are \(C\le0.9531358925\) in the magnetic encoding and \(C\le0.8599874664\) in the Cartesian encoding. The latter is below \(\sqrt3/2\), giving a weak-signal advantage even for the two-route switch.

| Encoding | Mean per cell | Route protocol | Routed success | Any definite order, at most | Required survival × visibility |
|---|---:|---|---:|---:|---:|
| Magnetic | 0.007 | Three cyclic orders | 51.01738% | 50.99087% | 0.9740 |
| Cartesian | 0.020 | Three cyclic orders | 52.74055% | 52.51620% | 0.9182 |
| Cartesian | 0.001 | Two orders | 50.12932% | 50.12884% | 0.9963 |

The last column gives sufficient thresholds rounded upwards, assuming a flagged loss event and uniform independent reduction of the route coherences. At Cartesian \(\lambda=0.007\), 95% survival and 95% visibility give **50.91818%** success versus the ideal definite-order ceiling **50.89510%**. The two-route example gains less than 0.0005 percentage points per packet and demands substantially higher visibility. All bounds concern one three-cell decision. A persistent physical orientation over many packets gives the ordinary receiver opportunities for calibration.

## How the ordinary bound is certified

Form the difference \(\Delta\) of the unnormalized six-leg Choi operators for the two directions conditional on one jump, averaging over its position and over the common spatial rotation. Transform the input dual spins to ordinary spin-one representations. Coupling the six spins sequentially decomposes \(\Delta\) as \(\bigoplus_J I_{2J+1}\otimes\Delta_J\). The largest multiplicity block is \(40\times40\). For each spin \(J\), the source checker computes the Gram matrices of the two sets of projected Choi vectors using signed square roots of exact rational Clebsch–Gordan coefficients. It controls the operator-norm error of every rounded block below \(10^{-7}\).

In chronological input–output leg order, a normalized tester sums to \(X_5\otimes I_6\), with \(\operatorname{Tr}_5 X_5=X_3\otimes I_4\) and \(\operatorname{Tr}_3 X_3=\rho_1\otimes I_2\). Hermitian dual variables obey

\[
Y\succeq\pm\Delta,\qquad B\otimes I_5\succeq\operatorname{Tr}_6Y,\qquad
A\otimes I_3\succeq\operatorname{Tr}_4 B,\qquad
tI_1\succeq\operatorname{Tr}_2 A .
\]

Applying these inequalities to the positive tester effects gives \(C\le t/2\). Tensoring a rotation-invariant operator by identity copies its multiplicity blocks into the allowed next spins. Tracing out that spin sends a block with total spin \(J\) to its parent \(j\) with factor \((2J+1)/(2j+1)\). The verifier checks all these inequalities by integer multiplication and diagonal dominance after subtracting an explicit positive matrix factor. The archived bounds are \(57188153550/60000000000\) and \(51599247984/60000000000\). Running the check requires Python and NumPy. [Verifier](check.py) · [Angular-momentum calculation](source.py) · [Magnetic certificate](magnetic.npz) · [Cartesian certificate](cartesian.npz)

## Where the conventional experiment wins

At \(\lambda=0.20\), the ideal three-route count gives **61.6556%** in either encoding. In the magnetic case, maximally entangle the ten-dimensional total-spin \(J\le1\) subspace of the three incoming spins with a memory. Pass one spin through each cell and measure the outputs jointly with the memory. The rounded measurement in the verifier guarantees **62.5430%**. Evaluating the Helstrom measurement for this input gives 62.5456%. The preparation and readout respect collective rotation, so the result holds for every fixed unknown physical orientation.

In the Cartesian case, a chronological receiver can condition the next input on angular momentum retained in memory. A feasible receiver with rational intermediate weights reaches **at least 61.96%**, also above the cyclic measurement. The strong arbitrary-basis result at the same jump rate relies on the larger hidden \(SU(3)\) ensemble. These counterexamples concern the specified cyclic observable; a joint optimization of other switched protocols could yield different results. [Ordinary receiver calculations](ordinary.py)
