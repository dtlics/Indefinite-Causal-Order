# Reading a continuous force with a qubit in a lossy resonator

A qubit can acquire the phase of a weak force while the resonator experiences that force continuously. Two calibrated displacements in ordinary chronological order suffice. Closing the resonator trajectory erases its record of the qubit, but escaping excitations still reduce the qubit visibility. A larger final displacement can improve the single-window sensitivity when the resonator may be discarded. Trapped-ion experiments have used spin-motion echoes to map weak displacements to a spin rotation. [Gilmore et al.](https://arxiv.org/abs/2103.08690) · [Lossless continuous-force comparison](../../01-waveforms/continuous-force-window.md)

## What one lossy window measures

Use a rotating frame with amplitude decay \(r=e^{-\kappa\tau/2}\), power transmission \(\eta=r^2\), and bath thermal variance \(V=2N+1\) in vacuum units. Apply \(D(s\beta)\) at time zero and \(D(-s b)\) at \(\tau\), with \(s=\pm1\) the qubit's \(Z\) eigenvalue. The classical force \(f(t)\), in displacement per unit time, acts on both branches. The output displacement due to the force alone is

\[
\alpha=\int_0^\tau e^{-\kappa(\tau-t)/2} f(t)\,dt .
\]

For any independent initial resonator state \(\rho\), the \(+,-\) qubit coherence is multiplied by

\[
C=e^{4i\,\mathrm{Im}(b^*\alpha)}
    e^{-2V(1-\eta)|b|^2}\,
    \mathrm{Tr}\,[\rho D(2\beta-2rb)] .
\]

Indeed, the driven attenuator acts on the initial off-diagonal operator \(D(\beta)\rho D(\beta)\) by ordinary attenuation followed by \(D(\alpha)\). In the trace, the terminal pulses become \(D(-2b)\). Commuting this through the force displacement gives the stated phase. The adjoint thermal attenuator sends \(D(-2b)\) to \(e^{-2V(1-\eta)|b|^2}D(-2rb)\). The two remaining initial displacements combine symmetrically, with no additional Weyl phase. The radiated force field is already included in this reduced calculation. In particular, omitting the final pulse gives no spin signal. [Gardiner and Collett, input-output theory](https://painterlab.caltech.edu/wp-content/uploads/2019/06/qe_input_output_damped_quantum_systems.pdf)

If the initial mode is thermal at the bath temperature, then

\[
|C|=\exp[-2V\{(1-\eta)|\beta|^2+|b-r\beta|^2\}] .
\]

**Close the output** with \(b=r\beta\). The qubit phase is \(4\,\mathrm{Im}(r\beta^*\alpha)\) and the visibility is \(\nu=e^{-2V(1-\eta)|\beta|^2}\). Both spin branches leave the oscillator in the same displaced thermal state. In fact it factorizes from the spin and its reference: passive mixing preserves the product of equally occupied thermal modes, and after the last pulse only the outgoing bath displacements depend on the spin. **Suppress dependence on the initial state** with \(\beta=rb\). This sets the characteristic function in \(C\) to one for every \(\rho\), but the final branch separation is \(2(r\beta-b)\).

A single complex displacement averages over force histories. For \(f(t)=f_0e^{i\omega t}\), \(\alpha=f_0(e^{i\omega\tau}-r)/(\kappa/2+i\omega)\). At a nonzero integer bin \(\omega=2\pi k/\tau\), the amplitude relative to resonance is \((\kappa/2)/\sqrt{(\kappa/2)^2+\omega^2}\). Damping fills the zeros of the rectangular lossless filter.

## A qubit gate that can be reused

For a common force and matched thermal initialization, the closed window acts on an arbitrary qubit and reference as an ideal phase rotation followed by a \(Z\) fault of probability \(p=(1-\nu)/2\). Replacing the common final resonator by a fresh thermal mode is therefore permissible. Reset time and the loss of any continuously present signal during reset count toward acquisition. Keeping the final mode instead carries its common displacement into the next window. Independent reset windows interleaved with arbitrary coherent controls have half-diamond error at most \(1-\prod_\ell(1-p_\ell)\) relative to the ideal sequence, by conditioning on the event that every fault is absent. The finite integration kernel above still determines the ideal rotation in each window.

The common-force condition matters in a frequency search. If a superposed address selects the physical force waveform or mixer, the discarded modes can reveal that address. For example, compare no drive with a kick \(d\), a segment of power transmission \(\eta_1\), and a canceling kick \(-\sqrt{\eta_1}\,d\). Both final resonator amplitudes vanish. The emitted amplitudes differ by \(\sqrt{1-\eta_1}\,d\), reducing the address coherence by \(e^{-V(1-\eta_1)|d|^2/2}\). Resetting the resonator cannot restore it. Algorithms that place the address dependence in coherent controls outside an identical force primitive avoid this particular leakage.

## Best final pulse for a local quadrature measurement

Let \(\alpha=\alpha_0+\theta h\) locally, where the signal direction \(h\) is known. A Ramsey measurement in quadrature with the nominal phase attains the spin Fisher information \(F=16|C|^2[\mathrm{Im}(b^*h)]^2\). Choose \(\beta\) and \(b\) along the measured quadrature so that \(|\mathrm{Im}(b^*h)|=|b||h|\). At fixed added input occupation \(E=|\beta|^2\) with freely chosen pulse phase, the optimum final magnitude for a matched thermal input is

\[
|b|_*=\frac{r\sqrt E+\sqrt{r^2E+1/V}}{2}.
\]

This optimizes the **spin readout** with unrestricted final pulse strength. Optimizing both pulses gives \(\beta=rb\), \(|b|^2=[4V(1-\eta)]^{-1}\) and \(F=4|h|^2/[eV(1-\eta)]\) for \(0<\eta<1\). Constraining the output to close reduces that optimum by a factor \(\eta\). The excitation generated by the readout pulse, and any further time needed to implement it, have separate costs.

At \(N=0,\ \eta=0.8,\ E=1,\ |h|=1\), the closed pulse gives **5.751** units of Fisher information and the optimized final pulse gives **7.358**. An ordinary squeezed-vacuum input with the same one added quantum, followed by homodyne, gives **11.86**. The latter follows from \(F=4/[1-\eta+\eta(\sqrt{E+1}-\sqrt E)^2]\). Homodyne produces a classical result while the closed pulse supplies a coherent gate for further processing.

With unrestricted input energy the one-window Fisher information of any receiver using the output mode and ancillary memory is bounded by \(4|h|^2/[V(1-\eta)]\). A beamsplitter model can put the unknown displacement in a thermal environment input of amplitude \(\theta h/\sqrt{1-\eta}\). That one mode has exactly this displacement Fisher information, which cannot increase under the parameter-independent beamsplitter or output measurement. Arbitrarily strong input squeezing followed by homodyne approaches the bound. This comparison treats the output field lost during the window as inaccessible. [Numerical verifier](check_continuous_force_transduction.py)
