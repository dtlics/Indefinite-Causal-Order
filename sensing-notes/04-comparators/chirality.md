# Can pulse order reveal molecular handedness?

**Yes. A switched pair of microwave pulse sequences can distinguish the hands of an ideal three-level molecule. With the same pulses, an ordinary receiver does better.** At equal prior probabilities, the switch identifies the hand in **70.12%** of trials. A fixed-order receiver reaches **83.33%** with the same initially mixed molecule and one clean qubit. Preparing a single energy level raises its ideal success to **100%**. These are calculations for a resolved triangle of transitions. Experiments have demonstrated ordinary enantiomer-sensitive microwave emission and phase-controlled state transfer in gas-phase molecules. [Three-wave mixing](https://doi.org/10.1103/PhysRevLett.111.023008) · [Measured state transfer](https://doi.org/10.1103/PhysRevLett.128.173001) · [Matrix checks](check_chirality.py)

## Why the triangle matters

Rephasing a molecular level changes the phases assigned to its incident transition amplitudes. The product \(g_{12}g_{23}g_{31}\) around a closed triangle retains its phase. Its sign reverses between enantiomers when the applied field phases are held fixed. On any tree of isolated transitions, level rephasings can remove all edge signs. With energy-diagonal preparation, measurements, and no other transition-phase reference, switching two single-edge ports therefore gives identical statistics for the two hands. Repeating one unitary port also makes both order branches identical.

A lack of molecular alignment does allow conventional handedness signals. For a classically oriented molecule with uniform proper rotation \(R\), the orientational average of \(\prod_{i=1}^3(\boldsymbol e_i\cdot R\boldsymbol\mu_i)\) is \(\det[\boldsymbol e_1,\boldsymbol e_2,\boldsymbol e_3]\det[\boldsymbol\mu_1,\boldsymbol\mu_2,\boldsymbol\mu_3]/6\). The pseudoscalar survives with three independent laboratory polarizations. In a rotationally resolved gas, the actual line strength also depends on the populated magnetic sublevels. [Gas-phase detection](https://doi.org/10.1038/nature12150) · [Quantitative rotational-level experiment](https://doi.org/10.1103/PhysRevLett.128.173001)

## Two ports, three transition pulses

Let \(R_{ij}(a)=\exp[-ia(|i\rangle\langle j|+|j\rangle\langle i|)]\). Choose level phases so the hand \(h=\pm1\) appears on a single edge. The experiment uses each port once, with two time-resolved pulses sealed in port \(B\).

\[
A_h=R_{12}(h\,3\pi/4),\qquad B=R_{23}(\pi/2)R_{13}(\pi/4).
\]

With input \(I_3/3\), the switched visibility is \(V_h=\operatorname{tr}(A_h^\dagger B^\dagger A_h B)/3\), with \(\operatorname{Im}V_h=-h(1+\sqrt2)/6\). Reading the control's \(Y\) quadrature gives \(P_{\rm success}=1/2+(1+\sqrt2)/12\). This is also the best joint control-and-molecule readout **for this input** when molecular level phases have no independent reference. To see this, set \(G_h=A_h B A_h^\dagger B^\dagger\). The output has diagonal control blocks \(I_3/6\) and off-diagonal block \(G_h/6\). Averaging unknown level phases retains only the diagonal of \(G_+-G_-\), which is \(-i(1+\sqrt2)(1,1,0)/2\). The equal-prior optimal measurement gives the success probability above.

The ordinary receiver runs \(B\), applies a calibrated diagonal phase \(D=\operatorname{diag}(1,i,1)\), then runs \(A_h\). This phase can be applied between the intact ports. For initial level 1, the two hands end in distinct energy levels 1 and 2. For initial level 3, the assignments reverse. Initial level 2 ends in level 3 for either hand. With input \(I_3/3\), coherently mark initial level 3 in one clean qubit before the pulses and measure the final molecular energy. Two thirds of the mixture now gives a certain identification, and the remaining third gives an unbiased guess. The resulting \(5/6\) success requires only energy labels and a known inter-port phase. The pulse sequence in the box is identical for both receivers.

## Which choices erase the switch signal?

Driving the other two transitions simultaneously at fixed amplitude ratio produces a pulse \(B=\exp[-ib(|3\rangle\langle v|+|v\rangle\langle3|)]\), where \(|v\rangle\) is any normalized complex superposition of levels 1 and 2. In the eigenbasis of \(A_h\), the transition probabilities satisfy \(|B_{ij}|^2=|B_{ji}|^2\). In \(V_h=\sum_{ij}\lambda_i^*\lambda_j|B_{ji}|^2/3\), with \(\lambda_i\) the eigenvalues of \(A_h\), these terms pair into real numbers. Flipping the hand conjugates the eigenvalues and leaves the entire mixed-target control unchanged for all pulse areas and phases. The time ordering **inside** the composite port matters.

There is a related control-only limit for two independent uses of the same noisy channel. Its visibility \(\sum_{ij}\mathrm{tr}(K_iK_j\rho K_i^\dagger K_j^\dagger)\) is real by exchange of \(i,j\). If the two hands are represented by complex-conjugate Kraus families and the input is real in that basis, the visibilities coincide.

## A spin triangle gives an exact ordinary match

For three spin-\(1/2\) particles, exchanges \(A=P_{12}\) and \(B=P_{23}\) obey \([A,B]=-4i\chi\), where \(\chi=\boldsymbol S_1\cdot(\boldsymbol S_2\times\boldsymbol S_3)\) is scalar spin chirality. The switch's control \(Y\) reads \(2\langle\chi\rangle\) up to an output sign. With tunable exchange, an ordinary receiver applies \(U=e^{-i\pi A/4}\), chooses equiprobably between singlet–triplet measurements of \(B\) and \(C=P_{13}\), and reverses the second readout's sign. Since \(C=ABA\), its binary observable is \(U^\dagger(B-C)U/2=i[A,B]/2=2\chi\). The two receivers give identical binary distributions for every trimer state. Ordinary controlled-cycle chirality measurements and coherent exchange control in triangular quantum dots have independent precedents. [Chirality measurement circuits](https://doi.org/10.1103/PhysRevResearch.5.043087) · [Triangular exchange device](https://doi.org/10.1103/PhysRevApplied.22.044057)
