# A thermometry advantage over all integer-dwell chronological schedules

At the two operating gaps below, a chronological quantum thermometer with a total contact-time budget of \(2tC\) has at most \(0.00975C\) local Fisher information about \(\log T\) after fitting the bath coupling and dephasing. A schedule combining ten 95%-visibility switched pairs, three ordinary reference-pair measurements and two long ordinary equilibration measurements attains **at least \(0.01023783\) per \(2t\)**. This is a **5.00% certified information gain** against arbitrary chronological receivers choosing from every positive integer dwell, including receivers with coherent memory.

## Access, time and calibration

Each fresh specimen supplies two conditionally independent qubit channels about one hidden, uniformly random unit vector \(n\). The receiver chooses one of two known gaps and an integer \(y\ge1\) before its first visit to that specimen. Both contacts have that gap and last \(yt\) each. Either chronological role may be visited first since the two contacts are exchangeable. Independent specimens can be interleaved. A fixed budget counts the total interaction time of all contacts, including contacts on different probes. Wall-clock concurrency, independently selectable durations within one pair, extra gaps, fractional dwell times and access to the bath require separate comparisons.

Write \(u=\tanh[\Delta/(2k_BT)]\), \(L=\kappa yt/u\), \(E=e^{-L}\) and \(B=b_1^ye^{-L/2}\). Each channel has longitudinal contraction \(E\), transverse contraction \(B\) and Bloch displacement \(s n\), \(s=u(1-E)\). At the nominal operating point the two values of \(u\) are \(1/3,31/33\), \(\kappa t=-62\log(0.994)/3\), and \(b_1=0.15\). The gap ratio is five. The base time can be an integer number of precession cycles at both gaps, so every allowed dwell retains a real transverse contraction. The gap, base time and coupling model are held fixed when varying temperature. [Channel and temperature model](../../02-open-systems/davies-thermometry.md)

The unknown local coordinates are \((\log T,\log\kappa,\log b_1)\). The same comparison holds if the dephasing survival at each dwell is fitted independently across dwells, at the nominal values \(b_y=0.15^y\) and with a common \(b_y\) for both gaps. The chronological upper uses a smooth common-rate path contained in this larger model. The hybrid depends only on \(b_1\). Its long ordinary measurement has zero sensitivity to the dephasing survival at that dwell.

## A chronological bound valid with quantum memory

The efficient Fisher information after fitting nuisance parameters is bounded above by the information on any one tangent with unit \(\log T\) component. Use the same tangent \(z=(1,-0.46814,0.35761)\) at all gaps and dwell times. For one setting let \(J>0\) be its unnormalized, hidden-axis-averaged two-contact Choi matrix and \(D=\partial_z J\). Its four legs are \(A_i,A_o,B_i,B_o\) in chronological order. The certificate supplies a real skew matrix \(A\) with \(\operatorname{Tr}_{B_o}A=0\), and a real symmetric \(Y\), such that \(Q=D/2+A\) satisfies

\[
4\operatorname{Tr}_{B_o}(QJ^{-1}Q^\top)\preceq Y\otimes I_{B_i},
\qquad
\operatorname{Tr}_{A_o}Y\preceq 0.00975\,y\, I_{A_i}.
\]

These inequalities bound the single derivative insertion even with arbitrary coherent ancillary data. A deterministic two-slot tester has the form \(\Xi\otimes I_{B_o}\) with \(\operatorname{Tr}_{B_i}\Xi=\rho_{A_i}\otimes I_{A_o}\). Contracting the two inequalities in turn bounds \(4\operatorname{Tr}[(\Xi\otimes I)QJ^{-1}Q^\top]\) by \(0.00975y\).

To see why these bounds add, purify \(J=XX^\dagger\) and choose \(\dot X=QJ^{-1/2}\) at \(X=\sqrt J\). The identity \(Q+Q^\dagger=D\) makes this a valid purification derivative up to an environment unitary. In the squared derivative of the full pure output the diagonal terms insert \(QJ^{-1}Q^\dagger\). A distinct-specimen cross term inserts \(Q\) on one specimen and \(Q^\dagger\) on another. Their Hermitian and anti-Hermitian parts obey the homogeneous causal trace constraints. In particular \(\operatorname{Tr}_{B_o}D=D_A\otimes I_{B_i}\), \(\operatorname{Tr}_{A_o}D_A=0\), because \(D\) is a normalized process derivative. The skew part has zero \(B_o\) marginal. Every resulting Hermitian tangent is proportional to a difference of two normalized causal processes, by adding sufficiently small signed perturbations to a full-rank one. A deterministic chronological network has trace one for every independent substitution of these processes, including interleaving. Multilinearity makes every cross term vanish. This argument applies to the instrument with a classical setting input by using each setting's tangent on its diagonal block.

For a diagonal term, the selected setting was fixed before that specimen's first contact. Conditioning on it gives a tester whose total mass is the probability of selecting that setting, independent of the current specimen's process. The pure-state information bound \(4\|\dot\psi\|^2\) therefore gives at most \(0.00975\,\mathbb E[\sum y]\), and hence \(0.00975C\) for a fixed budget \(C\). This permits classical adaptive gap and duration choices, quantum inputs, coherent feedback between the two contacts, and collective output measurements. [General quantum-comb metrology](https://doi.org/10.1103/PhysRevLett.127.060501)

## Certifying all durations

For \(y=1,\ldots,159\) at each gap, the verifier reconstructs \(J\) exactly as a polynomial in \(1,E,B,E^2,B^2,EB,H\) with \(H=s^2\). Its seven rational matrix coefficients follow from the second and fourth moments of uniform \(n\). Differentiating this polynomial gives \(D\). The nominal \(\sqrt E\) is exactly \(0.994^{31y}\) or \(0.994^{11y}\). The remaining logarithms are enclosed by a rational inverse-hyperbolic-tangent series with a bounded remainder.

For rational centers \(J_0,D_0\), the checker bounds \(\|J-J_0\|+2\|D-D_0\|<10^{-7}\) at each setting by coefficient radii times matrix row-sum norms. The Schur block for the first gauge inequality contains two diagonal copies of \(J\) and the two output-parity row selections of \(D+2A\) horizontally. Its perturbation norm is at most this same bound. The verifier subtracts \(10^{-7}I\) from the entire central block and proves positive definiteness by exact rational Schur elimination. It reconstructs the skew marginal exactly by a linear projection, and checks the second gauge inequality separately. Settings without stored matrices use \(A=0\) and a scalar \(Y\).

For \(y\ge160\), the single-contact limit is the channel replacing the input by \((I+u\sigma_n)/2\). Its hidden-axis-averaged double Choi matrix \(J_\infty\) is identity on the inputs times a rotation-invariant two-qubit output state. The singlet eigenvalue is \((1-u^2)/4\) and each triplet eigenvalue is \((1+u^2/3)/4\). Thus \(\lambda_{\min}(J_\infty)=(1-u^2)/4\), and \(\|\partial_zJ_\infty\|=u|\dot u|/2\).

Uniformly in \(n\), the finite single-contact Choi matrix differs from its limit in operator norm by at most \(e=E+2B\). Its derivative differs by at most \(d=|\dot u|E/2+|\dot E|+2|\dot B|\), by the Pauli expansion of the map. Passing to the two-contact product gives errors at most \((2+e)e\) and \(2(1+e)d+|\dot u|e\). The expressions \(E,B,yE,yB\) decrease beyond \(y=160\). Bounding \(|\dot E|\) by \(LE\) and \(|\dot B|\) by \((0.35761y+L/2)B\) at this endpoint gives \(\lambda_{\min}(J)>0.028\) and \(\|D\|<0.10\) at both gaps. The zero-skew gauge has cost at most \(4\|D\|^2/\lambda_{\min}(J)\), below \(0.00975y\) throughout this tail.

## The schedule that clears the ceiling

Use ten low-gap switched pairs at \(y=1\), three high-gap ordinary pairs at \(y=1\), and two high-gap ordinary pairs at \(y=23\). The total is \(59\) units of \(2t\). The switched readout has probabilities \((1-S,P_V,S-P_V)\), where \(g=1-E\),

\[
S=(3-2B^2-E^2)/4,\qquad P=g(1-B)/2-(g^2+H)/8,\qquad
P_V=VP+(1-V)S/2.
\]

Each short ordinary pair sends two independent target-reference Bell states, one through each contact. Either Bell return probability is \((1+2B+E)/4\), independent of the hidden axis, so there are two conditionally and unconditionally independent observations. Each long pair sends two maximally mixed inputs and measures their singlet outcome, with probability \((1-H)/4\). The verifier sums the multinomial Fisher matrices and takes the Schur complement for \(\log T\). At \(V=0.95\) the rate lies in \([0.01023783307,0.01023783381]\). With ideal control, replacing \(y=23\) by \(y=22\) gives \([0.01041494925,0.01041495015]\) in 57 exposure units. These lower bounds refer to a specified local readout and estimator model.

Run the standard-library [verifier](check_all_integer.py) with its [rational witnesses](dwell-witnesses.json) in place. It imports the [rational Choi and matrix helpers](../../02-open-systems/hidden-thermal-certificate/verify_dephased.py) and [logarithm enclosures](../../02-open-systems/hidden-thermal-certificate/check_two_gap.py) by paths relative to this note, so it can run from any working directory in the downloaded collection.
