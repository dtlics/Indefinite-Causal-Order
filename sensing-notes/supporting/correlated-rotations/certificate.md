# Certifying the ordinary limit for correlated magnetic pulses

This is the calculation behind the [fixed-lag linewidth comparison](../../02-open-systems/correlated-pulse-areas.md). The matrices have dimension 16. All entries of the process, its covariance derivative, and both upper-bound witnesses are rational at the selected point. Run the [standard-library checker](check_covariance.py) alongside [the rational witnesses](bounds.json). The reported inequalities use exact Schur complements with strictly positive rational pivots.

## The physical process

Use the unnormalized vectorization \(|H\rangle=\sum_i|i\rangle H|i\rangle\). Put \(P=|I\rangle\langle I|\), \(Q=\sum_{i=1}^3|\sigma_i\rangle\langle\sigma_i|/3\), \(O_i=i(|I\rangle\langle\sigma_i|-|\sigma_i\rangle\langle I|)\), and \(L=\sum_i O_i\otimes O_i/3\). For an isotropic pair with oriented dot product \(x\), \(\mathbb E[n_i m_j]=x\delta_{ij}/3\). Its fourth moment \(D_{ijkl}=\mathbb E[n_i n_j m_k m_l]\) is

\[
 D_{ijkl}=\frac{2-x^2}{15}\delta_{ij}\delta_{kl}
 +\frac{3x^2-1}{30}(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}).
\]

Rotational covariance gives these two tensor structures. Contraction of the first and second pair of indices gives \(1\), and the crossed contraction gives \(x^2\). Define \(Z=\sum D_{ijkl}|\sigma_i\rangle\langle\sigma_j|\otimes|\sigma_k\rangle\langle\sigma_l|\). With \(a,s,t\) from the main note and slot order \(A_i,A_o,B_i,B_o\), the average tensor-product Choi matrix is

\[
 J=(1-2a+t)P\otimes P+(a-t)(Q\otimes P+P\otimes Q)+tZ+xsL .
\]

This follows by expanding the projector onto \(|U_A\rangle\otimes|U_B\rangle\) for each draw of the axes and Gaussian areas. Odd total powers of the areas vanish. At \(v=2\ln2\), \(c=\pm\ln2\), the parameters are \(a=1/4,\ t=5/64,\ s=\pm3/64,\ \partial_ct=s,\ \partial_cs=5/64\). Both orders have the same \(J\) after relabeling, since the two contacts have equal marginals and exchange-symmetric axes. \(J\) has full rank. Both individual rotation channels are independent of \(c\).

## Why the two matrix inequalities suffice

A deterministic fixed-order strategy has a normalization operator \(T=S\otimes I_{B_o}\) with \(S\succeq0,\ \operatorname{Tr}_{B_i} S=\rho_{A_i}\otimes I_{A_o}\), and \(\operatorname{Tr}\rho=1\), in a consistent Choi transpose convention. Purifying the strategy allows arbitrary input ancillas, intermediate channels, routing to stored entangled probes and final collective measurements. Let \(C\) be an invertible Choi factor with \(J=CC^\dagger\). Choose a derivative \(\dot C=M(C^\dagger)^{-1}\) with \(M+M^\dagger=\dot J\). Such a derivative is a purification gauge because it has the required derivative of \(CC^\dagger\). Its fourfold squared norm after linking any strategy upper-bounds the Fisher information. It suffices to verify

\[
 \operatorname{Tr}_{B_o}(4 M J^{-1}M^\dagger)\preceq Y\otimes I_{B_i},
 \qquad \operatorname{Tr}_{A_o}Y\preceq b I_{A_i}.
\]

Indeed, contraction with \(T\) and the two trace equations above bounds that squared norm by \(b\). This is the purification upper bound for a two-slot quantum comb. [Altherr and Yang, *Quantum Metrology for Non-Markovian Processes*](https://doi.org/10.1103/PhysRevLett.127.060501)

For the single-pair result the checker finds feasible rational \(M,Y\) at \(b=0.10501\). A second witness with \(b=0.13833\) obeys the additional identity \(\operatorname{Tr}_{B_o}M=0\). In a product purification for \(N\) independent pairs, differentiate by summing the \(N\) possible differentiated factors. Each diagonal squared norm is bounded by the one-pair inequality, since every undifferentiated packet is an ordinary parameter-frozen resource in that term. Cross terms link a factor \(M\) on one packet and \(M^\dagger\) on another. In a fixed chronology, trace the circuit backwards from its final output. Complete undifferentiated later calls reduce by trace preservation. At the later final contact of the two marked packets, the trace produces \(\operatorname{Tr}_{B_o}M\) or its adjoint and the cross term vanishes. This argument also applies to interleaved independent pairs with fixed call chronology, and to processing successive complete pairs with adaptive controls or classically chosen order. It gives \(F_c\le0.13833N\). Every ingredient of the zero-overlap claim is checked on the full slot matrix. A choice to reverse a contact's polarity made before using the pair is covered by the separate witnesses at the opposite sign of \(c\).

## A sign-only discrimination test has an exact ordinary solution

For equal priors on \(+|c|\) and \(-|c|\), write \(z=e^{-v}\sinh|c|\) and define the signed map \(D_i(\rho)=-i[\sigma_i,\rho]\). Only \(s\) changes sign. Thus the signed two-port map is \((zx/6)\sum_i D_i\otimes D_i\). Each \(D_i\) is the difference between the channels for angles \(+\pi/2\) and \(-\pi/2\) about the \(i\)-axis. Expanding this sum gives twelve ordinary pairs of channels, each with coefficient of magnitude \(|zx|/6\). Every deterministic physical two-port tester, including a switch, outputs a unit-trace state for each pair. The triangle inequality bounds the trace distance between the two averaged outputs by \(|zx|\). An ordinary receiver sends one half of a Bell state through both original rotations and tests for its return. Its return probability changes by exactly \(|zx|\). This proves the one-pair optimum in the given contact model.
