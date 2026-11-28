# A coherent-memory bound at weak longitudinal transfer

Order the four qubit wires as input and output of each contact. Convert each input representation to a physical spin with $iY$. Set $P=P_K$ for the total-spin-one part of two local triplets, and $P_b=I-P$. At $g=0$ and fixed independent phase transmission $b_0<1$, this rank-three subspace is exactly the null space of the two-Choi process $J$. Its small eigenvalues open as $gk$ with $k=(1-b_0)/3$. The other eigenvalues stay bounded away from zero. Therefore $J^{-1}=(gk)^{-1}P+O(1)$. Along the nuisance tangent $\partial_{\log T}-\lambda\partial_{\log\kappa}$ at one specified gap, the derivative is $D=gD_1+O(g^2)$, with $PD_1P=k(h-\lambda)P$. Here $h=\partial_{\log T}\log\coth[\Delta/(2k_BT)]$. The dependence of squared polarization on temperature enters in higher order at fixed $b_0$. [Single-pair dark sector and tester coordinates](../dephased-hidden-axis-thermometry.md).

Write $T_*$ for the invariant ordinary three-spin tester, tensored with the last output identity, having spin-$3/2$ weight $3/16$, spin-$1/2$ weights $1/4,3/8$, and zero mixing between copies. Let $V=(9/32)T_*^{-1}P$. Recoupling gives $PT_*^{-1}P=(32/9)P$, since the first three spins in $K$ have spin $3/2$ with probability $1/3$ and spin $1/2$ with probability $2/3$. Thus $PV=P$. For every deterministic tester $T$, rotational invariance allows twirling in $\mathrm{Tr}(TVV^\dagger)$. Writing $x,y$ for its spin-$3/2$ weight and triplet-coupled spin-$1/2$ weight, the other multiplicity and its off-diagonal mixing drop out. Direct substitution gives
$$
\mathrm{Tr}(TVV^\dagger)
=3(9/32)^2\left[(16/3)^2 x/3+(8/3)^2(2y/3)\right]
=27/32
$$
by $2x+y=3/4$.

Use the real purification derivative $Q=D/2+gA$. Choose the real skew matrix $A$ so that $(D_1/2+A)P=k(h-\lambda)V/2$. The $P$-to-$P$ blocks already agree, so the bright-dark skew block can supply the difference. The remaining bright-bright block supplies $\mathrm{Tr}_{B_o}A=0$ without changing the dark columns. Indeed $X\mapsto\mathrm{Tr}_{B_o}(P_bXP_b)$ from real $16\times16$ skews to real $8\times8$ skews is surjective. The verifier constructs the integer matrix using the permutation projector $P$, clears its denominator, and establishes rank 28 over the prime field of order 1009. The rational matrix therefore has full row rank. [Exact rank test](check_weak_memory.py).

The physical derivative obeys the homogeneous trace-normalization relations for a two-slot process. These hold for $Q$ as well since its skew part has zero final-output partial trace. Thus every distinct-pair derivative cross term vanishes for an ordinary receiver using complete successive specimens, coherent memory and a classically fed-back setting. Its per-pair contribution is bounded by the maximum over $T$ of $4\,\mathrm{Tr}(TQJ^{-1}Q^\dagger)$. The construction gives at most
$$
gk(h-\lambda)^2\,27/32+O(g^2)=\frac9{16}\frac{g(1-b_0)}2(h-\lambda)^2+O(g^2).
$$
The remainder is uniform over $T$ by finite-dimensional norm bounds. For a finite menu of gaps it is also uniform over gaps and pair count after division by the number of pairs. The one-pair optimum attains this coefficient with the optimal dark-sector effect. Its rare-outcome score jointly estimates the coupling and temperature with leading direction $(1,h)$. Fixed allocations across the two gaps attain the corresponding optimal profiled information, so the best adaptive ordinary and simple switched designs have limiting ratio $16/9$. The limit is taken over weak-coupling experiments at fixed $b_0<1$, fixed nonzero temperature and distinct sensitivities $h$.
