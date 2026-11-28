# Fisher information at the edge of an event mixture

Let a finite-dimensional two-slot process have hypothesis matrices \(W_0,W_1\) and process \(W(q)=(1-q)W_0+qW_1\). An ordinary adaptive one-pair tester with classical outcomes \(j\) has positive effects \(E_j\) summing to an allowed deterministic normalization. Write \(a_j=\operatorname{Tr}(W_0E_j)\) and \(b_j=\operatorname{Tr}(W_1E_j)\). Let \(o_*\) be the maximum probability under hypothesis 1 of any effect having zero probability under hypothesis 0.

For \(0<q<1\), the information in the complete outcome vector is

\[
F(q)=\sum_j\frac{(b_j-a_j)^2}{(1-q)a_j+qb_j}.
\]

An optimal unambiguous flag already gives \(qF(q)\to o_*\). For the upper bound, use weighted Cauchy–Schwarz term by term:

\[
q\frac{(b-a)^2}{(1-q)a+qb}\le b+\frac{qa}{1-q}.
\]

One may take a fixed finite upper bound on the outcome count when optimizing information. Refine effects into rank-one components, which can increase information by the same weighted Cauchy–Schwarz inequality. The contribution to the objective is homogeneous in the effect and extends continuously to trace-one positive effects for fixed interior \(q\), including directions with \(a=b=0\) by the displayed bound. The deterministic normalization together with the objective is a positive combination of a rank-one projector and its scalar contribution. Fix its trace and apply Carathéodory's theorem. A tester acting on a \(D\)-dimensional process space needs at most \(D^2+2\) effects, allowing padding by zero effects. The admissible matrices form a compact set in this finite representation.

For any sequence \(q\downarrow0\) take a convergent subsequence of optimizers. Outcomes with limiting \(a_j>0\) contribute zero in the limit of \(qF\). The others contribute at most their limiting \(b_j\) by the displayed bound. Their combined limiting effect is feasible and has exactly zero null probability. Thus \(\limsup_{q\downarrow0}q\sup F(q)\le o_*\). This and the achievable lower limit prove equality. The argument includes measurements depending on the local operating point.

For a physical rate \(\lambda\), every Fisher information is multiplied by \((\partial_\lambda q)^2\). A predetermined finite list of hold times or a classical choice of the next hold based on prior results gives a sum of conditional information contributions. Pairwise experiments may retain arbitrary quantum memory between the two contacts in one specimen. The result bounds separate readouts on independent specimens. Measuring several specimens coherently is a distinct optimization problem.
