# Distinguishing two finite linewidths with adjustable pulse strength

The [single-pair linewidth decision](../../02-open-systems/correlated-pulse-areas.md) still favors a switch when an ordinary receiver independently chooses either pulse amplitude anywhere from half to full strength. For equal priors on \(\Gamma\tau=\ln(4/3)\) and \(\ln4\), the full-strength switched readout succeeds **56.0767%** of the time. Every ordinary one-pair experiment in this enlarged class achieves **at most 56.0334%**. For independent pulse areas versus perfect anticorrelation, the corresponding successes are **62.890625%** and **at most 62.7987%**. These are small certified gaps at single-pair sample size.

The two hypotheses are \(c_0-u,c_0+u\), with \(c_0=-\ln2\), and the capture delay and unattenuated variance \(v=\ln4\) are fixed. The ordinary receiver may choose either contact order, arbitrary spin inputs, intermediate quantum memory, a joint final measurement and a preselected polarity. For amplitudes \(f,h\), put \(k=|fh|\le1\). Its entire output probability vector is affine in \(\cosh(kc)\) and \(\sinh(kc)\). Thus

\[
 p(c_0+u)-p(c_0-u)
      =\frac{2\sinh(ku)}{k}\,p'(c_0).
\]

Cauchy–Schwarz with \(p(c_0)\) bounds total variation by \(\sinh(ku)\sqrt{F_c(c_0)}/k\). The function \(\sinh(ku)/k\) is increasing in \(k>0\) for \(u>0\). A single-pair version of the [independent strength certificate](gain-control.md) verifies \(F_c\le0.116484\) on all 1,176 rational amplitude rectangles for each sign. Its purification gauge need only reproduce the derivative, so it can give a sharper one-pair bound than the gauge used for coherent memory across many pairs. The resulting ordinary distance is at most \(\sqrt{0.116484}\sinh u\). The three full-strength switch flags attain \((88/256)\sinh u\), a larger value. The two numerical examples take \(u=(\ln2)/2\) and \(u=\ln2\) respectively. The proof applies to all \(0<u\le\ln2\) with the same capture and gain constraints. [Exact verifier](check_finite_gain.py) · [Single-pair witnesses](single-cover.json)
