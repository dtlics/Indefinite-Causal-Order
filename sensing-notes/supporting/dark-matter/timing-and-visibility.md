# Two force regions with finite temporal coherence

A moving oscillator samples region A early and B late on one path, and B early and A late on the other. Changing the order can change which field realization it samples. The four-sample calculation below separates this timing effect from the geometric phase of two frozen displacements. It also gives quantitative requirements for a dark-count test. [Main force-detection model](../../03-models/axion-cavities.md) · [Optimal chronological receiver](paired-force-bound.md)

## Four samples of a Gaussian force

Let \(\alpha_1,\beta_1,\alpha_2,\beta_2\) denote displacements integrated over the early and late windows. They are jointly proper complex Gaussian with mean zero and covariance equal to \(s\) times the product of the spatial and temporal correlation matrices. Both matrices have unit diagonal. Take real off-diagonal spatial correlation \(r\) and temporal correlation \(g\), with \(0\le r,g\le1\). Both \(g\) and \(r\) describe the integrated windows, including detector response. The null has all four displacements zero. The input mode is vacuum. Only the logical oscillator on its chosen trajectory couples to the force on each arm. No other degree of freedom records which trajectory was taken.

For fixed realizations the two vacuum amplitudes are

\[
f_1=\exp[-(|\alpha_1|^2+|\beta_2|^2)/2-\beta_2^*\alpha_1],\qquad
f_2=\exp[-(|\beta_1|^2+|\alpha_2|^2)/2-\alpha_2^*\beta_1].
\]

Let \(P=\mathbb E|f_1|^2=\mathbb E|f_2|^2\) and \(C=\mathbb E[f_1 f_2^*]\). For ideal interference, the probability of missing a signal in the optimal zero-false-alarm test is \((P+C)/2\). The joint null state is \(|0,+\rangle\), so all other outcomes can count as detections. Direct Gaussian integration gives

\[
P=\frac1{1+2s(1+rg)},\quad
C=\frac1{D_+D_-},\qquad
D_\epsilon=1+s(1+\epsilon g)(1+\epsilon r)
  +\frac{s^2(1+\epsilon g)^2(1-r^2)}4 .
\]

To obtain \(C\), order the variables as \((\alpha_1,\beta_2,\alpha_2,\beta_1)\). The exponent of \(f_1 f_2^*\) is \(-z^\dagger Mz\), with two identical blocks \(M_0=\left(\begin{smallmatrix}1/2&0\\1&1/2\end{smallmatrix}\right)\). Taking sums and differences of the first and second pairs diagonalizes the covariance into two \(2\times2\) blocks, with diagonals \(s(1+\epsilon g)\) and off-diagonals \(\epsilon r s(1+\epsilon g)\). The Gaussian determinant formula \(1/\det(I+\Sigma M)\) then factors as displayed. Singular \(g=1\) follows by continuity.

Any receiver committed to A then B, or B then A, sees a proper two-window force with covariance \(c=srg\). For \(H=s^2-c^2>0\) and \(c/H\le1\), the exact ordinary minimum miss under the null-vacuum condition is \(L=1/[1+2s+H+c^2/H]\). A passive beamsplitter of amplitude \(c/H\), with both outgoing modes counted, attains it. Its input choices can include arbitrary vacuum-preserving-under-the-null memory between these two exposures. A device permitted to select a coherent superposition of spatial trajectories already implements the two paths in this model.

At \(s=0.36,\ r=0.30\), the following are signal detection probabilities at zero false alarms.

| Temporal correlation \(g\) | Switched mobile mode | Optimal fixed spatial order |
|---:|---:|---:|
| 1 | 49.8300% | 48.3694% |
| 0.9 | 49.4504% | 47.8837% |
| 0.5 | 47.6999% | 46.5155% |
| 0 | 44.8750% | 45.9343% |

The two success curves cross near \(g=0.18454\). The switch retains a finite margin at \(g=0.5\). As \(g\) falls, this experiment increasingly includes spatial interference between four spacetime samples. At \(g=0\), the two calls in each definite path sample independent forces and the two-output ordinary counter wins. Values of \(g\) for a real haloscope require a halo line shape, the spatial baseline, and the actual window functions. A separable covariance is a model choice here.

## Unflagged dephasing and false alarms

Take real positive interference visibility \(v\) independent of the force, and assume ideal counting. The null probability of target vacuum and dark control is \((1-v)/2\). Under the signal the probabilities of target vacuum with bright or dark control are \((P+vC)/2\) and \((P-vC)/2\). Circular phase symmetry and path exchange make these the eigenstates of the vacuum block. In particular, **any unflagged \(v<1\)** gives full control support under the null in the vacuum sector. With exactly zero false alarms the switch can only register nonvacuum target outputs, whose probability \(1-P\) is attainable in fixed order.

If the allowed false-alarm probability is \(\alpha\le(1-v)/2\), accept all target clicks and register a fraction \(2\alpha/(1-v)\) of vacuum dark outcomes. This gives miss

\[
M_{\rm sw}(\alpha)=P-\alpha\frac{P-vC}{1-v}.
\]

The broad fixed-order receiver, including arbitrary controls that send vacuum into the second window under the null, obeys \(\rho_1\succeq L\rho_0\) for the two output density operators. To see this, put \(q=c/H\) and define \(w^*=\exp[-(|\alpha_1|^2+|\beta_2|^2)/2-q\alpha_1^*\beta_2]\) for the path A then B. In the Gaussian density times \(w^*\), the only cross term in the exponent is \(q\alpha_1\beta_2^*\). Expand the coherent state from the first window. All nonvacuum terms and all positive powers of the cross term integrate to zero in the polar angle of \(\alpha_1\). The intermediate isometry then follows its vacuum trajectory, and the remaining angular integral over \(\beta_2\) leaves the final null state. The Gaussian normalization gives \(\mathbb E[w^*|\psi_1\rangle]=L|\psi_0\rangle\) and \(\mathbb E|w|^2=L\). Vector Cauchy–Schwarz gives the claimed operator bound, including after any known postprocessing. The optimum beamsplitter attains equality on its vacuum output. The exact ordinary miss at false-alarm allowance \(\alpha\) is therefore \(L(1-\alpha)\) for \(0\le q\le1\). [Full ordinary-receiver proof](paired-force-bound.md)

At \(s=0.36,r=0.30,g=1\), 90% switch visibility and **1% false alarms**, the switch detects **49.1306%**, against an attainable ordinary optimum of **48.8857%**. At the same visibility and **5% false alarms**, these values are **52.2644%** and **50.9510%**. The threshold for the randomized dark-outcome rule at 1% is \(v>0.4269922\) in the regime \(\alpha\le(1-v)/2\). It follows by solving \((P-L)(1-\alpha)<\alpha v(P-C)/(1-v)\). The receiver with two fixed spatial windows gets the same false-alarm allowance and ideal counting throughout.

### A flag is experimentally different

If independent heralding tells which trials retained ideal coherence, coherent trials can use the ideal test, and incoherent trials can still register target photons. At exactly zero false alarms, a surviving coherent fraction \(f\) gives miss \(f(P+C)/2+(1-f)P\). At the frozen point \(f>0.015055\) suffices to beat \(L\). This small fraction applies only when the target can still be counted on every unheralded trial. If the whole output is lost on failure, the corresponding fraction must exceed \((1-L)/(1-(P+C)/2)\), about 97.1%. Unflagged dephasing, loss of the complete trial, and flagged loss of the order measurement have different consequences.

## A spare cavity can cancel the effect exactly

Two always-driven stationary cavities and a controlled swap of their contents do not supply the single mobile force sensor just analyzed. If the forces are frozen during two equal windows, the branch with logical order A then B subjects the spare mode to B then A. The products \(D(\beta)D(\alpha)\) and \(D(\alpha)D(\beta)\) differ by a scalar phase. Their tensor product on the logical and spare modes equals the tensor product in the opposite order, including its phase. Even a spare initially in vacuum acquires displacement. With this particular implementation the full branch operations coincide for every force pair.

A mobile oscillator with trajectory-dependent coupling, or separately verified suppression of the spare's force, would avoid this cancellation. The ordinary comparator must get the same sensing time, spatial coverage, stored modes and available controls. An optical realization used static elements acting on a single photon's transverse mode to measure a displacement-area phase. That architecture supports the routing principle. Microwave cavities exposed continuously to a putative force require their own analysis. [Yin et al., optical displacement-order experiment](https://www.nature.com/articles/s41567-023-02046-y) · [Determinant, detection and loss checks](check_timing_visibility.py)
