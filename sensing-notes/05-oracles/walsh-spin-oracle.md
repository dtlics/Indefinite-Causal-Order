# Reading a spatial spin-angle pattern with a Walsh query

Suppose a spatial spin signal encodes a six-bit word in its **parity pattern** across 64 locations. One noisy phase query can then extract the whole candidate word. For the angular-jitter example below, five coherent-address queries identify the word with **95.92% success**. A device that selects one location classically per query needs **at least ten** for that success probability. A fixed-order two-spin receiver can perform the coherent measurement when both spins see the same pair of sampled directors. The advantage here comes from interrogating locations in superposition and using the promised spatial pattern. An arbitrary 64-pixel image has a different learning cost.

## Which phases survive across locations?

Write \(x\in\{0,1\}^m\) for a public address, \(M=2^m\), and \(b\) for the route or response bit. A spin initially in \(+j\) returns to that level after two equatorial \(\pi\) rotations. With a calibrated order convention its two path amplitudes are \(e^{\pm i\alpha_x/2}\), where \(\alpha_x=4j(\phi_{A,x}-\phi_{B,x})\). Although adding \(2\pi\) to \(\alpha_x\) leaves the local order fringe unchanged, it changes the sign of *both* amplitudes. Independent fair choices of this sign erase the coherence between different locations of a single-spin query. This example uses integer \(j\). A half-integer spin with an unoriented director also needs a physical convention for the spinor phase. [Single-location angle model](../supporting/response/coherent-angle-decision.md)

A second spin through a fixed order on the **same captured directors** supplies the opposite baseline phase. Its spin level and order can be chosen so that the joint relative action is \(|x,b\rangle\mapsto e^{ib\alpha_x}|x,b\rangle\). Equivalently, two \(+j\) spins traveling in the appropriate ordinary forward order supply \(e^{i\alpha_x}\) together. A common, phase-calibrated bypass for the two carriers implements the inactive branch. The always-active experiment needs no controlled bypass. Each active capture then costs two spin passages through each director. A scalar path phase on the active arm must be calibrated relative to idle, and discarded records must match across addresses. A switch with two compulsory carriers may acquire a common two-carrier phase on both control branches, but that phase must still be uniform across addresses or corrected. Two independently refreshed settings for the two carriers do not implement this cancellation.

At each location let the persistent offset be \((2\pi l_x+\pi h(x))/n\) with unknown integer \(l_x\), Boolean response \(h(x)\), and \(n\) captures per block. The independent jitter on each of the two local angles has variance \(\sigma^2\). Define \(r=e^{-(4j)^2\sigma^2}\) and \(c=r^n\). Accumulating \(n\) relative phases gives the desired \((-1)^{b h(x)}\), with visibility \(c\) against an inactive path. If jitter is **independent across locations**, two distinct active addresses have coherence \(c^2\). Writing \(P_0\) and \(P_1\) for the inactive and active subspaces, the full block noise after the ideal controlled oracle has Kraus operators

\[
 P_0+cP_1,\qquad \sqrt{1-c^2}\,|x,1\rangle\langle x,1|\quad(x=0,\ldots,M-1).
\]

This equals independently flipping each physical truth-table sign with probability \((1-c)/2\) on every fresh block. The statement is about this **compiled block channel**. Two probes given finer intermediate controls can access additional angular harmonics. For accumulated Gaussian phase errors with covariance matrix \(V\), the factor on entry \((x,b;y,d)\) is \(\exp[-(bV_{xx}+dV_{yy}-2bdV_{xy})/2]\). Completely common jitter leaves the always-active Walsh readout perfect, even if the one-location visibility is exactly the same. Independent pixel flips differ from independent noise on the bits of the address register. [Shen and Choi's oracle noise assumptions](https://arxiv.org/html/2609.31596)

## A complete noisy word from one block

Let \(h_s(x)=s\cdot x\pmod2\) for an unknown word \(s\). Prepare a uniform active address, query, apply a Walsh transform, and measure. The probability of outcome \(v\) is

\[
                p_s(v)=c^2\,\mathbf1_{v=s}+(1-c^2)/M.
\]

In fact this classical word simulates **every always-active query**, even one acting on an unknown input entangled with memory. The active channel is \(c^2\operatorname{Ad}_{Z^s}+(1-c^2)\Delta\), where \(\Delta\) dephases the computational basis. Since \(\Delta=M^{-1}\sum_v\operatorname{Ad}_{Z^v}\), sampling \(v\) from the displayed law and applying the known gate \(Z^v\) reproduces the channel exactly. Conversely the Fourier measurement reads one such sample. For any number of fresh always-active queries, plurality with fair tie-breaking is therefore exactly minimax for word identification, including adaptive strategies and collective outputs. Translation symmetry makes its uniform-prior and worst-word success equal. At unit visibility this is the original hidden-word query. [Bernstein and Vazirani](https://doi.org/10.1137/S0097539796300921)

**What a calibrated inactive branch adds.** For a single block, the optimal worst-word success with unrestricted response control and external memory is

\[
 p_1^*=\frac{1+\lambda}{M},\qquad
 \lambda=\frac{c^2(M-2)+\sqrt{c^4(M-2)^2+4c^2(M-1)}}2.
\]

For a proof, purify any input. The output is a subnormalized pure vector \(\psi_s=\sum_x(-1)^{s\cdot x}v_x\) plus a positive operator independent of \(s\). The vectors \(v_x\) are orthogonal. All idle components belong to \(v_0\). For a measurement \(E_s\), the mean contribution of \(\psi_s\) is at most \((\sum_x\|v_x\|)^2/M\), by the triangle inequality on the direct sum of \(E_s^{1/2}v_x\) over \(s\). A Fourier measurement on the normalized \(v_x\) attains this bound. The common operator contributes its trace divided by \(M\) for every measurement. Moving active input at address zero into the idle sector transfers weight from the common operator to the pure trivial character and can only increase the cross terms in this bound. For total active weight \(q\) on the remaining addresses, equal weights maximize the sum of their norms. The numerator of the success probability becomes

\[
 1+c^2(M-2)q+2c\sqrt{(M-1)q(1-q)}.
\]

Its maximum is \(1+\lambda\) by the larger eigenvalue of a two-by-two real symmetric matrix. For \(c>0\) the maximizing input puts weight \(q=\lambda^2/[\lambda^2+c^2(M-1)]\) uniformly on the nonzero active addresses and the remainder at address zero with its response inactive. Fourier readout again gives a symmetric classical word: all incorrect labels have equal probability. At \(c=0\) every label gives the same channel.

For spin one, four captures per block and single-capture visibility 0.95, one block has \(c=0.95^4=0.81450625\). The finite voting probabilities below include all outcomes and random ties. The last column is attainable by repeating the optimal one-block input; multi-block optimality with response control remains open here.

| Fresh blocks | Optimal always-active success | With calibrated inactive branch |
|---:|---:|---:|
| 1 | 0.668679 | 0.673817 |
| 3 | 0.815658 | 0.820775 |
| 5 | 0.959180 | 0.961360 |
| 7 | 0.991117 | 0.991794 |

Five always-active blocks consume 20 director pairs and 80 single-spin contacts. They can be collected before any computational input is supplied. Once the word is recovered, known reversible parity gates implement its controlled oracle for all future inputs. An erroneous word is a compilation failure for the whole run. For a receiver constrained to a classical address per block, the remaining qubit channel is exactly one binary symmetric answer with crossover \((1-c)/2\). Each adaptive answer therefore carries at most \(1-H_2((1-c)/2)\) bits of mutual information. Fano's inequality at error \(d=1-0.9591799723\) gives a minimum of \([\log_2 M-H_2(d)-d\log_2(M-1)]/[1-H_2((1-c)/2)]=9.938\) blocks, rounded up to ten. A spatial array that reads many individual pixels during one block has a different access cost.

## More than one Fourier component

Let \(g(x)=(-1)^{h(x)}\) have at most \(S\) nonzero real Walsh coefficients \(\widehat g(y)=M^{-1}\sum_x g(x)(-1)^{x\cdot y}\). An always-active query gives \(y\) with probability \(c^2|\widehat g(y)|^2+(1-c^2)/M\). The uniform background adds spurious candidates. A second data set estimates all their signed coefficients together. The following sufficient budget is independent of \(M\), assuming a known sparsity bound and calibrated \(c>0\). Ideal quantum Fourier-sparse learning has substantially sharper bounds in sparsity. [Arunachalam et al.](https://doi.org/10.4230/LIPIcs.ICALP.2019.16)

1. Collect \(L=\lceil4S^2 c^{-2}\log(2S/\delta)\rceil\) independent Fourier observations and keep all distinct labels. Every coefficient with magnitude at least \(1/(2S)\) occurs with probability at least \(c^2/(4S^2)\) per observation. With probability at least \(1-\delta/2\), all such labels are present.
2. Query \(R=\lceil32S^2c^{-2}\log(4L/\delta)\rceil\) independent uniform *classical* addresses. Their binary signed responses \(Y\) have conditional mean \(c g(x)\). For every candidate \(y\), average \(Y(-1)^{x\cdot y}/c\) using this same data. Hoeffding's inequality and a union bound give error at most \(1/(4S)\) for all candidates with probability at least \(1-\delta/2\).
3. Keep estimates of magnitude at least \(1/(2S)\) and evaluate the sign of their weighted Walsh sum. On the two good events, all retained candidates belong to the true support. Each missing true coefficient has magnitude at most \(3/(4S)\). Each retained coefficient has error at most \(1/(4S)\). The total absolute error is at most \(3/4\) uniformly over the entire input domain, so rounding recovers the exact Boolean function at every address.

The compiled circuit evaluates at most \(S\) parities of \(m\) bits and a signed sum of empirical weights. A common positive normalization can be dropped when evaluating its sign. The success probability \(1-\delta\) applies to the entire reconstructed function, with no union bound over \(2^m\) inputs. The physical array still needs \(M\) addressable locations. For a single unknown defect in an otherwise uniform image, the same physical query can require many more calls. [Arbitrary-address defect search bound](defect-search-bound.md) · [Reproduce the optimum and finite voting probabilities](check_walsh_spin_oracle.py)
