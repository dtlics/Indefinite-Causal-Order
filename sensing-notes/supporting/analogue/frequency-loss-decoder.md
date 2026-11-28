# Locating a lossy frequency band with balanced masks

A deterministic schedule locates one lossy band among 64 in **992 attempts with at least 90% success for every band**. Among 256 bands, 1,260 attempts suffice. The selected frequency mask covers exactly half the bands on every attempt. Every band appears on exactly half the schedule, and the budget includes erased measurements. The same observations also distinguish a completely healthy source. For 64 bands, 1,000 fixed attempts give at least 90% success for each of the 65 possible diagnoses. [Broadband source, phase contact and ordinary receiving model](../../03-models/locating-partner-loss.md)

## Physical data and fixed-length guarantees

There is one stable lossy band \(J\) over the experiment. In the specified switched thermal-pair model, the numerical setting uses thermal occupation \(n=1\), \(\cosh(2r)=2\), mean radiance \(2.5\), loss \(\ell=0.04\), visibility \(v=0.9\), and independent flagged survival \(\eta=0.8\). What the decoder requires is the following calibrated response on fresh independent specimens.

| Attempted mask | Dark | Bright | Flagged erasure |
|---|---:|---:|---:|
| Includes \(J\) | 0.10 | 0.70 | 0.20 |
| Excludes \(J\) | 0.04 | 0.76 | 0.20 |

| Number of bands | Attempts | Certified success for each band |
|---:|---:|---:|
| 64 | 768 | \(\ge 80.0888\%\) |
| 64 | 992 | \(\ge 90.0272\%\) |
| 64 | 1,202 | \(\ge 95.0088\%\) |
| 256 | 1,008 | \(\ge 80.0878\%\) |
| 256 | 1,260 | \(\ge 90.0474\%\) |
| 256 | 1,490 | \(\ge 95.0221\%\) |

At 64 bands the previously obtained sufficient switched count was 1,713 for 90% success. The 992-attempt schedule cuts this by 42.1%. Compared with the ordinary lower bound of 2,330 attempts in the same one-contact comparison, the certified attempt ratio is at least \(2330/992>2.34\). Each attempt uses a fresh preparation of the bands in the physical model. All \(K\) bands enter every source interval, and \(K/2\) are addressed by its parity mask. At 64 bands and 992 attempts with mean occupation \(m=2.5\), the complete pairs contain \(2mKN=317{,}440\) photons on average. The 64 outgoing signal arms carry \(mKN=158{,}720\) photons in total, including \(mN=2{,}480\) through the anomalous arm before attenuation. Any charge for mask synthesis, the number and energy of prepared modes, the available bandwidth, or mask switching time should be recorded separately from the number of attempted interrogations.

## A fixed mask sequence and a small integer decoder

For \(K=2^k\), label the bands by binary \(k\)-vectors \(j\). For each selected nonzero \(g\), use **two** fresh specimens. Query \(g\cdot j=1\) on the first and \(g\cdot j=0\) on the second, with the dot product evaluated modulo two. Reuse complete sweeps of all \(K-1\) nonzero vectors, then the explicitly generated prefix in the verifier. For that prefix, start with zero counts \(c_d\) on all nonzero differences \(d\). Choose the unused \(g\) maximizing
\(\sum_{d:g\cdot d=1}2^{4(\max_{d'}c_{d'}-c_d)}\), breaking ties by the smallest binary integer. Increment the counts it covers. This is a prescribed sequence with no training run or mask-selection randomness.

For each candidate \(j\), add 11 for a dark result in a mask that includes it, subtract 1 for a bright one, and add zero for an erasure. Select the largest score. Break ties by a uniform random permutation of the labels drawn independently of the observations. The integer scores approximate the dark and bright log-likelihood weights \(\log(0.125/0.05)\) and \(\log(0.875/0.95)\); the certificate analyzes the actual integer rule.

For one complementary pair let \(X\) be the score on the mask containing the true band minus the score on its complement. Its values \((-12,-11,-1,0,1,11,12)\) have masses \((7,2,35,144,38,5,19)/250\). For \(m\) mask pairs write \(P_m\) for the distribution of a sum of \(m\) independent copies of \(X\), and \(S\) for that sum over the whole schedule. A competitor at difference \(d\) disagrees with the true band on precisely \(h_d=\#\{g:g\cdot d=1\}\) pairs, counting repetitions. On those pairs the score margin of the truth over that competitor is \(U\sim P_{h_d}\). On the remaining pairs the independent sum \(V\sim P_{m-h_d}\) gives \(S=U+V\). Every true band has exactly the same multiset of distances.

For any competitor a strict win against the truth has \(U<0\), and the tie-breaking permutation favors it with probability \(1/2\) at \(U=0\). For each \(S=s\), bound the union of all such events by the sum of their individual probabilities and by the probability of the entire slice. This gives the unconditional bound
\[
 P_{\rm error}\ \le\ \sum_s\min\left\{P_m(s),
     \sum_{d\ne0}\sum_{u\le0} b(u)P_{h_d}(u)P_{m-h_d}(s-u)\right\},
 \qquad b(0)=\tfrac12,\quad b(u<0)=1 .
\]
No independence between competitors is needed. The standard-library calculation uses exact packed-integer polynomial products, rounds retained probabilities down on a \(2^{-72}\) grid, and adds an upper bound on the full omitted mass. The design, distance counts and probability tables are regenerated from their definitions. Conditioning and clipping the union probability is related to the finite-blocklength random-coding union method. [Polyanskiy, Poor and Verdú, *Channel Coding Rate in the Finite Blocklength Regime*](https://www.mit.edu/~medard/Itpaperaward/Channel%20Coding%20Rate.pdf)

[Generate the masks and run the decoder](frequency_loss_masks.py) · [Verify the deterministic and healthy-source guarantees](check_frequency_loss_code.py)

## Diagnosing a healthy source on the same acquisitions

One fixed schedule suffices when the source can also have no anomalous band. Count the total number \(C\) of registered dark events on that schedule. Return “healthy” if \(C<\tau\). Otherwise decode the location from the original records. For a healthy source \(C\sim{\rm Bin}(N,.04)\). For any anomalous band \(C\) is the sum of independent \({\rm Bin}(N/2,.10)\) and \({\rm Bin}(N/2,.04)\), since every band has exactly \(N/2\) selected exposures. Under a specific anomaly, the probability of an incorrect diagnosis is at most its missed-screen probability plus the unconditional localization error on the same schedule. This union bound allows arbitrary dependence of the two decisions.

| Bands plus healthy | Attempts | Report healthy below | False alarm | Maximum error if anomalous |
|---|---:|---:|---:|---:|
| 64 plus healthy | 1,000 | 49 dark events | \(\le0.088062119\) | \(\le0.099661561\) |
| 256 plus healthy | 1,260 | 60 dark events | \(\le0.097738214\) | \(\le0.099916766\) |

The missed-screen bounds are \(0.002478789\) and \(0.000391106\), respectively, by exact binomial convolution. The ordinary location lower bound still applies when “healthy” is a possible report.

## A receiver using dark events alone

There is also a protocol requiring only a record of which masks were used when a dark event occurred. Draw an independent uniform \(K/2\)-band mask on each of \(N\) attempts. Select the band appearing most often among those dark masks, with the same fair tie-breaking rule. This protocol guarantees at least 90% success for every true band using **1,089 attempts at 64 bands** and **1,378 attempts at 256 bands**. These probabilities include the random mask draws. Only the deterministic paired schedule above fixes exposures per band exactly in each run.

Here \(D\sim{\rm Bin}(N,0.07)\) is the number of dark events, and the number of dark masks containing the true band has \(U\mid D\sim{\rm Bin}(D,5/7)\). Given a particular competitor and the truth membership, the probability their membership bits differ is \(q=K/[2(K-1)]\) for either value of the truth bit. This remains true on a dark observation because the dark probability depends only on membership of the true band. Hence \(A\sim{\rm Bin}(U,q)\) and \(B\sim{\rm Bin}(D-U,q)\), independently, count differing masks on which the true band scores or the competitor scores, respectively. The maximum error is bounded by
\[
 {\mathbb E}_{D,U}\min\{1,(K-1)[\Pr(B>A\mid D,U)+\tfrac12\Pr(B=A\mid D,U)]\}.
\]
Exact integer arithmetic with upward rounding after the conditional sum yields error bounds \(0.099847902\) and \(0.099902695\). Every sample with more than 190 dark results was conservatively charged unit error. [Dark-event certificate](check_frequency_loss_dark.py)

