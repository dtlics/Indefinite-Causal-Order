# Two thermal contacts with an unknown energy axis

Two spins can reveal the polarization magnitude of a hidden bath even when one spin yields no information. Suppose two independent finite contacts share an energy axis drawn uniformly for each specimen. For exchange-induced generalized amplitude damping alone, a definite-order circuit exactly reproduces the entire averaged two-contact switch. An ordinary measurement yields at least $7/6$ of the optimal bare switch's local Fisher information throughout the interior. At transfer probability $g=3/4$ and squared polarization $r=1/4$, the optimal ordered circuit yields **3.247 times** as much information.

## What is observed

Write $p$ for the thermal excited-state population, $r=(1-2p)^2$, $s=\sqrt{1-g}$ and $h=(1-s)^2/4$. The conditional map multiplies transverse Bloch components by $s$, multiplies the longitudinal component by $1-g$, and adds $g(1-2p)n$. The axis $n$ is common to both contacts and hidden from every receiver. The two reservoir inputs are independent conditional on $n$. Averaging over $n$ erases the polarization sign. For input-output Choi matrices the two-contact derivative is

$$
J'=\frac{g^2}{12}\sum_{i=x,y,z}(I\otimes\sigma_i)\otimes(I\otimes\sigma_i).
$$

If a fresh direction is drawn *at each contact*, this derivative vanishes. If the direction persists across specimens, learning it is a different experiment. Conversion to temperature uses the factor $(dr/dT)^2$ at fixed $g$ and requires the energy gap. [Fujiwara's generalized amplitude-damping model](https://doi.org/10.1103/PhysRevA.70.012317) and [known-axis benchmark](thermal-contacts.md).

## Exact simulation of the switch

Let $P=gh+g^2(1-r)/8$ and $S=g-g^2/4$. The averaged switch acts as a random unitary on the supplied control and target. It applies identity with probability $1-S$, $I_C\otimes\sigma_i$ with total probability $S-P$, and $Z_C\otimes\sigma_i$ with total probability $P$, choosing $i$ uniformly within each class. Interchanging the two Kraus labels removes cross terms between commutators and anticommutators. A commutator has zero trace, and rotational invariance makes each Pauli-vector sector isotropic. A balanced control and a target entangled with a reference distinguish the three classes, so the optimal switch information is $F_{\rm sw}=(g^2/8)^2[1/P+1/(S-P)]$.

An ordinary receiver can use both contacts as probes, store the supplied control and target, and sample those same classes without knowing $r$.

* For $s\ge1/3$, feed half a Bell pair through the first contact. Measure nondestructively whether it has left the original Bell ray. This happens with probability $N=g/2+h$. On that branch send the same target through the second contact and test for return. The joint return probability is $q=h^2+g^2(1-r)/8$. Map return to the $Z_C$ class and nonreturn within that branch to the $I_C$ vector class. Split the remaining probability $1-N$ into unconditional weights $gh-h^2,\ S-N-gh+h^2,\ 1-S$ for these two classes and identity, respectively.
* For $s\le1/3$, feed two independent maximally mixed targets and measure their outputs jointly. The singlet probability is $v=(1-g^2r)/4$. Set $K=gh+g^2/8-1/8$. On singlet choose the $Z_C$ class with probability $K+1/2$. On triplet choose it with probability $K$. In each case allocate $1-S$ to identity and the remainder to the $I_C$ vector class. The total $Z_C$ probability is $K+v/2=P$.

All splitting probabilities are nonnegative in the indicated ranges. Applying the sampled operations to the stored input also reproduces the action on arbitrary entangled references. This simulation uses the axis average over each specimen. The singlet receiver alone attains the exact equal-prior optimum $1/2+g^2|r_1-r_0|/8$ for binary discrimination, even against arbitrary normalized process testers. The derivative above has identity input legs, so the contrast is also the contrast of two replacer slots supplied with a joint two-qubit Werner program state. Trace-distance contraction for that program bounds every tester.

## Optimal ordinary precision

One ordinary binary tester has click probability $D=2h^2/3+gh/2+7g^2(1-r)/48$. Its information $(7g^2/48)^2/[D(1-D)]$ is at least $7F_{\rm sw}/6$. Its tester weights the total spin-zero and spin-one sectors inside the two local Pauli-vector spaces by $1/2$ and $1/4$, respectively. The verifier checks exact positivity, trace normalization and the polynomial inequality throughout the parameter domain. [Analytic checks](check_hidden_thermal.py).

For the exact ordinary optimum, use the input-leg spin flip $iY$. An invariant ordered tester has $T=S_{123}\otimes I_4$, with $S_{123}=xI$ on spin $3/2$. In the two spin-$1/2$ copies its real symmetric multiplicity matrix has diagonal $(1/4,3/4-2x)$ and off-diagonal $z$, with $0\le x\le3/8$ and $z^2\le(3/4-2x)/4$. Maximizing the state Fisher information of $\sqrt{T}J\sqrt{T}$ over $x,z$ is exact because group averaging and conjugation preserve or increase the optimized tester information. At $g=3/4,\ r=1/4$ a rational lower and upper certificate gives $0.19263632\le F_{\rm ord}^{(2)}\le0.19263634$ versus $F_{\rm sw}=117/1972$. This is a single specimen with arbitrary ordinary ancillas and inter-contact memory. Run the certificate with the JSON alongside it. [Certificate](hidden-thermal-certificate/exact_bounds.py), [rational witnesses](hidden-thermal-certificate/regular_bounds.json), and [Mothe, Branciard and Abbott on thermometry comparisons](https://doi.org/10.1103/PhysRevA.109.062435).
