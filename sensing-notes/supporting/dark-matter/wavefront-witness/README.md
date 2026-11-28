# A finite fixed-order receiver for the sign of a Gaussian wavefront

At \(s=0.45\) and \(m=0.171\), this ordinary receiver attains trace distance **at least 0.22900720** between the two wavefront signs. The joint output of the standard vacuum-input switch has trace distance **0.22899224**. For equal priors the corresponding success probabilities are at least 0.61450360 and 0.61449612. The small difference rules out a switch advantage over all ordinary receivers at these parameters under the vacuum condition below.

Each device displaces a single oscillator, first by \(\alpha\), then by \(\beta\). The two hypotheses are zero-mean proper complex Gaussians with \(\mathbb E|\alpha|^2=\mathbb E|\beta|^2=s\) and \(\mathbb E[\alpha^*\beta]=\pm im\). The first incident probe is vacuum. When the first displacement is zero, the receiver also supplies vacuum to the second port. After a nonzero first displacement it can couple the mode to a pump and protected quantum memory.

## Receiver and resource cost

1. Rotate the first output by \(\pi/2\), giving \(\gamma=i\alpha\) and real cross covariance \(\mathbb E[\gamma^*\beta]=\pm m\). Coherently retain the first Fock sectors \(0\le n\le11\). On the complementary outcome send vacuum through the second port and return a fair decision.
2. On the retained space, a row \((n,j,\ell,w)\) in the data file contributes \(w/10^9\) times \(|j\rangle_{\rm probe}|\mathrm{parity}(n),\ell\rangle_{\rm memory}\) to the image of \(|n\rangle\). Each memory label \(\ell\), within its parity, has definite charge \(n-j\). Distinct first photon numbers therefore have orthogonal images. For each \(n\), an orthogonal failure flag with a vacuum probe completes the squared amplitudes to one. It also gives a fair decision. The vacuum column has only \(j=0\). [Integer receiver amplitudes](receiver.json)
3. After the second displacement, resolve the total charge \(N=n-j+k\), with \(k\) the final probe photon number. Retain \(-30\le N\le33\), perform the certified joint probe-memory measurement in these sectors, and return a fair decision outside them. This is a legitimate measurement on the full oscillator. Discarded sectors were included in the per-shot accounting.

The second input can contain up to **41 photons**. Its unconditional mean is **0.36794442 photons**, including the vacuum on aborted branches. With the joint first/second Fock statistics, the mean positive increment \(\mathbb E[(j-n)_+]\) is **0.13513045 photons**. The example uses upward transitions \(j>n\), even though its mean second input lies below the incoming mean from the first displacement, 0.45. A restriction forbidding upward transitions defines a different physical comparison.

## Physical output calculation

Put \(B=(1+s)^2-m^2\), \(a=(s+s^2-m^2)/B\), \(d=m/B\), and define

\[
 M=\begin{pmatrix} a&d&-d\\d&a&1-a\\-d&1-a&a\end{pmatrix}.
\]

The coherent-state generating function for a displacement has the factor
\(\exp(-|\beta|^2/2+uv+u\beta-\beta^*v)\), with formal output and input variables \(u,v\). Multiplying the ket and bra factors with those of the first coherent state introduces \(\exp(-|\gamma|^2-|\beta|^2)\). Gaussian integration gives the new covariance \(\Sigma(I+\Sigma)^{-1}\), whose diagonal is \(a\) and whose off-diagonal is \(d\) for the positive sign. Collecting all six source variables yields \(B^{-1}\exp(L^\mathsf{T}MR)\), where the left powers correspond to \((n,k,j')\) and the right powers to \((n',k',j)\). Reversing the sign multiplies the coefficient by \((-1)^{n+n'}\).

Write \(\Gamma_t(M)_{p,q}\) for the permanent of the matrix with rows and columns repeated according to occupation vectors \(p,q\) of equal total \(t\), divided by \(\sqrt{\prod_i p_i!\,q_i!}\). For even \(n\), odd \(n'\), define

\[
 C_N[(n,j),(n',j')]=\frac{2}{B}
 \Gamma_{N+j+j'}(M)_{(n,k,j'),(n',k',j)},\qquad
 k=N-n+j,\quad k'=N-n'+j'.
\]

Negative occupation gives zero. If \(A\) and \(D\) are the even and odd matrices of the retained isometry amplitudes, the two off-diagonal blocks of the physical state difference in sector \(N\) are \(X_N=AC_ND^\mathsf{T}\) and \(X_N^\mathsf{T}\). For any real contraction \(Q_N\), \(\sum_N\operatorname{Tr}(Q_N^\mathsf{T}X_N)\) is an achievable lower bound on the trace distance. The corresponding binary measurement has off-diagonal observable blocks \(Q_N,Q_N^\mathsf{T}\).

## Reproduce the certificate

Run the following command in this folder with Python 3.10 or later and NumPy. The check evaluates the supplied fixed amplitudes. [Verification script](check_finite_wavefront.py)

~~~sh
python check_finite_wavefront.py
~~~

The script uses a floating-point polar decomposition to propose each \(Q_N\), rounds its entries to integers and divides by a certified operator-norm upper bound. This last bound is the square root of the maximum absolute row sum of the smaller Gram matrix, rounded upward with integer arithmetic. The resulting observable is a valid contraction independent of SVD accuracy. All contractions with the kernel rounded to a \(2^{-40}\) grid are then evaluated with Python integers and rational denominators.

The kernel recurrence removes one row from the permanent and sums over the three possible columns. In normalized occupations a term has coefficient \(M_{ij}\sqrt{q_j/p_i}\). Replacing the entries of \(M\) by their absolute values bounds the sum of absolute path weights by \(\|\lvert M\rvert\|^t<(51/50)^t\). The latter inequality follows from \((51/50-a)(51/50-1)>2d^2\) in the symmetric two-dimensional block of \(\lvert M\rvert\). On IEEE binary64 each recursion level needs at most 20 rounding factors per path, including the coefficients, square roots, products, additions and division. The use of absolute path weights covers cancellation. The script checks for floating-point underflow or overflow during the recurrence. For maximum total occupation \(t_{\max}=115\), including grid rounding, the resulting uniform kernel error per entry is below \(1.044\times10^{-11}\). The script multiplies it by the exact sum of absolute coefficients of the chosen linear measurement.

For the standard switch, put \(z=1+2s+s^2-m^2-2im\). The distance is \(\sum_{n\ge0}(2s)^n|\operatorname{Im}z^{-n-1}|\). Sixty rational complex terms give a lower endpoint. Replacing \(|z|\) by \(\operatorname{Re} z\) bounds the omitted tail by a convergent geometric series. The verified fixed-order excess in trace distance is **greater than 0.00001496**. This calculation compares one chosen ordinary receiver with the standard switch at the specified covariance.
