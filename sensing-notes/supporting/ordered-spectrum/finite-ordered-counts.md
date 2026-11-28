# Signed Walsh readout in one chronological sweep

An ordinary receiver identifies the occupied Walsh mode **and its sign with
at least 99.8929% success** in the following ideal finite experiment. There
are 65,536 possible modes and one unknown real tone of amplitude \(1/2\).
The receiver obtains one weak output qubit per time bin for one complete
period. It stores those outputs coherently, applies a passive Walsh mode
transform after encoding each qubit into its zero- and one-particle levels,
and uses a phase-locked local oscillator for its final homodyne readout.
This is an attainable receiver; its physical memory, mode sorter and
detectors need to be accounted for in a device comparison.

## Source and measurement

Take \(M=N=65{,}536\), \(d=16\), \(\beta=1/2\), and
\(\mu_t=\sigma a\chi_\nu(t)\), where \(a=1/2\), \(\sigma\in\{+1,-1\}\)
and \(\chi_\nu\) is the unknown Walsh character. The independent raw
outputs have diagonal entries \(1-\tau,\tau\) and real off-diagonal
entry \(c\mu_t\), where \(\tau=\beta/d^2=1/512\) and
\(c^2=\beta(1-\beta)/d^2=1/1024\). Set \(g=c^2 a^2=1/4096\).
The matched output has field amplitude \(\sigma\sqrt{S}\) for \(S=Ng=16\).
Split each transformed mode into counting fraction \(h=3/4\) and
retained fraction \(\ell=1/4\), using vacuum on the other beamsplitter
input. The declared mode is the unique counting port with at least
\(r=3\) particles; missing or multiple candidates count as an error.
Homodyne the retained candidate in the calibrated real quadrature to
declare the tone sign. No further source exposure is required.

## Exact bright-port number tail

For a single output mode \(b\), form its normally ordered generating
polynomial \(H(x,y)=\langle e^{xb^\dagger}e^{yb}\rangle\). For either
true tone sign the balanced moments depend only on \(g\). Taking the
positive sign for display, its bright counting port obeys

\[
 H(x,y)=\left(1+\frac{h\tau xy}{N}
                   +\sqrt{\frac{hg}{N}}(x+y)\right)^N .
\]

The inputs have zero and one particle only, so this follows by
factorizing over independent input bins. For the output number \(C\),
the binomial moment \(m_k=\mathbb E\binom Ck\) is \(k!\) times the
\(x^k y^k\) coefficient. Choosing \(j\) sites for the \(xy\) term,
then \(k-j\) sites each for the two linear terms, gives

\[
 m_k=k!\sum_{j=\max(0,2k-N)}^k
   \binom Nj\binom{N-j}{k-j}\binom{N-k}{k-j}
   (h\tau/N)^j(hg/N)^{k-j}.
\]

For an integer \(C\ge r\), the beta integral
\(r\binom Cr\int_0^1 t^{r-1}(1-t)^{C-r}dt\) equals one.
Expanding the last factor and averaging therefore gives

\[
 \Pr(C\ge r)=\sum_{k=r}^{N}(-1)^{k-r}\binom{k-1}{r-1}m_k .
\]

Taylor remainders for \((1-t)^{C-r}\) on \(0\le t\le1\) alternate in
sign. A truncation with even \(k-r\) bounds the tail above and a
truncation with odd \(k-r\) bounds it below. Taking \(k=69\) and
\(k=70\) gives rational lower and upper bounds for the bright miss;
both round to **0.0005265644692897**. The interval width is less than
\(1.1\times10^{-21}\). The calculation uses the exact photon distribution
through its moments, without a Poisson approximation.

## False candidates and retained sign

At each dark port the signed input amplitudes occur equally often with
the two signs. Its generating polynomial is

\[
 \left[\left(1+\frac{h\tau xy}{N}\right)^2
                -\frac{hg}{N}(x+y)^2\right]^{N/2}.
\]

In the square brackets the \(xy\) coefficient is \(2h(\tau-g)/N\ge0\);
the \(x^2,y^2\) coefficients are negative. After taking their absolute
values and setting \(x=y=u\), the bracket becomes
\((1+h\tau u^2/N)^2\). Hence the coefficient of \(x^ry^r\) in
absolute value is at most \(\binom Nr(h\tau/N)^r\).
Using \(\Pr(C\ge r)\le\mathbb E\binom Cr\) and summing over the
\(M-1\) wrong ports gives a false-candidate probability at most
**0.00020599050913**.

For \(X=(b+b^\dagger)/\sqrt2\) on the retained true mode,
factorization of the moment-generating function gives

\[
 \mathbb E e^{-s\sigma X}=
 e^{s^2/4}\left(1+\frac{\ell\tau s^2}{2N}
                       -s\sqrt{2\ell g/N}\right)^N
 \le\exp\left[\frac{1+2\ell\tau}{4}s^2-s\sqrt{2\ell S}\right].
\]

Optimizing the Chernoff bound puts the sign error at most
\(\exp[-2\ell S/(1+2\ell\tau)]<0.000338091117\).
The count and homodyne observables act on distinct output arms. Thus a
union bound with the hypothetical sign measurement on the true mode
also bounds failure when the counting outcome selects the measured port.
Adding the three error bounds gives the stated success.

Run `python check_finite_counts.py` from this directory to reproduce
the result with standard-library rational arithmetic. The checker
also bounds the exponential using the reciprocal of a finite positive
Taylor sum.
