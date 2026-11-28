# Distinguishing amplification from conversion when the signal spectra match

A passive converter and a pair-creating amplifier can produce exactly the same thermal signal from vacuum. Reading their **outgoing physical idler** gives an ordinary two-homodyne experiment that distinguishes them with one vacuum-signal exposure. In one family the success probability tends to **75%**, while an arbitrary receiver confined to the signal needs incident energy growing quadratically with the bath occupation to achieve the same fixed confidence. This difference measures the value of idler access. [Reciprocal-gain comparison with a vacuum signal](outgoing-idler-receivers.md)

## A thermal output that hides the device from a vacuum signal

Use independent input modes $a,b$. The signal $a$ is initially in vacuum and the physical idler $b$ is thermal with common mean $n>\mu>0$ under both hypotheses. Choose a passive beamsplitter of power transmission $T=1-\mu/n$ or a two-mode squeezer of power gain $G=1+\mu/(n+1)$. Both choices give exactly the same thermal signal marginal of mean $\mu$. Each visit receives a fresh idler. The pump supplies the active device's energy.

Calibrate the amplitudes so that $a'=\sqrt T\,a+\sqrt{1-T}\,b$, $b'=-\sqrt{1-T}\,a+\sqrt T\,b$ for conversion. For amplification take $a'=\sqrt G\,a+\sqrt{G-1}\,b^\dagger$, $b'=\sqrt G\,b+\sqrt{G-1}\,a^\dagger$. Homodyne the two outgoing momentum quadratures, with vacuum variance $1/2$. The outputs are centered Gaussian. Each signal variance is $\mu+1/2$. The passive idler variance is $n-\mu+1/2$ and its covariance with the signal is $+\sqrt{\mu(n-\mu)}$. The active idler variance is $n+\mu+1/2$ and its covariance is $-\sqrt{\mu(n+1+\mu)}$.

Let $\rho_P,\rho_A$ be the magnitudes obtained by dividing each covariance by the product of standard deviations. Report conversion for equal signs and amplification for opposite signs. At equal priors the Gaussian quadrant probabilities give

$$
P_{\rm success}=\frac12+
\frac{\arcsin\rho_P+\arcsin\rho_A}{2\pi}
\ \longrightarrow\ \frac12+\frac1\pi\arcsin\sqrt{\frac{\mu}{\mu+1/2}}
\quad(n\to\infty).
$$

For $\mu=1/2$ this tends to $3/4$. Both quadrature analyzers and their relative phases with respect to the device must be calibrated. A homodyne local oscillator provides a readout resource. The count of incident **signal** photons excludes the thermal input, the pump and local-oscillator energy. Measuring outgoing modes does not give the receiver a record of the initial idler occupation.

If both analyzer phases and the device phase are unknown but stay fixed over pairs of specimens, heterodyne both outputs. For the two independent exposures obtain real quadrature vectors $A_1,A_2$ and $B_1,B_2$. Form $W=\det[A_1,A_2]\det[B_1,B_2]$. Local phase rotations have determinant one. Independence gives $\mathbb EW=2\det\operatorname{Cov}(A,B)$, positive for passive transfer and negative for active phase conjugation. After division by the product of marginal variances, this mean is $\pm2\rho^2$, where $\rho_P^2=\mu(n-\mu)/[(\mu+1)(n-\mu+1)]$ and $\rho_A^2=\mu/(\mu+1)$. Each normalized quadratic determinant has fourth moment 24, so Cauchy–Schwarz bounds the second moment of the normalized $W$ by 24. Averaging $R$ independent pairs and deciding by the sign therefore has error at most $6/(R\min(\rho_P,\rho_A)^4)$. The required count stays finite as $n$ grows. Loss of phase memory between the two specimens removes this guarantee.

## The signal-only energy bound

For arbitrary signal inputs, write $t=T$ or $G$. Each reduced channel has the same factorization into pure loss of transmission $t/(1+\mu)$ followed by a common quantum-limited amplifier of gain $1+\mu$. Let $\theta_t=\arccos\sqrt{t/(1+\mu)}$. The overlap operator of the two vacuum-loss isometries is $\cos(\theta_T-\theta_G)^{\hat n_a}$. The common final amplifier can be included in the receiving circuit. [Gaussian-channel factorization and the fixed-background sensing problem](https://arxiv.org/pdf/2306.15256) · [Energy-constrained optical loss sensing](https://arxiv.org/abs/1804.02211)

Let $E_P,E_A$ be the total expected signal photons incident across all visits under the two endpoint hypotheses. The receiver may use ancillas, joint measurements and feedback. For $c=\cos(\theta_T-\theta_G)$, the positive operator $I-c^{\hat n_a}$ is bounded by $(1-c)\hat n_a$. Telescoping the overlap of the two purified algorithm states and applying Cauchy–Schwarz at each visit gives

$$
|1-\langle\Psi_P|\Psi_A\rangle|\le (1-c)\sqrt{E_PE_A}.
$$

Thus error $\epsilon<1/2$ at equal priors requires $\sqrt{E_PE_A}\ge[1-2\sqrt{\epsilon(1-\epsilon)}]/(1-c)$. At fixed $\mu$, $|\theta_T-\theta_G|\sim\sqrt\mu/n$, yielding the quadratic lower bound. A coherent incident pulse with mean energy $E$, followed by signal homodyne, attains success $\Phi((\sqrt G-\sqrt T)\sqrt E/\sqrt{1+2\mu})$, where $\Phi$ is the standard normal distribution function. Choosing $E$ proportional to $n^2$ attains any fixed target below unit success. This accounting includes photons supplied by earlier amplification if they are sent into the sample again.

Even a single signal photon gives some information. Write $p_\mu(k)=\mu^k/(1+\mu)^{k+1}$. Sending $|1\rangle$ produces the diagonal output distribution $p_\mu(k)+t\,\partial_\mu p_\mu(k)$, obtained by multiplying the vacuum-output characteristic function by $1-t|\alpha|^2$. The optimal measurement is ordinary photon counting. Its total variation is

$$
D=(G-T)\frac{j}{\mu(1+\mu)}
       \left(\frac{\mu}{1+\mu}\right)^j,\qquad
j=\lfloor\mu\rfloor+1 .
$$

## What an incoming idler record buys

For a separate finite comparison choose **reciprocal strengths** $T=1/G$, incident signal Fock number $N$, and the same thermal idler distribution $p_j$ under both hypotheses. An input $|N,j\rangle$ can reach only outputs with total number $N+j$ under conversion and only outputs with number difference $N-j$ under amplification. For a given initial $j$ the two supports share only $|N,j\rangle$. The passive return amplitude is

$$
d_{Nj}=T^{(N+j)/2}
\sum_{\ell=0}^{\min(N,j)}(-1)^\ell {N\choose\ell}{j\choose\ell}
             [(1-T)/T]^\ell .
$$

The active return amplitude is $\sqrt T\,d_{Nj}$. This follows by expanding the beamsplitter and the two-mode squeeze in the Fock basis and is also a consequence of their partial time-reversal relation. [Jabbour and Cerf on the active and passive transformations](https://doi.org/10.1103/PhysRevResearch.3.043065)

For equal priors let $f(s)=(1-\sqrt{1-s^2})/2$. A nondemolition measurement of initial idler number followed by an arbitrary measurement of both outgoing modes gives error $\sum_jp_jf(\sqrt T\,|d_{Nj}|^2)$. If the final measurement is limited to the two outgoing number counts, this error becomes $(T/2)\sum_jp_j|d_{Nj}|^2$. A receiver holding a coherent purification of the incoming thermal idler can instead discriminate two pure global states with error $f(\sqrt T\sum_jp_j|d_{Nj}|^2)$. These three devices have different physical access.

| One incident signal photon, $G=2$, $n=1$ | Equal-prior error |
|---|---:|
| Count both physical output modes | 0.11051248 |
| Make the optimal coherent measurement on both physical output modes | 0.02984617 |
| Read initial idler number, then count both output modes | 0.07407407 |
| Read initial idler number, then make the optimal conditional joint measurement | 0.01736828 |
| Retain a coherent idler purification and make a joint measurement | 0.01109708 |

For the output-only calculation each hypothesis is a mixture of orthonormal vectors labeled by initial idler number. A passive vector at label $j$ and an active vector at label $l$ can share only the Fock cell $(N+(j-l)/2,(j+l)/2)$. It must have integer, nonnegative occupations. This constructs their weighted Gram matrix and hence the trace distance without truncating outgoing photons. Truncating the incoming thermal idler above 44 removes probability $2^{-45}$ in this example. [Numerical checks and Fock calculation](check_matched_thermal_idler.py)

There are also useful one-photon events that need only final counting. Detection of $(0,0)$ certifies active pair annihilation, with probability $p_1T(1-T)$ under amplification. Detection of $(2,0)$ certifies passive transfer, with probability $2p_1T(1-T)$ under conversion. For complementary patterns of independently prepared cells, either event at a known site identifies the binary pattern. This uses one incident signal photon at each probed site. At $T=1/2$ an incoming idler known to contain exactly one photon suppresses the shared $(1,1)$ output under both alternatives, giving perfect single-encounter classification on that heralded subensemble. The herald occurs with probability $p_1$, equal to $1/4$ at $n=1$.
