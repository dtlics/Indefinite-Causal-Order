# Inferring the pulse scale internally

Fix the operating point of the two conditional dephasers at equal unknown kick probability $c=1/2$. The joint switch probabilities at effective lag coordinate $t$ are $(1-c)^2+c^2(1-t)$, $2c(1-c)$ and $c^2t$. Locally each derivative with respect to $c$ is $4t$ times its derivative with respect to $t$. A single lag therefore confounds the pulse scale and the signal.

Use both planned lag settings equally often and retain the setting label. Independently assign a fraction $1-\lambda$ of pairs to two ordinary Bell probes, one per cell. The two nonidentity flags are independent Bernoulli variables with parameter $c$. Conditional on any axis their distributions depend only on $c$, and polarities and radii are independent between cells. These pilot pairs give information $8$ about $c$ at the operating point, with zero signal cross term. Measure the full switch on the remaining pairs.

Let $S=\sum_j w_j F_j g_jg_j^{\mathsf T}$, $b=\sum_j w_j F_j(4t_j)g_j$ and $G=\sum_j w_j F_j(4t_j)^2$, where $g_j=\nabla t_j$, $F_j=1/[2t_j(2-t_j)]$, and $w_1=w_2=1/2$. The nuisance-adjusted information matrix is $\lambda S-\lambda^2bb^{\mathsf T}/[\lambda G+8(1-\lambda)]$. Weighted Cauchy–Schwarz gives $bb^{\mathsf T}\preceq GS$, hence

$$
F_{\rm eff}\succeq\frac{8\lambda(1-\lambda)}{\lambda G+8(1-\lambda)}S.
$$

At $(\omega\Delta,r\Delta)=(0.05,0.005)$ and lags $\Delta,2\Delta$, the effective $t$ values are $0.00581047,0.01650098$. The rational two-slot gauge implies $F_j/U_j>1.30028$ at both lags, where $U_j=0.771302/(4t_j)$ is the calibrated ordered upper bound. With $\lambda=0.93$ the prefactor exceeds $0.865$. The resulting information exceeds $1.124$ times the ordered upper matrix for the same equal-allocation lag design, even when the ordered protocol is granted the true pulse scale. Both lags remain locally identifiable. The comparison assigns all pilot exposures to the switch-assisted design and charges both field cells for each pair.
