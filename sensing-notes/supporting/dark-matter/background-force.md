# A finite force background and inefficient photon counting

The target mode starts in vacuum, and each of two fixed regions can displace it even when the signal is absent. Can a switch still improve detection once the null produces real photons? For a background of 0.005 photons per region, 90% unflagged interference visibility, and 98% final photon-detection efficiency, the switched construction detects **51.0712%** of signals at **5% false alarms**. A fixed-order receiver with ideal readout detects at most **50.9769%** in this model. The margin is small and the receiver upper bound is conservative. [Two-region sensing model](../../03-models/axion-cavities.md) · [Force-timing and visibility model](timing-and-visibility.md)

Under the null, the displacements in the two regions are independent proper circular Gaussians, each with mean energy \(b\). Under the alternative the total forces have energy \(s\) per region and real covariance \(c\). Here \(s=0.36\), \(c=0.108\); for \(b=0.005\) the added signal energy is \(0.355\) per region. The extra signal covariance matrix must be positive semidefinite, requiring \(s-b\ge|c|\). The background force at each region is stable across the two possible routing times within a shot, and the draws refresh between shots. Random force entering the oscillator during an interval and loss after the interval are modeled separately. Both instruments inject vacuum at each encounter on their empty-device trajectory. They can retain or process energy already received from a force.

Write \(\rho_{\emptyset}\) for a chronological protocol's output if the forces vanish, \(\rho_b\) for its background-only output, and \(\rho_1\) for its signal-plus-background output. On vacuum input a circular Gaussian displacement of energy \(b\) prepares a thermal state with vacuum weight \(1/(1+b)\). Completely positive maps preserve operator inequalities. Retain the positive vacuum term after the first force; that component follows the empty-device path and arrives as vacuum at the second force. Independence of the two background forces yields

\[
\rho_b\succeq(1+b)^{-2}\rho_{\emptyset}.
\]

The [two-force operator bound](paired-force-bound.md) gives \(\rho_1\succeq L\rho_{\emptyset}\), where \(H=s^2-c^2\), \(L=(1+2s+H+c^2/H)^{-1}\). Thus any test with false-alarm probability at most \(f\) on actual background can have empty-device false-alarm probability at most \(f(1+b)^2\). Its miss probability on the alternative obeys

\[
M_{\rm ord}\ \ge\ L\max[0,1-f(1+b)^2].
\]

The ordinary protocol has arbitrary ancillary memory, arbitrary processing between the two mandatory force windows, and ideal final measurements. The background law is specified and independent across the two physical regions. Correlated background requires a different lower bound.

In the switched instrument let \(\eta\) be final photon-counting efficiency and \(v\) the known, unflagged control visibility. For either hypothesis with total energy \(s_j\), covariance \(c_j\) and \(H_j=s_j^2-c_j^2\), define

\[
P_j=\frac1{1+2\eta(s_j+c_j)},\qquad
C_j=\frac1{1+2\eta(s_j+c_j)+H_j},\qquad
D_j=\frac{P_j-vC_j}{2}.
\]

\(P_j\) is the probability of zero registered photons, and \(D_j\) is the probability of zero registered photons and dark control. For a frozen force pair both paths displace the target to the same \(|\alpha+\beta\rangle\); its no-count probability is \(e^{-\eta|\alpha+\beta|^2}\). Integration over the phase of the difference displacement gives the extra \(H_j\) in \(C_j\). Detection loss acts on the target after force accumulation and leaves the order phase intact in this model.

Set \((s_0,c_0)=(b,0)\), \((s_1,c_1)=(0.36,0.108)\). Report all registered photons and independently report a fraction \(z=(f-1+P_0)/D_0\) of the remaining dark outcomes, provided \(0\le z\le1\). This gives false-alarm probability \(f\) and signal detection \(1-P_1+zD_1\).

| \(b\) per region | Switch efficiency | Switch detection | Upper bound on ideal ordinary detection |
|---:|---:|---:|---:|
| 0 | 100% | 52.2644% | 50.9510% |
| 0.001 | 100% | 52.1155% | 50.9561% |
| 0.005 | 100% | 51.5194% | 50.9769% |
| 0.005 | 99% | 51.2963% | 50.9769% |
| 0.005 | 98% | 51.0712% | 50.9769% |

Each row has \(v=0.90,\ f=0.05\) and the same total alternative covariance. At perfect counting the certificate remains positive up to \(b\approx0.0085155\). At \(b=0.005\) it remains positive down to \(\eta\approx0.975839\). These are boundaries of this finite certificate. They do not give a fundamental noise threshold. Injected microwave forces with measured correlations could test the operating point. A comparison to a continuous dark-matter receiver must additionally address the spare cavity and selectable dwell discussed in the main note. [Reproduce the table and thresholds](check_timing_visibility.py)
