# Catching a frequency burst whose onset is unknown

**The switched receiver catches at least 80.17% of bursts at every possible onset, with a 4.03% probability of any false alarm during the entire watch.** Each burst lasts $141.5/D$ and shifts the center angular frequency by $D$, the phase-diffusion rate. At 128 hidden side rails, every ideal ordinary receiver has some onset at which it catches at most **54.27%** of those bursts, even if it chooses its sampling delays adaptively. The receiver starts with the quiet field, pays for monitoring before the burst, and gets no credit for an alarm before or after it. For $D=2$ per second this is a 70.75-second excursion somewhere in a 500-second watch.

## What is monitored

The field has known baseline angular frequency. Its phase increments have variance $2Dt$. At an unknown time $\nu$ a positive shift $A$ starts and lasts for $L$. Each acquisition stores two endpoint phases separated by a committed delay $t$. The pair shares a uniformly random phase mask and private side rail, both refreshed before the next pair. The field increment remains observable by visiting the two held records in coherent orders. There is one forward call per cell. Time is serial and one photon is admitted per encounter. The masks and rails are private for both receivers. The burst sign, nominal center and diffusion rate are calibrated. [Phase-router access model and ordinary delay bounds](phase-diffusion.md).

An alarm is the first reported detection. Under the null, its probability anywhere in a $1000/D$ watch must be at most 5%. Under a burst, a successful alarm must occur **during** the burst. The performance guarantee takes the minimum over all onsets for which the complete burst fits in the watch.

## A receiver with an exact finite guarantee

Use $t=1/(2D)$, $A=D$, control visibility $v=.90$ and registered-reading probability $\eta=.80$. Midpoint quadrature readout returns a signed vote or a flagged erasure. Write $c=v e^{-Dt}\sin(At/2)$. Under the null the respective probabilities of $+1,-1,0$ are $\eta(1-c)/2,\eta(1+c)/2,1-\eta$. A fully shifted interval interchanges the first two.

Start a counter at zero, add each vote, and replace negative values by zero. Alarm when it first reaches 26. This is Page's cumulative sum rule because the signed vote is proportional to the log likelihood ratio and an erasure has zero likelihood ratio in log units. The integer recursion checks all 2,000 attempted time bins. The probability of any false alarm is between .040271232458 and .040271232497. For every grid onset with 282 fully affected bins the unconditional detection probability is at least .801766438344. An arbitrary off-grid burst lasting $141.5/D$ contains at least 282 complete bins. A partially affected leading bin shifts its vote probability monotonically towards the changed law, so it preserves this lower bound. The recursion retains paths that are still waiting at onset; an earlier false alarm counts as failure. [Page's cumulative sum test](https://doi.org/10.1093/biomet/41.1-2.100) and [directed integer verifier](check_transient_monitor.py).

**A shift of unknown sign can also be detected.** Measure at the baseline quadrature, so null votes are symmetric. Test a window of 380 votes every 20 bins, and stop when the absolute vote sum reaches or exceeds 61 in any of the 82 windows. A burst of duration $200/D$ contains a whole tested window. If its shift maintains either sign and has magnitude between $D$ and $2D$, including when that magnitude varies within the burst, the signed vote probabilities in each fully affected bin dominate those at the smallest shift in the correct direction. The null union bound is below 4.17%. A directed trinomial calculation, subtracting all possible prior false alarms, gives **at least 82.76% timely detection**. This uses one signed quadrature for both directions and averages over no onset or sign prior. [Two-sided finite check](check_transient_monitor.py).

## Why an ordinary receiver misses some onsets

Fix a candidate interval $I$. For a reading lasting $t_i$, let $\ell_i$ be the time spent inside $I$. The channel's coherence changes from $e^{-Dt_i+i\omega t_i}$ to $e^{-Dt_i+i\omega t_i+iA\ell_i}$. Giving an ordinary receiver the hidden rail and the second phase after its first exposure leads to the Fisher bound
$$
F_A\le \frac4d\,\mathbb E\sum_i\frac{\ell_i^2}{e^{2Dt_i}-1}
\le \frac{2L}{dD}.
$$
The estimate includes arbitrary memory and classical choices of committed delays. It follows from $\ell_i\le t_i$, $\sum_i\ell_i\le L$, and the parameter-independent uniform phase mask. Interrogations before onset are included and have zero derivative. For an event with null probability $p_0$ and changed probability $p_1$, integrate the binary Fisher metric to obtain
$$
\arcsin\sqrt{p_1}\ \le\ \arcsin\sqrt{p_0}+|A|\sqrt{L/(2dD)}.
$$

Seven disjoint candidate intervals of length $141.5/D$ fit in the watch. Since only the first alarm counts, the null alarm probability in at least one is at most $.05/7$. Applying the inequality to that interval gives the 54.27% ceiling at $d=128$. At $d=1024$ it falls to **11.60%**. Every interval length $L\le250/D$ admits at least four disjoint placements. At $d=128$, the least favorable one would need $L\ge253.50/D$ to reach 80% power. Thus the ordinary receiver needs **more than $250/D$** to guarantee 80% at every onset. The number of disjoint placements changes with the proposed burst duration.

An independent limit captures extremely stringent false-alarm budgets. Even an oracle revealing an entire unwrapped Brownian phase trace has relative entropy $A^2L/(4D)$ between the two laws. For $K$ disjoint candidate windows, binary data processing requires $A^2L/(4D)\ge {\rm kl}(p_1\|\alpha/K)$ when the timely detection guarantee is $p_1>\alpha/K$. A separate Kraus-operator comparison combines hidden-rail dimension and the logarithm of the false-alarm budget in one lower bound. [High-reliability converse](transient-false-alarms.md).

## Mean delay after a persistent change

For a persistent step, one can instead demand a mean null waiting time of at least $\Gamma$ and minimize the worst conditional mean delay over grid onsets that occur before a first alarm. The comparison here uses the same synchronized cadence $t=1/(2D)$ for both receivers. A threshold of 30 gives switched mean null waiting time $67394.34/D$. Its worst conditional mean detection delay is **$124.020/D$**. The counter initialized at zero maximizes the waiting time; any positive value inherited at onset can only accelerate the alarm.

For every ordinary receiver with mean null waiting time at least $\Gamma=67390/D$, some survival-conditioned grid block of length $W=705/D$ has null alarm probability at most $W/\Gamma$, or arbitrarily close. Otherwise geometric decay over successive blocks would give a smaller mean null waiting time. At the start of this block all past records and the conditioned quantum memory have the same joint law before a change. At each later time $s\le W$ the fixed-cadence Fisher bound limits the angle increase to $\sqrt{s/C}$ with $C=d(e^{2Dt}-1)/(A^2t)$. Let $a=\arcsin\sqrt{W/\Gamma}$. Integrating the survival lower bound gives
$$
\sup_\nu \mathbb E_\nu[\tau-\nu\mid\tau>\nu]\ \ge\
\int_0^W \cos^2\!\left(\min\{\pi/2,a+\sqrt{s/C}\}\right)\,ds .
$$
At $d=128$ this is **$253.38/D$**, more than twice the switched delay. The finite-burst comparison above allows variable committed delays. This persistent-change mean bound assumes completed fresh pairs at each synchronized grid boundary. [Ordinary and switched delay checks](check_transient_monitor.py).

## A conventional phase-continuous receiver

If a conventional instrument can read a common unwrapped phase, it can use 28 disjoint $35/D$ windows and alarm when the endpoint phase difference exceeds the baseline by three null standard deviations. Its probability of any false alarm is at most $28\Phi(-3)=3.78\%$. Every burst lasting $70/D$ contains a whole window. For that window the standardized mean is $\sqrt{35/2}$, yielding timely detection at least $\Phi(\sqrt{35/2}-3)-28\Phi(-3)=84.38\%$, including the possibility of a preceding false alarm. This conventional receiver detects shorter bursts than the switched protocol when granted that access.

The finite guarantees concern the specified masked, held records. They do not include a measured switching, copying or reset latency. An experiment must establish that the source actually supplies those records, and that neither receiver can recover a persistent phase reference from neighboring acquisitions. [Ordinary continuous-clock controls](phase-diffusion.md).
