# Correlated phase shifts in an unidentified Raman sideband

A carrier photon can find an active sideband through inelastic scattering. On its next visit that sideband acquires a phase. Interfering the two visit orders makes the relative phase sensitive to correlations between the two cells. For **64 equally likely sidebands**, a modeled switch attains **0.35968** Fisher information per specimen at zero correlation. Every definite-order receiver with the same two incident photon visits has information at most **0.125**. The resulting factor of **2.88** requires a coherent acoustic preparation in each cell. [Scattering calculation](../supporting/spectral-diffusion/spectral.tex) · [Independent propagation of both orders](../supporting/spectral-diffusion/check_raman.py)

## Which fluctuation is measured?

At the entrance of each cell, a fluctuation shifts the phase of one incoming sideband by $\delta X$ or $\delta Y$. The carrier bypasses the fluctuation. The cell then converts photons between the carrier and that sideband. Both cells address the same index $j$, chosen uniformly and freshly for each specimen. An example would be one active angular channel among several outputs at a common Stokes frequency. The mean signs vanish, and their correlation $\theta=\mathbb E[XY]$ is the unknown quantity.

For identical ideal converters with conversion probability $p$, the overlap between the two routes is $1-p+p\,e^{i\delta(Y-X)}$. At $\delta=\pi/2$, full conversion turns a single control measurement into a measurement of the sign product. An actual Raman cell can leave a vibrational record of which cell converted the photon first. The following number-conserving optical model includes that record explicitly.

Each cell has its own acoustic mode $b$ and couples optical carrier $a_c$ to sideband $a_j$ through

$$
H/\hbar=g(a_j^\dagger a_c b^\dagger+a_c^\dagger a_j b).
$$

The cells start in separate phase-locked coherent acoustic states with mean occupation four apiece. Both possible routes use the same oscillator in a given cell. With pulse area $gT=0.659$ and $\delta=\pi/2$, the carrier converts with probability $0.90378$. After the acoustic modes are discarded the switch control has mean $A+B\theta$, with $A=0.0097125$ and $B=0.5997033$. This gives $B^2/(1-A^2)=0.35968$ at $\theta=0$. Independent number-diagonal acoustic preparations make $B=0$ for this carrier input and control readout. An observable conversion peak can therefore coexist with zero sensitivity to the two phase shifts.

## Which receiver and energy budget?

The ordinary bound permits arbitrary input states, coherent memories, interleaving and adaptive choice of later probes. Even if the receiver learns $j$ and the second sign immediately after the first input enters, its local information over $N$ specimens obeys $F_{\rm ord}^{(N)}(0)\le 4ND/d$, where $D$ is the mean photon number incident on both cells together. The first input must cover a hidden band. In the switched test, one photon makes both visits, giving $D=2$. Both models also have the acoustic preparation built into the device. As a sensitivity check, giving the ordinary receiver eight extra incident optical photons to account for the eight mean phonons gives an upper bound of $0.3125$ at $d=128$. Equating their *counts* is a resource convention. Acoustic and optical quanta have different energies.

If the active band is disclosed **before** the first input, an explicit ordinary two-probe interferometer reaches **0.77649** at the same operating point. A preliminary carrier probe of a reusable specimen identifies the band on conversion, which occurs with probability 0.90378 here. A fluctuation in the reciprocal conversion phase also changes the task. At full conversion, an ordinary round trip picks up the phase difference directly and interferometry can measure binary parity perfectly. The proposed advantage concerns a hidden, sideband-selective **entrance** phase. [Ordinary witnesses and accessible-port assumptions](../supporting/spectral-diffusion/spectral.tex)

## A laboratory scale

The four-phonon calculation requires strong conversion while one optical photon remains in the apparatus. Kharel and colleagues reported a bare coupling $g_0\simeq2\pi\times18$ Hz and an optical linewidth of about $2\pi\times73$ MHz in a bulk crystalline device. At that coupling the specified pulse would last **5.8 ms**, while the measured linewidth corresponds to an optical energy lifetime of about **2.2 ns**. A pump-enhanced device would require a new accounting of its added drive, phase reference and noise. The calculation establishes a sensing regime for the Hamiltonian above and quantifies the hardware gap in this published example. [Kharel et al., Science Advances](https://pmc.ncbi.nlm.nih.gov/articles/PMC6450694/)
