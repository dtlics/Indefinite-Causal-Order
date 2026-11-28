"""Verify ordinary lensing measurements. Requires NumPy."""

import numpy as np


def quadratic_plane(convergence, shear):
    a, b = shear
    return np.array([[convergence + a, b], [b, convergence - a]])


def ray_matrices():
    identity = np.eye(2)
    zero = np.zeros((2, 2))
    def lens(matrix):
        return np.block([[identity, zero], [-matrix, identity]])
    def drift(distance):
        return np.block([[identity, distance * identity], [zero, identity]])
    return lens, drift


def check_ray_and_local_measurement():
    k = 2 * np.pi / 633e-9
    radii = np.array([1e-3, 1e-3])
    separation, distance = 0.1, 0.3
    shear = np.array([[1., 0.], [0.5/np.sqrt(2), 0.5/np.sqrt(2)]])
    convergence = [1.3, 0.8]
    lens, drift = ray_matrices()

    def forward(shears):
        plates = [lens(quadratic_plane(a, b)) for a, b in zip(convergence, shears)]
        system = drift(distance) @ plates[1] @ drift(separation) @ plates[0]
        return system[:2, :2]

    def rotation(shears):
        matrix = forward(shears)
        return (matrix[1, 0] - matrix[0, 1]) / 2

    omega = rotation(shear)
    np.testing.assert_allclose(omega, separation * distance * np.linalg.det(shear))
    gradients = np.array([[shear[1, 1], -shear[1, 0]],
                          [-shear[0, 1], shear[0, 0]]]) * (separation * distance)
    norms = np.linalg.norm(gradients, axis=1)
    coefficient = np.min(k * radii**2 / norms)
    spot_radii = np.sqrt(coefficient * norms / k)
    azimuth = np.arctan2(gradients[:, 1], gradients[:, 0]) / 2

    def phase(shears):
        total = 0.
        for i in (0, 1):
            theta = azimuth[i]
            spot_a = spot_radii[i] * np.array([np.cos(theta), np.sin(theta)])
            spot_b = spot_radii[i] * np.array([-np.sin(theta), np.cos(theta)])
            plate = quadratic_plane(convergence[i], shears[i])
            total += k / 2 * (spot_a @ plate @ spot_a - spot_b @ plate @ spot_b)
        return total

    for direction in np.eye(4).reshape(4, 2, 2):
        step = 1e-6
        probe = shear + step * direction
        angle = phase(probe) - phase(shear)
        estimator_mean = omega + np.sin(angle) / coefficient
        np.testing.assert_allclose((estimator_mean - omega)/step,
                                   (rotation(probe) - omega)/step, atol=2e-10)
    rms = 1 / (coefficient*np.sqrt(1000))
    print(f"Ray rotation component {omega:.9f}; ordinary bound attained, "
          f"lambda={coefficient:.6f}; 1000-photon local RMS {rms:.10f}.")


def check_reciprocity():
    rng = np.random.default_rng(608)
    dimension = 8
    # Real orthonormal propagation modes give a unitary symmetric kernel.
    modes, _ = np.linalg.qr(rng.normal(size=(dimension, dimension)))
    propagation = (modes * np.exp(1j*rng.normal(size=dimension))) @ modes.T
    swap = np.eye(dimension**2).reshape(dimension, dimension, -1).swapaxes(0, 1)
    swap = swap.reshape(dimension**2, dimension**2)
    bell = np.eye(dimension).ravel() / np.sqrt(dimension)
    for _ in range(10):
        a, b = [np.diag(np.exp(1j*rng.normal(size=dimension))) for _ in (0, 1)]
        forward, reverse = b @ propagation @ a, a @ propagation @ b
        state = np.kron(forward, np.eye(dimension)) @ bell
        state_reverse = np.kron(reverse, np.eye(dimension)) @ bell
        np.testing.assert_allclose(swap @ state, state_reverse, atol=1e-14)
        antisymmetric = (np.eye(dimension**2) - swap) / 2
        ordinary = np.vdot(state, antisymmetric @ state).real
        switched = np.linalg.norm(state - state_reverse)**2 / 4
        np.testing.assert_allclose(ordinary, switched, atol=1e-14)
    print("Ten randomized reciprocal two-screen instances: full Bell-state and dark-port equality.")


def check_gaussian_orders():
    # Dimensionless x/σ and kσ times paraxial slope. Minimum-uncertainty
    # Gaussian has Var(x/σ)=1 and Var(kσ slope)=1/4 in both coordinates.
    covariance = np.diag([1., 1., .25, .25])
    lens, drift = ray_matrices()
    at_b = drift(1.) @ lens(np.diag([3., .5]))
    cov_after = (at_b @ covariance @ at_b.T)[:2, :2]
    def information(cov):
        kg_sigma2 = .5
        mean_xy = cov[0, 1]
        var_xy = cov[0, 0] * cov[1, 1] + mean_xy**2
        return 16 * kg_sigma2**2 * var_xy
    f_early, f_late = information(covariance[:2, :2]), information(cov_after)
    mixed_orders = (f_early + f_late) / 2
    np.testing.assert_allclose([f_late, f_early, mixed_orders], [8.5, 4., 6.25])
    print(f"Aligned Gaussian, orientation FI: forward {f_late:g}, reverse {f_early:g}, "
          f"balanced switch {mixed_orders:g} /rad^2 per photon.")


def check_fresnel_fields(size=384, half_width=20, step=1e-5):
    dx = 2*half_width/size
    coordinate = (np.arange(size)-size//2)*dx
    x, y = np.meshgrid(coordinate,coordinate,indexing="ij")
    frequency = 2*np.pi*np.fft.fftfreq(size,d=dx)
    px, py = np.meshgrid(frequency,frequency,indexing="ij")
    free_kernel = np.exp(-0.5j*(px**2+py**2))
    initial = np.exp(-(x**2+y**2)/4).astype(complex)
    initial /= np.linalg.norm(initial)
    plate_a = np.exp(-0.5j*(3*x**2+0.5*y**2))

    def propagate(state):
        return np.fft.ifft2(np.fft.fft2(state)*free_kernel)

    def plate_b(angle):
        # Principal scaled curvatures .8 +/- .5 ensure both curvatures are positive.
        xp =  np.cos(angle)*x+np.sin(angle)*y
        yp = -np.sin(angle)*x+np.cos(angle)*y
        return np.exp(-0.5j*(1.3*xp**2+0.3*yp**2))

    at_b_after_a = propagate(plate_a*initial)
    profile = np.abs(at_b_after_a)**2
    second_moments = np.array([np.sum(profile*x*x), np.sum(profile*y*y), np.sum(profile*x*y)])
    np.testing.assert_allclose(second_moments,[4.25,0.5,0],atol=2e-11)

    def branches(angle):
        b = plate_b(angle)
        return b*at_b_after_a, plate_a*propagate(b*initial)

    nominal = branches(0)
    up, down = branches(step), branches(-step)
    derivatives = [(a-b)/(2*step) for a,b in zip(up,down)]
    norm2 = np.array([np.vdot(d,d).real for d in derivatives])
    connections = np.array([np.vdot(v,d) for v,d in zip(nominal,derivatives)])
    fixed = 4*(norm2-np.abs(connections)**2)
    joint_switch = 4*(np.mean(norm2)-abs(np.mean(connections))**2)
    np.testing.assert_allclose(connections,0,atol=2e-11)
    np.testing.assert_allclose(np.r_[fixed,joint_switch],[8.5,4,6.25],atol=8e-8,rtol=0)

    # Conventional signed SLD readout for the physical forward order at nominal alignment.
    derivative_mode = derivatives[0]-nominal[0]*connections[0]
    derivative_mode /= np.linalg.norm(derivative_mode)
    detection_modes = [(nominal[0]+sign*derivative_mode)/np.sqrt(2) for sign in (-1,1)]
    probabilities = np.array([abs(np.vdot(mode,nominal[0]))**2 for mode in detection_modes])
    slopes = np.array([2*np.real(np.vdot(mode,nominal[0]).conj()*np.vdot(mode,derivatives[0]))
                       for mode in detection_modes])
    classical = np.sum(slopes**2/probabilities)
    np.testing.assert_allclose(probabilities,[0.5,0.5],atol=3e-10)
    np.testing.assert_allclose(classical,fixed[0],atol=1e-10)
    print(f"Independent Fresnel-field and signed-detector check: forward FI {classical:.8f}.")


if __name__ == "__main__":
    check_ray_and_local_measurement()
    check_reciprocity()
    check_gaussian_orders()
    check_fresnel_fields()
