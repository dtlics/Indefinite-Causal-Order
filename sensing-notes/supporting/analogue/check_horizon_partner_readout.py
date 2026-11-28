"""Independent covariance-SLD checks for partner-mode thermometry (vacuum variance one)."""

import numpy as np


OMEGA = np.kron(np.eye(2), np.array([[0, 1], [-1, 0]]))
SQUEEZE = np.kron(np.array([[0, 1], [1, 0]]), np.diag([1, -1]))


def covariance(r, occupation, transmission):
    symplectic = np.cosh(r)*np.eye(4) + np.sinh(r)*SQUEEZE
    thermal_input = (2*occupation+1)*np.eye(4)
    return transmission*symplectic@thermal_input@symplectic.T + (1-transmission)*np.eye(4)


def independent_qfi(point):
    """Use the covariance SLD on full phase space and finite-difference derivatives."""
    state = covariance(*point)
    step = 1e-5
    derivatives = []
    for j in range(3):
        delta = step*np.eye(3)[j]
        gradient = (covariance(*(point+delta))-covariance(*(point-delta)))/(2*step)
        derivatives.append(gradient.ravel())
    jacobian = np.column_stack(derivatives)
    sld_operator = np.kron(state,state)-np.kron(OMEGA,OMEGA)
    return 0.5 * jacobian.T@np.linalg.solve(sld_operator,jacobian)


def homodyne_fisher(point):
    """Classical normal-covariance Fisher information for the two measured X coordinates."""
    def measured(theta):
        return covariance(*theta)[np.ix_([0,2],[0,2])]
    inverse = np.linalg.inv(measured(point))
    step = 1e-5
    score_terms = []
    for axis in range(2):
        delta = step*np.eye(3)[axis]
        score_terms.append(inverse@(measured(point+delta)-measured(point-delta))/(2*step))
    return np.array([[0.5*np.trace(left@right) for left in score_terms]
                     for right in score_terms])


def check(point):
    r, n, eta = point
    u, h = 2*n+1, 1-eta
    a = h+eta*u*np.cosh(2*r)
    c = eta*u*np.sinh(2*r)
    lam = np.sqrt(a*a-c*c)
    denominator = lam**2+2*h**2*np.sinh(2*r)**2
    predicted = 8*eta**2*u**2/(denominator+1)
    homodyne = 4*eta**2*u**2/denominator
    qfi = independent_qfi(point)
    schur_n = qfi[0,0]-qfi[0,1]**2/qfi[1,1]
    schur_both = qfi[0,0]-qfi[0,1:]@np.linalg.solve(qfi[1:,1:],qfi[1:,0])
    np.testing.assert_allclose(schur_n,predicted,rtol=1e-9)
    np.testing.assert_allclose(schur_both,0,atol=1e-12)
    seed_info = qfi[1,1]-qfi[0,1]**2/qfi[0,0]
    np.testing.assert_allclose(seed_info,8*eta**2/(denominator-1),rtol=1e-9)
    assert 0.5 < homodyne/predicted <= 1
    hom_matrix = homodyne_fisher(point)
    np.testing.assert_allclose(hom_matrix[0,0]-hom_matrix[0,1]**2/hom_matrix[1,1],
                               homodyne,rtol=1e-9)

    # Reconstruct the second, physically distinct triple with exactly the same covariance.
    r2 = r+0.01
    eta2 = 1-a+c/np.tanh(2*r2)
    n2 = (c/(eta2*np.sinh(2*r2))-1)/2
    assert n2>0 and 0<eta2<1
    np.testing.assert_allclose(covariance(r2,n2,eta2),covariance(r,n,eta),atol=2e-15)

    # Explicit scalar efficient estimator evaluated through its thermal quadrature moments.
    q = eta*u+h*np.cosh(2*r)
    coef_x = q/(2*eta*u*lam)
    coef_t = -h*np.sinh(2*r)/(2*eta*u*lam)
    variance = (coef_x**2*(lam**2+1)+coef_t**2*(lam**2-1))/2
    np.testing.assert_allclose(variance,1/predicted,atol=1e-14)
    print(f'r={r:g} n={n:g} eta={eta:g}  QFI(r|n)={schur_n:.9f}  '
          f'homodyne={homodyne:.9f}  QFI(r|n,eta)={schur_both:.2g}')


def check_asymmetric_stimulation():
    """Different injected populations and detection efficiencies, with a stable count background."""
    r = 0.53
    detector_efficiency = np.array([0.61,0.83])
    detector_background = np.array([0.19,0.07])
    reference = np.array([0.31,0.16])
    stim_a, stim_b = 0.47,0.72

    def measured(occupations):
        # Propagate the full quadrature covariance, then convert each output variance to counts.
        source = np.diag(np.repeat(2*occupations+1,2))
        squeeze = np.cosh(r)*np.eye(4)+np.sinh(r)*SQUEEZE
        diagonal = np.diag(squeeze@source@squeeze.T)
        return detector_background + detector_efficiency*(diagonal[::2]-1)/2

    baseline = measured(reference)
    changed_a = measured(reference+np.array([stim_a,0]))-baseline
    changed_b = measured(reference+np.array([0,stim_b]))-baseline
    ratio = changed_a[1]*changed_b[0]/(changed_a[0]*changed_b[1])
    inferred = np.arctanh(ratio**0.25)
    np.testing.assert_allclose(inferred,r,atol=1e-14)
    print(f'asymmetric stimulation: double ratio={ratio:.10f}, inferred r={inferred:.10f}')


if __name__=='__main__':
    for parameters in [(0.35,0.2,0.7),(0.65,0.15,0.6),(0.5,0.5,0.8)]:
        check(np.array(parameters))
    check_asymmetric_stimulation()
