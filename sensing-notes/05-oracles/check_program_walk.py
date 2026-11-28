"""Compare finite-horizon injection paths with the finite-grid gate formulas."""

from math import comb, sqrt


def enumerate_program_walk(grid, visibility, limit=15000):
    mass = {0: 1.0}
    stopped = discounted = first_moment = 0.0
    for step in range(1, limit + 1):
        next_mass = {}
        for position, weight in mass.items():
            for direction in (-1, 1):
                after = (position + direction) % grid
                half = weight / 2
                if after == 1:
                    stopped += half
                    first_moment += step * half
                    discounted += half * visibility**step
                else:
                    next_mass[after] = next_mass.get(after, 0.0) + half
        mass = next_mass
        if sum(mass.values()) < 1e-14:
            break
    return stopped, first_moment, discounted


def infinite_line_by_deadline(deadline):
    mass = {0: 1}
    for _ in range(deadline):
        next_mass = {}
        for position, paths in mass.items():
            for delta in (-1, 1):
                after = position + delta
                if after < 1:
                    next_mass[after] = next_mass.get(after, 0) + paths
        mass = next_mass
    return sum(mass.values())


def main():
    for grid in [2, 3, 4, 8, 12]:
        for visibility in [.5, .9, .98]:
            stopped, mean, discounted = enumerate_program_walk(grid, visibility)
            root = visibility / (1 + sqrt(1 - visibility**2))
            formula = (root + root**(grid-1)) / (1 + root**grid)
            assert abs(stopped - 1) < 2e-13
            assert abs(mean - (grid-1)) < 1e-9
            assert abs(discounted - formula) < 1e-12
            if (grid, visibility) == (8, .98):
                print(f"q=8: E[T]={mean:.9f}, raw at 70%={mean/.7:.9f}, visibility={formula:.9f}")
    for count in range(1, 41):
        assert infinite_line_by_deadline(count) == comb(count, count//2)
    print("Finite-grid recurrences and continuum deadline counts passed.")


if __name__ == "__main__":
    main()
