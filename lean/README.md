<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator checked the Lean statements.**

Lean proves Theorems 1.1, 1.3 and 1.4 and Corollary 1.2 in dimensions two and three using only its three standard axioms. The comparison covers these four results. The full generality of Proposition 4.1 is outside this formalization.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked the proofs of the four results. | Passed |
| nanoda | An independent checker verified the exported proof terms. | Passed |
| Comparator | The proved theorems match the four statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-repulsion-phase-separation-hubbard-model/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Light Doping Splits the Hubbard Model at Every Fixed Strong Repulsion U into Two Phases, up to Energies Smaller than Every Power of 1/U

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model).

| Result | Proof in the FixedU namespace | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | energy | For d = 2, 3 and 0 < ν < 1, for all sufficiently large U depending on d and ν, one slope m approximates the limiting Hubbard excess per site, (E_h − E_0 + 2dh)/N with uncentered energies, by mδ with error at most exp(−U^(1/12)) on 0 ≤ δ ≤ (1−ν)ρ_* J^(d/(d+2)), with J = 4/U. The scaled slope mR² tends to κ as U grows. |
| Corollary 1.2 | sharp_interval | For d = 2, 3 the Hubbard excess per site, (E_h − E_0 + 2dh)/N with uncentered energies, has a limit e_U(δ) for 0 ≤ δ ≤ 1 at sufficiently large U. For each c > ρ_* there is b > 0 such that at all sufficiently large U depending on d and c, for every slope m the absolute difference between e_U(δ) and mδ is at least b J somewhere in 0 ≤ δ ≤ c R^(−d). |
| Theorem 1.3 | spatial_separation | For d = 2, 3 and 0 < ν, ε < 1, choose ℓ₀ > 0 and take U sufficiently large depending on d, ν and ε. For each ℓ₀ ≤ t ≤ exp(U^(1/12)) choose ℓ in [t, 2t] with positive integral side q = ℓR. On every sufficiently large even torus with q ≤ L and 0 ≤ h ≤ N satisfying h/N ≤ (1−ν)ρ_* J^(d/(d+2)), each ground state and each nonempty disjoint family of q-cubes covering at least 1−ε of the sites admit a common translation. The expected fraction with signed missing charge in [ερ_* ℓ^d, (1−ν)ρ_* ℓ^d] is then at most ε. |
| Theorem 1.4 | stable_affinity | For d = 2, 3, 0 < ν < 1 and C₀ ≥ 0, choose positive exchange and tail thresholds before the potential. For every sufficiently small positive J and every admissible perturbation satisfying (Z1)–(Z3) with that tail bound, the projected excess per site, (F_h − F_0 + 2dh)/N including the perturbation in both energies, has a thermodynamic limit and is exactly linear on 0 ≤ δ ≤ (1−ν)ρ_* J^(d/(d+2)). |

The hopping amplitude and lattice spacing are one. For N = L^d sites and h holes the hole density is h/N. The undoped exchange density a is the limiting maximal sum of nearest-neighbor singlet projections per site, counting each bond once. Write A for the volume of the Euclidean unit ball divided by (2π)^d. Then κ = ((1+d/2)a/A)^(2/(d+2)) and ρ_* = A κ^(d/2).

Here J = 4/U for the Hubbard model, R = J^(−1/(d+2)), and N is the number of sites. The projected model uses a fixed exchange J. For (Z1)–(Z3) the interaction conserves local charge and is translation covariant, with Hermitian terms on connected supports of size at most r ≤ √R. The short part acts on at most three sites, has norm at most C₀J and vanishes on local states without holes. At each site the sum over the supports containing it of the corresponding tail norm times the fourth power of the support size is at most εJ for ε below the selected threshold. The definitions and correspondence are in the [guide](WHAT_TO_READ.md).

The Hubbard excess energy error per site is smaller than every power of 1/U. Exact affinity applies to the projected model. The spatial conclusion controls the expected fraction of cubes. It gives no connectedness or shape conclusion. The proof uses even tori, the Hamiltonians in HubbardFerro/Model.lean and the finite range perturbations of FixedU/Potential.lean. The zero perturbation and the perturbation obtained from the Hubbard rotation are included.

The four comparisons cover the three theorems and one corollary of Section 1 in dimensions two and three. The physical energy is defined using the Fock-space Hamiltonians, with one electron per site at half filling. [AllDimensions.lean](FixedU/AllDimensions.lean) and [Main.lean](FixedU/Main.lean) contain the proofs. The intermediate leaf hypothesis of the reductions in Main.lean is proved in AllDimensions.lean. The rotation is constructed directly. No literature theorem, computer output or step from the paper is left as an assumption in the four comparisons.

The proof uses joining estimates for the grids and states of the contour argument. The full generality of Proposition 4.1, including arbitrary auxiliary records, is outside the verified scope. The comparison does not include every intermediate result or the discussion of the volume fractions at half the critical density.

## How to verify

Install Lean using elan. This is a large build. We suggest 32 GiB of available memory and four Lean workers as a starting point. On smaller machines reduce the worker count. Actual memory use depends on the build and checker. From the lean directory in a checkout, with network access to retrieve the pinned dependencies, run

```sh
LEAN_NUM_THREADS=4 ./scripts/check.sh
```

This checks the hashes, builds the proof, prints the axioms and runs the standard comparator against the independent statements. A successful run ends with `All four comparisons passed.` Only the comparison problems in RegistryChallenge.lean have open proof bodies. See the [guide](WHAT_TO_READ.md) and [claim map](CLAIM_MAP.tsv).

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation. Earlier Apache-2.0 grants remain in force as detailed in [NOTICE](../NOTICE) and [LICENSE](../LICENSE).
