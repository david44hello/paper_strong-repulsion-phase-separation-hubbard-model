# Visscher's (1974) Phase Separation Holds in the Lightly Doped Hubbard Model, up to Energies Smaller than Every Power of 1/U

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/NJZLV.TZQDW  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25770255  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25595529  
**Hexagon Math:** https://hexagonmath.org/2612.10756

## Abstract

Visscher argued in 1974 that the lightly doped Hubbard model at large repulsion U separates into an undoped phase and one rich in holes. At fixed U this was known only if one kind of electrons moves much more slowly than the other, or not at all. We prove it for every fixed large U with equal hopping amplitudes, on the square and simple cubic lattices, up to a very small error: on an interval of hole densities that starts at zero and has the optimal length to leading order, the ground state energy per site is affine up to an error of at most exp(-U^(1/12)). At these densities nearly all cubes of a ground state, on suitable scales up to exp(U^(1/12)), are almost undoped or have at least nearly the density of the second phase. The main step is a stability theorem for the t-J model at small fixed exchange, where Emery, Kivelson and Lin proposed phase separation in 1990 and we proved it in two companion papers: at light doping its energy remains exactly affine under all translation-invariant perturbations of finite range that conserve the number of holes, are small compared with the exchange away from the holes, and at most of its order next to them. A quasi-local unitary of Abanin, De Roeck, Ho and Huveneers brings the Hubbard model into this class, up to a very small remainder.

## Lean 4 Verification

Theorem numbers in version 3 match version 2 (Theorems 1.1, 1.3, 1.4 and Corollary 1.2 are unchanged).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-repulsion-phase-separation-hubbard-model/

## Contents

- `paper/strong_repulsion_hubbard_model_v3.pdf`: the paper (v3, 23 pages).
- `paper/strong_repulsion_hubbard_model_v3.tex`: its LaTeX source.
- `paper/fig1_energy_and_cubes.pdf, paper/fig2_perturbation_map.pdf, paper/fig3_counting.pdf, paper/fig4_contour.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `third_party/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (2196 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 11:44:27 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (pending block confirmation)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 10:15:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981427** (`2026-12-24 10:51:36 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 13:45:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982008** (`2026-12-28 13:55:59 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:50:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982221** (`2026-12-29 23:16:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
