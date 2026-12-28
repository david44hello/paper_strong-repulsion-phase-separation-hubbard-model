# Light Doping Splits the Hubbard Model at Every Fixed Strong Repulsion U into Two Phases, up to Energies Smaller than Every Power of 1/U

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/NJZLV.TZQDW  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25595529

## Abstract

We consider the Hubbard model with nearest-neighbor hopping on the square and on the simple cubic lattice, in the thermodynamic limit, at a fixed large repulsion U. The hopping amplitude is one. Emery, Kivelson and Lin argued in 1990 that a lightly doped antiferromagnet separates into a phase without holes and a phase that is rich in holes. We prove this for the Hubbard model up to an energy that is smaller than every power of 1/U. Let e_U(δ) be the energy per site at the hole density δ, minus the one at half filling and minus the lowest kinetic energy -2d of each hole, where d is 2 or 3. There is a constant ρ_*, given explicitly in terms of the ground state energy of the undoped antiferromagnet, such that for every ν > 0 and every fixed U ≥ U_ν we have |e_U(δ) - m_U δ| ≤ exp(-U^(1/12)) for all 0 ≤ δ ≤ (1-ν) ρ_* (4/U)^(d/(d+2)), with one number m_U. In the ground states at these densities the expected fraction of the cubes that are neither almost empty of holes nor have at least nearly the density ρ_* (4/U)^(d/(d+2)) is small, for suitable divisions into cubes, also with sides much larger than every power of U. For the proof we use the quasi-local unitary of Abanin, De Roeck, Ho and Huveneers, which removes the virtual pairs of an empty and a doubly occupied site up to a very small remainder. What is left is the t-J model with a small perturbation that conserves the number of the holes. We show that for every small perturbation of this kind the energy is exactly an affine function of the density on the interval. For the t-J model itself this was proved in two companion papers.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_strong-repulsion-phase-separation-hubbard-model/tree/main/lean

## Contents

- `paper/strong_repulsion_hubbard_model_v2.pdf`: the paper (v2, 14 pages).
- `paper/strong_repulsion_hubbard_model_v2.tex`: its LaTeX source.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
