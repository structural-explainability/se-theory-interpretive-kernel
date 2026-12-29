# Changelog

<!-- markdownlint-disable MD024 -->

All notable changes to this project will be documented in this file.

The format is based on **[Keep a Changelog](https://keepachangelog.com/en/1.1.0/)**
and this project adheres to **[Semantic Versioning](https://semver.org/spec/v2.0.0.html)**.

---

## [Unreleased]

### Changed

- Docs deployment calls one shared workflow in the organization's `.github`
  repository. It uses no caches, so that old files are never published.
- The release procedure links to the one that every theory shares. Releases no
  longer wait for the docs deployment.
- Updated the shared project files with `pup-up`.

---

## [0.2.0] - 2026-12-29

### Added

- Leanguish pages on the documentation site, one for each Lean file,
  updated after every push.
- Introduction and recommended starting points for the Leanguish pages,
  in `reference/leanguish.toml`.

### Changed

- Updated Lean to v4.37.1 in the library and `lint/`, with Batteries v4.37.0
  in `lint/`. Batteries has no v4.37.1 tag.
- The lint driver imports `Batteries.Linter` in place of the deprecated
  `Batteries.Tactic.Lint`, and no longer has a `module` header, which hid
  theorem proofs from the linters. The list of linters is unchanged. One of
  them, `unusedHavesSuffices`, finds nothing at present, because Batteries has
  turned its test off.
- Updated the shared project files with `pup-up`.

---

## [0.1.0] - 2026-12-24

### Added

- Initial Lean 4 formalization of the SE-220 Interpretive Kernel theory.
  Public import: `SE.InterpretiveKernel`. Lean core only; no Mathlib.
- `SE.InterpretiveKernel.Core`: the ordering convention (`Finer R S` is
  `R ⊆ S`; finer is lower) and `EqvClosure`, with minimality and monotonicity.
- `SE.InterpretiveKernel.Kernel`: the interpretation-induced kernel
  `kernelRel` (`K_Q(ρ)`), coherence, and monotonicity in the occurrence
  relation and the probe family.
- `SE.InterpretiveKernel.Lifting`: the generated occurrence regime `liftRel`
  (`L_Q(φ)`) as the least compatible occurrence relation, with minimality,
  uniqueness, and monotonicity.
- `SE.InterpretiveKernel.Adjunction`: the adjunction `L_Q ⊣ K_Q`, unit,
  counit, and the closure identities `L K L = L` and `K L K = K`.
- `SE.InterpretiveKernel.Lattice` and `SE.InterpretiveKernel.Preservation`:
  meets and joins of relations; `K` preserves meets, `L` preserves joins;
  probe-family union duality; the empty probe family.
- `SE.InterpretiveKernel.Generating`: generating-set reduction for the
  generated occurrence regime.
- `SE.InterpretiveKernel.Threshold`: admissible occurrence regimes and the
  interpretive threshold, including extremal regimes and the threshold as the
  meet of all admissible regimes.
- `SE.InterpretiveKernel.Representation`: pairwise interpretive demand, the
  generalized (pseudo-)ultrametric laws, and the representation theorem for
  complete meet homomorphisms on equivalence relations, with uniqueness.
- `SE.InterpretiveKernel.Signature`: bridges to the paper's probe signature
  and fixed probe family.
- `SE.InterpretiveKernel.Witness`: incompatibility witnesses and a bounded
  decision procedure over explicit enumerations.
- `SETest.InterpretiveKernel.Examples` and
  `SETest.InterpretiveKernel.ExamplesPaper`: finite examples and
  counterexamples, including a strict unit and counit, `K` not preserving
  joins, `L` not preserving meets, incomparable thresholds, and the failure of
  the adjunction without `Equivalence ρ`.
- Root drivers `SE.lean` and `SETest.lean`, using the Lean module system.
- `docs/en/index.md`, `DOUBTS.md`, and `DECISIONS.md`.
- Theory reference under `reference/`: `theory-reference.toml`, and registries
  for types, vocabulary, predicates, theorems, and dependencies.
- Standard SE Lean workflows, release script, and development tools.

---

## Notes on versioning and releases

- We use **SemVer**:
  - **MAJOR** - breaking changes
  - **MINOR** - backward-compatible additions
  - **PATCH** - fixes, documentation, tooling
- Versions are driven by git tags.
- Tag `vX.Y.Z` to release.
- During `0.x` development, breaking formal-surface changes
  may occur in a **MINOR** release.

## Release Procedure (Required)

Every theory uses the same steps, so they are kept in one place:
[Release Procedure](https://github.com/structural-explainability/.github/blob/main/CONTRIBUTING.md#release-procedure-maintainers).

## Only As Needed (delete a tag)

```shell
git tag -d vX.Y.Z
git push origin :refs/tags/vX.Y.Z
```

## Links

[Unreleased]: https://github.com/structural-explainability/se-theory-interpretive-kernel/compare/v0.2.0...HEAD
[0.2.0]: https://github.com/structural-explainability/se-theory-interpretive-kernel/releases/tag/v0.2.0
[0.1.0]: https://github.com/structural-explainability/se-theory-interpretive-kernel/releases/tag/v0.1.0
