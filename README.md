# Toric Geometry in Lean 4

[中文介绍](README.zh-CN.md) · [Module index](docs/MODULES.md) · [Sources and credits](SOURCES.md)

> [!WARNING]
> **This repository has received no human review.** A successful Lean check alone cannot establish that a formal statement faithfully represents the mathematics in the cited source. Please verify the definitions, assumptions and conclusions independently before relying on them.

**Non-commercial research only. Commercial use is prohibited.** You may use the author's original contributions as raw research material without naming or crediting the author. See the [terms of use](LICENSE.md) and [third-party licenses](SOURCES.md#research-use-and-attribution).

This library develops the mathematics of toric varieties in Lean 4, following David A. Cox, John B. Little and Henry K. Schenck, *Toric Varieties*. The aim is to make the objects, hypotheses and proofs reusable across chapters.

**Work in progress.** The library contains definitions, formal statements and proofs. A definition of the form `def … : Prop` names a proposition. A proof of that proposition is a separate contribution. In particular, the name `FullBook` describes the scope of the entry module and does not imply that every result in the book has been stated or proved.

## Getting started

Install [Elan](https://github.com/leanprover/elan), then use the pinned Lean and Mathlib versions from this checkout.

```sh
git clone https://github.com/lrkwerwulin/toric-geometry-lean.git
cd toric-geometry-lean
lake exe cache get
lake build Toric
```

For a smaller first build, run `lake build +Toric.Saturation`. The project pins Lean `4.36.0-rc2` and [Mathlib at 401d9e6](https://github.com/leanprover-community/mathlib4/tree/401d9e68527fed51af2f621b4464319fb87137be). Use the checked-in manifest to reproduce the dependency versions.

## Find a starting point

| Topic | Entry module |
| --- | --- |
| Semigroups, saturation and lattice points | [Saturation](Toric/Saturation.lean), [Cone](Toric/Cone.lean), [Gordan](Toric/Gordan.lean) |
| Affine toric varieties | [Chapter 1](Toric/CLS/Chapter01.lean) |
| Polytopes, normal fans and projective varieties | [Chapter 2](Toric/CLS/Chapter02.lean) |
| Cones, faces and finite fans | [ConeFaceStatements](Toric/ConeFaceStatements.lean), [FanCombinatorics](Toric/FanCombinatorics.lean) |
| Divisors, sheaves, cohomology and later chapters | [FullBook](Toric/FullBook.lean) |
| Additional projective-space constructions | [StandardProjectiveSpaces](Toric/FullBook/StandardProjectiveSpaces.lean) |

For example, the saturation of an additive submonoid is taken in its specified ambient monoid. The following check displays the statement and its axiom dependencies.

```lean
import Toric.Saturation

#check Toric.saturation_isSaturated
#print axioms Toric.saturation_isSaturated
```

## What the build covers

`import Toric` loads `Toric.FullBook`. Its transitive closure contains 425 local modules including `Toric.FullBook` itself. Each of those source files matched a successful per-module compiler record at publication. That is historical, source-level evidence. The module index separates these files from additional modules, including the [earlier affine entry](Toric/AffineEntry.lean). A clean checkout build and an independent mathematical review are separate checks.

## Contributing

Pick a specific source statement and include its locator, assumptions and target declaration. Check whether an existing theorem already proves it. Keep the statement fixed while developing a proof, document deviations from the source, and build the affected modules. Please include a `#print axioms` check for new headline results. Small pull requests with one mathematical purpose are easiest to review.
