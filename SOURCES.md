# Sources and credits

## Research use and attribution

The repository author permits anyone to use the author's original contributions as raw research material without attribution to the author or disclosure of the author's identity. This permission applies only to material the author has the right to license. Third-party materials retain their own terms, including any required attribution, copyright notices and license texts.

任何人均可将本仓库中作者有权授权的原创内容用作原始研究素材，无需署名或注明作者身份。第三方材料的许可条款仍然有效，包括其中要求保留的署名、版权声明和许可文本。

## Review status

This repository has received no human review. Compiler records, automated checks and review terminology in individual source comments, including [the graded quotient provenance note](Toric/AxiomStacksGradedQuotient.lean), provide no evidence of human review of this repository.

## Mathematics

The principal reference is David A. Cox, John B. Little and Henry K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124, American Mathematical Society, 2011. See [the authors' book page and errata](https://dacox.people.amherst.edu/toric/). Additional mathematical sources are identified in module comments, including [The Stacks Project](https://stacks.math.columbia.edu/). Source locators in comments may refer to research notes, working bibliographies or coverage registers outside this distribution. The textbook, its TeX source and local build archives are not bundled.

## Upstream software and adapted material

- [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) provide the foundations. The toolchain and dependency revisions are pinned in the repository.
- The modules listed below identify material from [AxiomMath/Stacks, revision f56a316](https://github.com/AxiomMath/Stacks/tree/f56a316ddf7a930906d88b78d6f9a2668cffd0cf). The [upstream Apache 2.0 license](references/AxiomMath-Stacks-selected/LICENSE) is included. Original file-level attribution and change notes are preserved.
  - [Graded quotient](Toric/AxiomStacksGradedQuotient.lean) incorporates the graded quotient construction.
  - [External algebra](Toric/FullBook/ExternalAlgebra.lean) adapts depth and Cohen–Macaulay definitions.
  - [Internal Hom](Toric/FullBook/InternalHomCore.lean) adapts the internal Hom construction for presheaves.
  - [Sheaf cohomology](Toric/PrzyjalkowskiSheafCohomologyStatements.lean) and [stable-map families](Toric/PrzyjalkowskiStableMapFamilyStatements.lean) describe their respective adaptations.

The bundled Apache 2.0 license applies to the corresponding upstream material.

## Related Lean developments

[YaelDillies/toric](https://github.com/YaelDillies/toric) also follows Cox, Little and Schenck. [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/main/TauCeti/Geometry/Toric) develops algebraic, analytic and symplectic aspects of toric geometry. [AxiomMath/BondalThomsen](https://github.com/AxiomMath/BondalThomsen) studies exceptional collections on toric Fano varieties. [Formal Frontier](https://github.com/FormalFrontier/toric-ideals) develops toric ideals. These are independent projects. Inclusion here is a pointer for readers and does not imply shared APIs or endorsement.
