module

public import Toric.FullBook.LineQuotients

/-! # The universal quotient on the original sheaf projectivization -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ProjectiveUniversalQuotients

variable {X : Scheme} {b : X ⟶ Spec (CommRingCat.of ℂ)} {E : X.Modules} {n : ℕ}

/-- [source] Stacks constructions [locator] definition-projective-bundle and the universal quotient discussion following it; CLS (7.0.3).
[relation] the ORIGINAL projective bundle carries an invertible quotient of pi-star E representing all such quotient pairs.
[status] structure definition [scope] the scheme and projection are those of P; existence of this enhancement is a separate unproved statement. -/
structure Data (P : SheafProjectivization.Data X b E n) where
  universal : LineQuotients.Data E P.projectiveBundle.projection
  represents : ∀ (S : Scheme) (f : S ⟶ X) (q : LineQuotients.Data E f),
    ∃! u : Over.mk f ⟶ Over.mk P.projectiveBundle.projection,
      LineQuotients.Realizes E q universal u.left u.w

/-- [source] Stacks constructions [locator] the projective-bundle universal property; CLS section 7.0 dual convention.
[relation] the original projectivization admits its universal quotient with the complete morphism-level universal property.
[status] statement; unproved [scope] this does not install representability as an axiom or typeclass. -/
def existenceStatement (P : SheafProjectivization.Data X b E n) : Prop := Nonempty (Data P)

/-- [source] Stacks constructions [locator] the morphism phi_(L,psi) classifying a line quotient.
[relation] the uniquely specified over-X morphism is selected from the exact universal property.
[status] construction conditional on supplied representability [scope] its target is the original scheme, and its value depends on the original quotient arrow. -/
def classify {P : SheafProjectivization.Data X b E n} (U : Data P)
    {S : Scheme} {f : S ⟶ X} (q : LineQuotients.Data E f) :
    Over.mk f ⟶ Over.mk P.projectiveBundle.projection :=
  Classical.choose (U.represents S f q)

/-- [source] Stacks constructions [locator] quotient recovered by pullback of the universal surjection.
[relation] the constructed classifying morphism pulls back the specified universal quotient to the original pair.
[status] proved [scope] follows from the supplied universal property, whose existence remains unproved. -/
theorem classify_realizes {P : SheafProjectivization.Data X b E n} (U : Data P)
    {S : Scheme} {f : S ⟶ X} (q : LineQuotients.Data E f) :
    LineQuotients.Realizes E q U.universal (classify U q).left (classify U q).w :=
  (Classical.choose_spec (U.represents S f q)).1

/-- [source] Stacks constructions [locator] inverse bijection in the projective-bundle universal property.
[relation] every over-X map inducing the same quotient equals the constructed classifying morphism.
[status] proved [scope] uniqueness is for actual scheme morphisms over the base. -/
theorem classify_unique {P : SheafProjectivization.Data X b E n} (U : Data P)
    {S : Scheme} {f : S ⟶ X} (q : LineQuotients.Data E f)
    (u : Over.mk f ⟶ Over.mk P.projectiveBundle.projection)
    (h : LineQuotients.Realizes E q U.universal u.left u.w) : u = classify U q :=
  (Classical.choose_spec (U.represents S f q)).2 u h

end Toric.FullBook.ProjectiveUniversalQuotients
