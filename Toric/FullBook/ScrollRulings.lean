module

public import Toric.FullBook.ScrollBundles
public import Toric.FullBook.ProjectiveLinearSpans
public import Toric.FullBook.VeryAmple

/-! # Rational normal curves and the actual projective-plane fibers of a scroll -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

namespace Toric.FullBook.ScrollRulings

variable (r : ℕ) (d : Fin (r + 1) → ℕ) (B : ScrollBundles.Realization r d)

/-- [source] CLS2011 [locator] the hyperplane line bundle of the scroll embedding, Exercise 7.3.7(c).
[relation] pull back the actual O(1) sheaf along the specified embedding.
[status] construction [scope] its complete global sections will determine the same embedding. -/
def embeddingSheaf (m : ℕ) (H : ProjectiveLineBundles.Realization m 1)
    (f : ScrollBundles.space r d ⟶ ProjectiveGeometry.projectiveSpace ℂ m) : (ScrollBundles.space r d).Modules :=
  (Scheme.Modules.pullback f).obj H.sections.moduleSheaf

/-- [source] CLS2011 [locator] the projective embedding and n rational curves in Exercise 7.3.7(c)--(e).
[relation] an actual closed scroll embedding, its degree-d_i section curves, and its scheme fibers as the precise projective linear spans of their points.
[status] structure definition [scope] fibers use genuine scheme pullbacks; linear spans use all degree-one homogeneous equations, including nonclosed ambient points. -/
structure Realization where
  dimension : ℕ
  coordinate_count : dimension + 1 = ∑ i, (d i + 1)
  hyperplane : ProjectiveLineBundles.Realization dimension 1
  embedding : ScrollBundles.space r d ⟶ ProjectiveGeometry.projectiveSpace ℂ dimension
  closed : IsClosedImmersion embedding
  over : embedding ≫ ProjectiveGeometry.projectiveProjection ℂ dimension = ScrollBundles.structureMap r d
  complete_system :
    ∃ (e : Module.Basis (Fin (dimension + 1)) ℂ
        (LineBundleSections.GlobalSections (ScrollBundles.space r d) (ScrollBundles.structureMap r d)
          (embeddingSheaf r d dimension hyperplane embedding)))
      (L : LinearSystemMaps.LocalData (ScrollBundles.space r d)
        (embeddingSheaf r d dimension hyperplane embedding)
        (VeryAmple.completeBasisSections (ScrollBundles.space r d) (ScrollBundles.structureMap r d)
          (embeddingSheaf r d dimension hyperplane embedding) e)),
      LinearSystemMaps.HasNoBasepoint (ScrollBundles.space r d)
        (embeddingSheaf r d dimension hyperplane embedding)
        (VeryAmple.completeBasisSections (ScrollBundles.space r d) (ScrollBundles.structureMap r d)
          (embeddingSheaf r d dimension hyperplane embedding) e) ∧
      ∀ i, (L.opens i).ι ≫ embedding =
        LinearSystemMaps.localMap (ScrollBundles.space r d) (ScrollBundles.structureMap r d)
          (embeddingSheaf r d dimension hyperplane embedding)
          (VeryAmple.completeBasisSections (ScrollBundles.space r d) (ScrollBundles.structureMap r d)
            (embeddingSheaf r d dimension hyperplane embedding) e) L i
  sections : Fin (r + 1) → (ProjectiveLineBundleData.Base 1 ⟶ ScrollBundles.space r d)
  section_over : ∀ i, sections i ≫ ScrollBundles.projection r d B = 𝟙 _
  curves_closed : ∀ i, IsClosedImmersion (sections i ≫ embedding)
  curve_degree : ∀ i,
    Nonempty ((Scheme.Modules.pullback (sections i ≫ embedding)).obj hyperplane.sections.moduleSheaf ≅
      (B.twists i).sections.moduleSheaf)
  fiber_plane : ∀ (p : Spec (CommRingCat.of ℂ) ⟶ ProjectiveLineBundleData.Base 1)
    (_hp : p ≫ ProjectiveGeometry.projectiveProjection ℂ 1 = 𝟙 _),
    ∃ e : pullback (ScrollBundles.projection r d B) p ≅ ProjectiveGeometry.projectiveSpace ℂ r,
      e.hom ≫ ProjectiveGeometry.projectiveProjection ℂ r = pullback.snd _ _ ∧
      Set.range (pullback.fst (ScrollBundles.projection r d B) p ≫ embedding) =
        ProjectiveLinearSpans.span dimension (fun i => p ≫ sections i ≫ embedding)

/-- [source] CLS2011 [locator] Exercise 7.3.7(c),(e).
[relation] the original positive scroll has the closed embedding and ruled projective-fiber description stated above.
[status] statement; unproved [scope] no arbitrary family of abstract planes replaces the actual bundle fibers. -/
def realizationStatement : Prop := ScrollPolytopes.Admissible r d → Nonempty (Realization r d B)

/-- [source] CLS2011 [locator] comparison with the two-block formula of Example 2.3.16, Exercise 7.3.7(d).
[relation] the general ruled vector for two degrees is the original two-block vector after one fixed coordinate reindexing.
[status] statement; unproved [scope] the same reindexing works for every base parameter and every fiber vector. -/
def twoBlockStatement (a b : ℕ) : Prop :=
  ∃ e : Fin (ScrollPolytopes.coordinateCount 1 ![a, b]) ≃ Fin ((a + 1) + (b + 1)),
    ∀ (s : ℂ) (lam : Fin 2 → ℂ) (j : Fin (ScrollPolytopes.coordinateCount 1 ![a, b])),
      ScrollPolytopes.rulingVector 1 ![a, b] s lam j =
        Toric.CLS.Chapter02.Scrolls.rulingVector a b s lam (e j)

/-- [source] CLS2011 [locator] the complete geometric assertions of Exercise 7.3.7.
[relation] the original polytope and Proj have the stated geometry, split-bundle realization and ruling by actual projective-space fibers.
[status] statement; unproved [scope] n=r+1 is always positive; all requested geometric witnesses are conclusions. -/
def fullStatement : Prop := ScrollPolytopes.Admissible r d →
  ScrollPolytopes.baseStatement r d ∧ ScrollPolytopes.edgeStatement r d ∧
  ScrollBundles.geometricPropertiesStatement r d ∧
  ((ScrollPolytopes.presentation r d).carrier = ScrollPolytopes.polytope r d) ∧
  Toric.CLS.Chapter02.Polytopes.LatticePolytope (ScrollPolytopes.polytope r d) ∧
  Toric.CLS.Chapter02.Polytopes.FullDimensional (ScrollPolytopes.polytope r d) ∧
  Toric.FullBook.Polyhedra.VeryAmple (ScrollPolytopes.polytope r d) ∧
  ∃ B : ScrollBundles.Realization r d, Nonempty (Realization r d B)

end Toric.FullBook.ScrollRulings
