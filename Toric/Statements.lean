module
public import Toric.ConeFaceStatements
public import Toric.NormalityStatements
public import Toric.FanoMirrorStatements
public import Toric.LatticeTorusStatements
public import Toric.PolytopeSupportStatements
public import Toric.ConeMorphismStatements
public import Toric.FanSchemeStatements
public import Toric.OrbitConeStatements
public import Toric.DivisorialModuleStatements
public import Toric.PrincipalDivisorStatements
public import Toric.CartierDivisorStatements
public import Toric.CartierPresentationStatements
public import Toric.CartierWeilStatements
public import Toric.ToricBoundaryStatements
public import Toric.CartierSheafStatements
public import Toric.DivisorClassStatements
public import Toric.ToricClassStatements
public import Toric.DifferentialStatements
public import Toric.ToricCartierStatements
public import Toric.SemiFlatTorusStatements
public import Toric.SmoothChartDifferentialStatements
public import Toric.ToricSheafComparisonStatements
public import Toric.ProjectiveLineGeometryStatements
public import Toric.ProjectiveLineFibrationStatements
public import Toric.ProjectiveLineSYZStatements
public import Toric.ProjectiveLineSymplecticStatements
public import Toric.GlobalDifferentialStatements
public import Toric.DualLatticeBundleStatements
public import Toric.ToricSheafComparisonProofs
public import Toric.ProjectiveLineLGAlgebraStatements
public import Toric.ProjectiveLineLGPresentationStatements
public import Toric.ProjectiveLineSymplecticProofs
public import Toric.ProjectiveLineFibrationProofs
public import Toric.ProjectiveLineCompactificationProofs
public import Toric.CanonicalBoundaryStatements
public import Toric.ProjectiveLineLGDifferentialStatements
public import Toric.CartierAmplenessStatements
public import Toric.FanoPairStatements
public import Toric.ProjectiveLineSchemeCoverProofs
public import Toric.ProjectiveLineMorseProofs
public import Toric.ProjectiveLineLGDifferentialProofs

/-!
# Toric statement targets with declaration-level sources

This entry collects the statement-first extension of the existing Toric library.
Every explicit mathematical declaration has adjacent source, locator, relation,
status and scope metadata. The complete registry is docs/STATEMENT-SOURCES.json;
docs/BIBLIOGRAPHY.json fixes primary references, versions, errata and commits.

Names ending in Statement define target propositions; independent theorems may prove them.
Actual constructions and proved supporting laws are identified separately.
The full entry must compile without sorryAx or newly declared axioms.
-/
