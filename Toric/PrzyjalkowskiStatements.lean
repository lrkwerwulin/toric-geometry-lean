module
public import Toric.PrzyjalkowskiPeriodStatements
public import Toric.PrzyjalkowskiNewtonStatements
public import Toric.PrzyjalkowskiAnalyticPeriodStatements
public import Toric.PrzyjalkowskiPicardFuchsStatements
public import Toric.PrzyjalkowskiExampleStatements

/-!
# Przyjalkowski: source-traceable statement checkpoint

This entry collects the 2026-11-28 continuation of the existing Toric project.
It covers concrete algebraic, convex, analytic, and scalar differential-equation
objects needed for arXiv:1809.09230v2, Sections 2.2--3, plus explicit Laurent
examples. All `...Statement` declarations are target proposition definitions.
They are not proofs and are not axioms asserting their truth.

The regularized Gromov--Witten I-series, the full three conditions of Definition
3.5, log Calabi--Yau compactifications, and geometric Gauss--Manin comparisons
remain open dependency work. See docs/PRZYJALKOWSKI-20261128/README.md and the
declaration-level source and kernel-dependency records in that directory.
-/
