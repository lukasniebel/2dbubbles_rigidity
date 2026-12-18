module

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
public import RigidityBubbles.Geometry.Green.Analysis.Stieltjes.AbsoluteContinuity

/-!
# Winding source port: Isoperimetric/StieltjesDensity.lean

Ported from kim-em/isoperimetric revision 919aa52aca02625e4525d67d688940261ab5d459, `Isoperimetric/StieltjesDensity.lean` (Git blob `26fde5019339b0a54ac0ef6bc3538aa341107f53`).
Apache-2.0; upstream authors retain attribution. This module supplies upstream
results, not the project JordanInterior orientation bridge.
-/

@[expose] public section

/-!
# Stieltjes density for absolutely continuous coordinates

Identify the interval Stieltjes measure with the almost-everywhere derivative density.
This bridge supports singular original parametrizations by applying only after arclength
normalization.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace RigidityBubbles.Winding

/-- Identify the Stieltjes density of an absolutely continuous coordinate using
its almost-everywhere derivative. No everywhere-differentiability hypothesis is needed. -/
theorem hasIntervalStieltjesDensity_of_absolutelyContinuous {a b : ℝ} (hab : a ≤ b)
    (F : RigidityBubbles.Green.RightContinuousIntervalBV a b) (φ : ℝ → ℝ)
    (hF : ∀ t : Icc a b, F.toFun t = φ t)
    (hac : AbsolutelyContinuousOnInterval φ a b) :
    RigidityBubbles.Green.HasIntervalStieltjesDensity F (deriv φ) := by
  have hext : EqOn (RigidityBubbles.Green.stieltjesScalarExtension F) φ (Icc a b) := by
    intro t ht
    simp only [RigidityBubbles.Green.stieltjesScalarExtension, dite_eq_left ht]
    exact hF ⟨t, ht⟩
  have hac' : AbsolutelyContinuousOnInterval (RigidityBubbles.Green.stieltjesScalarExtension F) a b :=
    hac.congr (fun t ht ↦ (hext (by simpa only [uIcc_of_le hab] using ht)).symm)
  obtain ⟨ρ, hρ⟩ := (RigidityBubbles.Green.intervalStieltjes_absoluteContinuity a b hab F).1.mp hac'
  have hd := (RigidityBubbles.Green.intervalStieltjes_absoluteContinuity a b hab F).2 ρ hρ
  have heq : ρ =ᵐ[volume.restrict (Icc a b)] deriv φ := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht hto
    have hevent : φ =ᶠ[𝓝 t] RigidityBubbles.Green.stieltjesScalarExtension F := by
      filter_upwards [isOpen_Ioo.mem_nhds hto] with s hs
      exact (hext ⟨hs.1.le, hs.2.le⟩).symm
    exact (ht.congr_of_eventuallyEq hevent).deriv.symm
  refine ⟨hρ.1.congr heq, ?_⟩
  intro E hE
  rw [hρ.2 E hE]
  exact integral_congr_ae (ae_restrict_of_ae heq)

end RigidityBubbles.Winding
