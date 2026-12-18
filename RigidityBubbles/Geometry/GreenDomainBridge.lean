module

public import RigidityBubbles.Geometry.Rectifiable
public import RigidityBubbles.Topology.JordanSeparation
public import RigidityBubbles.Geometry.Green.Curve.Jordan.Interior
public import RigidityBubbles.Geometry.FilledClosure
public import Mathlib.Topology.UniformSpace.Equiv
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Transport of a model boundary into Green's Euclidean plane. -/

@[expose] public section

noncomputable section

open Set Metric

namespace RigidityBubbles

/-- The coordinate homeomorphism from the complex plane to Green's plane. -/
def greenPlaneHomeomorph : ℂ ≃ₜ Green.Point :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    ((UniformEquiv.finTwoArrow ℝ).symm.toHomeomorph.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph)

/-- The transported unit-speed curve on the real line. -/
def JordanInterior.greenCurve (D : JordanInterior) : ℝ → Green.Point :=
  greenPlaneHomeomorph ∘ D.curve

/-- The transported parametrization restricted to one closed period. -/
def JordanInterior.greenPeriod (D : JordanInterior) : Set.Icc (0 : ℝ) D.length → Green.Point :=
  D.greenCurve ∘ Subtype.val

/-- The transported parametrization is continuous. -/
theorem JordanInterior.greenCurve_continuous (D : JordanInterior) : Continuous D.greenCurve :=
  greenPlaneHomeomorph.continuous.comp D.curve_C1.continuous

/-- The transported curve retains the C¹ regularity of the original curve. -/
theorem JordanInterior.greenCurve_C1 (D : JordanInterior) : ContDiff ℝ 1 D.greenCurve := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · have h := Complex.reCLM.contDiff.comp D.curve_C1
    simpa [JordanInterior.greenCurve, greenPlaneHomeomorph,
      UniformEquiv.toHomeomorph_apply, ← UniformEquiv.coe_symm_toEquiv,
      UniformEquiv.finTwoArrow, finTwoArrowEquiv_symm_apply, Function.comp_def] using h
  · have h := Complex.imCLM.contDiff.comp D.curve_C1
    simpa [JordanInterior.greenCurve, greenPlaneHomeomorph,
      UniformEquiv.toHomeomorph_apply, ← UniformEquiv.coe_symm_toEquiv,
      UniformEquiv.finTwoArrow, finTwoArrowEquiv_symm_apply, Function.comp_def] using h

/-- The transported curve closes at the ends of a period. -/
theorem JordanInterior.greenCurve_period (D : JordanInterior) :
    D.greenCurve D.length = D.greenCurve 0 := by
  simpa [JordanInterior.greenCurve] using congrArg greenPlaneHomeomorph (D.periodic 0)

/-- The transported curve is injective on the half-open period. -/
theorem JordanInterior.greenCurve_injOn (D : JordanInterior) :
    Set.InjOn D.greenCurve (Set.Ico 0 D.length) := by
  intro s hs t ht h
  apply D.simple s hs t ht
  exact greenPlaneHomeomorph.injective h

/-- The closed-period parametrization has the transported frontier as its range. -/
theorem JordanInterior.greenPeriod_range (D : JordanInterior) :
    Set.range D.greenPeriod = greenPlaneHomeomorph '' frontier D.interior := by
  have hp : Function.Periodic D.curve D.length := D.periodic
  have hr : D.curve '' Icc (0 : ℝ) D.length = Set.range D.curve := by
    simpa using hp.image_Icc D.length_pos 0
  rw [D.boundary_eq, ← hr]
  ext x
  simp only [JordanInterior.greenPeriod, JordanInterior.greenCurve, Function.comp_apply,
    Set.mem_range, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨D.curve t, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

/-- The closed-period path is continuous and has equal endpoints. -/
theorem JordanInterior.greenPeriod_closed (D : JordanInterior) :
    Continuous D.greenPeriod ∧
      D.greenPeriod ⟨0, le_rfl, D.length_pos.le⟩ =
        D.greenPeriod ⟨D.length, D.length_pos.le, le_rfl⟩ := by
  constructor
  · exact D.greenCurve_continuous.comp continuous_subtype_val
  · exact D.greenCurve_period.symm

/-- The closed-period path is injective away from the final endpoint. -/
theorem JordanInterior.greenPeriod_injOn (D : JordanInterior) :
    Set.InjOn D.greenPeriod {t | (t : ℝ) < D.length} := by
  intro s hs t ht heq
  apply Subtype.ext
  apply D.greenCurve_injOn ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩
  exact heq

/-- The Green boundary is a Jordan curve. -/
theorem JordanInterior.greenBoundary_isJordan (D : JordanInterior) :
    Green.IsJordanCurve (greenPlaneHomeomorph '' frontier D.interior) := by
  obtain ⟨γ, hγ, hp, hi, hr⟩ := D.frontier_rectifiable.1
  obtain ⟨f, hf, hfi, hfr⟩ := periodic_circle_parametrization hγ hp hi
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)
  refine ⟨greenPlaneHomeomorph ∘ f ∘ e.symm, ?_, ?_, ?_⟩
  · exact greenPlaneHomeomorph.continuous.comp (hf.comp e.symm.continuous)
  · exact greenPlaneHomeomorph.injective.comp (hfi.comp e.symm.injective)
  · rw [Set.range_comp, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ,
      hfr, hr]

/-- A bounded connected open set with a Jordan frontier is its bounded side. -/
theorem Green.bounded_open_eq_jordanInterior {A : Set Green.Point}
    (hA : IsOpen A) (hconn : IsConnected A) (hbound : Bornology.IsBounded A)
    (hJordan : Green.IsJordanCurve (frontier A)) :
    A = Green.jordanInterior (frontier A) := by
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hUb, hVb, hdis, hcover,
    _, _, hUcomp, hVcomp⟩ := Green.jordan_separation hJordan
  have hcover' : U ∪ V = A ∪ (closure A)ᶜ := by
    simpa [compl_frontier_eq_union_interior, interior_compl, hA.interior_eq] using hcover
  have hdis' : Disjoint A (closure A)ᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy (subset_closure hx)
  have hAside : A ⊆ U ∨ A ⊆ V := by
    apply IsPreconnected.subset_or_subset hUo hVo hdis ?_ hconn.isPreconnected
    rw [hcover']
    exact Set.subset_union_left
  have heq (X : Set Green.Point) (hX : IsConnected X) (hAX : A ⊆ X)
      (hXcover : X ⊆ A ∪ (closure A)ᶜ) : X = A := by
    have hside := IsPreconnected.subset_or_subset hA isClosed_closure.isOpen_compl
      hdis' hXcover hX.isPreconnected
    have hXA : X ⊆ A := by
      rcases hside with h | h
      · exact h
      · obtain ⟨x, hx⟩ := hconn.nonempty
        exact False.elim ((h (hAX hx)) (subset_closure hx))
    exact Set.Subset.antisymm hXA hAX
  have hAeqU : A = U := by
    rcases hAside with hAU | hAV
    · symm
      apply heq U hUc hAU
      rw [← hcover']
      exact Set.subset_union_left
    · have hVA : V = A := by
        apply heq V hVc hAV
        rw [← hcover']
        exact Set.subset_union_right
      exfalso
      apply hVb
      rw [hVA]
      exact hbound
  have hJ : Green.jordanInterior (frontier A) = U := by
    ext x
    simp only [Green.jordanInterior, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hb⟩
      rcases hcover.symm.subset hx with hu | hv
      · exact hu
      · rw [hVcomp x hv] at hb
        exact False.elim (hVb hb)
    · intro hx
      refine ⟨?_, ?_⟩
      · have h : x ∈ (frontier A)ᶜ := hcover ▸ Set.mem_union_left V hx
        exact h
      · rw [hUcomp x hx]
        exact hUb
  exact hAeqU.trans hJ.symm

/-- The transported model interior is Green's bounded Jordan component. -/
theorem JordanInterior.greenInterior_eq (D : JordanInterior) :
    greenPlaneHomeomorph '' D.interior =
      Green.jordanInterior (greenPlaneHomeomorph '' frontier D.interior) := by
  let A : Set Green.Point := greenPlaneHomeomorph '' D.interior
  have ho : IsOpen A := greenPlaneHomeomorph.isOpenMap _ D.interior_open
  have hc : IsConnected A := D.interior_connected.image _ greenPlaneHomeomorph.continuous.continuousOn
  have hb0 : Bornology.IsBounded D.interior := isBounded_iff_forall_norm_le.mpr D.interior_bounded
  have hb : Bornology.IsBounded A := by
    have hk := hb0.isCompact_closure.image greenPlaneHomeomorph.continuous
    exact hk.isBounded.subset (Set.image_mono subset_closure)
  have hf : frontier A = greenPlaneHomeomorph '' frontier D.interior := by
    exact greenPlaneHomeomorph.image_frontier D.interior |>.symm
  have hj : Green.IsJordanCurve (frontier A) := by
    rw [hf]
    exact D.greenBoundary_isJordan
  have h := Green.bounded_open_eq_jordanInterior ho hc hb hj
  simpa only [hf] using h

end RigidityBubbles

#print axioms RigidityBubbles.JordanInterior.greenCurve_C1
#print axioms RigidityBubbles.JordanInterior.greenBoundary_isJordan
#print axioms RigidityBubbles.JordanInterior.greenInterior_eq
