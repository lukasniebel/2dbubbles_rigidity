module

public import RigidityBubbles.Branches.Collision
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FunProp

/-! # Local persistence of exterior collisions -/

@[expose] public section

noncomputable section

namespace RigidityBubbles

open Filter Topology

/-- The Crowdy–Wegmann map has nonzero spatial derivative throughout the
closed exterior under the strict small-parameter condition. -/
theorem crowdyWegmann_deriv_ne_zero_of_lt_reciprocal (m : ℕ) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 ≤ b) (hsmall : b < 1 / ((m : ℝ) + 1))
    {z : ℂ} (hz : 1 ≤ ‖z‖) : deriv (crowdyWegmannMap m b) z ≠ 0 := by
  have hmp : 0 < (m : ℝ) + 1 := by positivity
  have hmb : ((m : ℝ) + 1) * b < 1 := by simpa [mul_comm] using (lt_div_iff₀ hmp).mp hsmall
  have hn : 0 ≤ ((m : ℝ) + 1) * b := mul_nonneg hmp.le hb
  have hnorm : ‖((m : ℂ) + 1) * (b : ℂ)‖ = ((m : ℝ) + 1) * b := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hn]
  have hnum : z ^ m - ((m : ℂ) + 1) * b ≠ 0 := by
    intro he
    have heq : z ^ m = ((m : ℂ) + 1) * b := sub_eq_zero.mp he
    have hp : 1 ≤ ‖z ^ m‖ := by
      rw [Complex.norm_pow]
      exact one_le_pow₀ hz
    rw [heq, hnorm] at hp
    linarith
  have hs := branch_small_of_lt_reciprocal m hb hsmall
  have hden := crowdyWegmann_denominator_ne_zero m b hm hb hs z hz
  rw [(crowdyWegmann_hasDerivAt_factor m hm b hb hs hz).deriv]
  exact pow_ne_zero _ (div_ne_zero hnum hden)

/-- A locally invertible triangular map preserves an interior collision under
continuous variation of its target point. -/
theorem interior_collision_of_local_triangular_inverse
    (P : ℂ × ℂ → ℂ) (b z w : ℂ)
    (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    (hF : HasStrictFDerivAt (fun t : ℂ × ℂ => (t.1, P t))
      (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (b, z))
    (ht : ContinuousAt (fun t : ℂ => P (t, w)) b)
    (hz : 1 < ‖z‖) (hne : z ≠ w) (heq : P (b, z) = P (b, w)) :
    ∀ᶠ t in nhds b, ∃ z' : ℂ, 1 < ‖z'‖ ∧ z' ≠ w ∧ P (t, z') = P (t, w) := by
  let F : ℂ × ℂ → ℂ × ℂ := fun t => (t.1, P t)
  let S : Set (ℂ × ℂ) := {t | 1 < ‖t.2‖ ∧ t.2 ≠ w}
  have hS : S ∈ nhds (b, z) := by
    have hopen : IsOpen S :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
        (isOpen_ne.preimage continuous_snd)
    exact hopen.mem_nhds ⟨hz, hne⟩
  have himage : F '' S ∈ nhds (F (b, z)) := by
    rw [← hF.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hS
  have htend : Tendsto (fun t : ℂ => (t, P (t, w))) (nhds b) (nhds (b, P (b, w))) :=
    continuousAt_id.prodMk ht
  have htarget : ∀ᶠ t in nhds b, (t, P (t, w)) ∈ F '' S := by
    apply htend
    simpa [F, heq] using himage
  filter_upwards [htarget] with t ht'
  obtain ⟨u, hu, huEq⟩ := ht'
  have hu1 : u.1 = t := congrArg Prod.fst huEq
  have hu2 : P u = P (t, w) := congrArg Prod.snd huEq
  refine ⟨u.2, hu.1, hu.2, ?_⟩
  simpa [← hu1, Prod.mk.eta] using hu2

/-- The rational Crowdy–Wegmann map with a complex parameter. -/
def crowdyWegmannComplexMap (m : ℕ) (p : ℂ × ℂ) : ℂ :=
  p.2 + (4 * (m : ℂ) * p.1 * p.2) /
    (((m : ℂ) - 1) * (p.2 ^ m + ((m : ℂ) - 1) * p.1))

/-- The complexified map agrees with the original map at real parameters. -/
theorem crowdyWegmannComplexMap_ofReal (m : ℕ) (b : ℝ) (z : ℂ) :
    crowdyWegmannComplexMap m (b, z) = crowdyWegmannMap m b z := rfl

/-- The complexified rational map is analytic wherever its denominator is nonzero. -/
theorem crowdyWegmannComplexMap_analyticAt (m : ℕ) (p : ℂ × ℂ)
    (hden : ((m : ℂ) - 1) * (p.2 ^ m + ((m : ℂ) - 1) * p.1) ≠ 0) :
    AnalyticAt ℂ (crowdyWegmannComplexMap m) p := by
  unfold crowdyWegmannComplexMap
  apply AnalyticAt.add analyticAt_snd
  apply AnalyticAt.div
  · exact ((analyticAt_const.mul analyticAt_fst).mul analyticAt_snd)
  · exact analyticAt_const.mul ((analyticAt_snd.pow m).add
      (analyticAt_const.mul analyticAt_fst))
  · exact hden

/-- An interior collision persists under small real parameter changes. -/
theorem crowdyWegmann_interior_collision_persists_aux (m : ℕ) (hm : 2 ≤ m) {b : ℝ}
    (hb : 0 ≤ b) (hsmall : b < 1 / ((m : ℝ) + 1)) {z w : ℂ}
    (hz : 1 < ‖z‖) (hw : 1 ≤ ‖w‖) (hne : z ≠ w)
    (hzw : crowdyWegmannMap m b z = crowdyWegmannMap m b w) :
    ∀ᶠ b' in 𝓝 b, ∃ z' : ℂ, 1 < ‖z'‖ ∧ z' ≠ w ∧
      crowdyWegmannMap m b' z' = crowdyWegmannMap m b' w := by
  let P := crowdyWegmannComplexMap m
  have hmne : (m : ℂ) - 1 ≠ 0 := by
    have hmreal : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have : ((m : ℝ) - 1) ≠ 0 := by linarith
    exact_mod_cast this
  have hden (x : ℂ) (hx : 1 ≤ ‖x‖) :
      ((m : ℂ) - 1) * (x ^ m + ((m : ℂ) - 1) * (b : ℂ)) ≠ 0 :=
    mul_ne_zero hmne (crowdyWegmann_denominator_ne_zero m b hm hb
      (branch_small_of_lt_reciprocal m hb hsmall) x hx)
  have hP : AnalyticAt ℂ P ((b : ℂ), z) :=
    crowdyWegmannComplexMap_analyticAt m _ (hden z hz.le)
  let D : (ℂ × ℂ) →L[ℂ] ℂ := fderiv ℂ P ((b : ℂ), z)
  let a : ℂ := D (1, 0)
  let d : ℂ := D (0, 1)
  have hslice : HasFDerivAt (fun x : ℂ => ((b : ℂ), x))
      ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) z := by
    exact (hasFDerivAt_const (b : ℂ) z).prodMk (hasFDerivAt_id z)
  have hd : d = deriv (crowdyWegmannMap m b) z := by
    have hc := hP.hasStrictFDerivAt.hasFDerivAt.comp z hslice
    have he := hc.hasDerivAt.deriv
    simpa [P, D, d, Function.comp_def, crowdyWegmannComplexMap_ofReal] using he.symm
  have hdne : d ≠ 0 := by
    rw [hd]
    exact crowdyWegmann_deriv_ne_zero_of_lt_reciprocal m hm hb hsmall hz.le
  let E : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hdne)
  let A : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ a
  let L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearEquiv.refl ℂ ℂ).skewProd E A
  have hDecomp (v : ℂ × ℂ) : D v = v.1 * a + v.2 * d := by
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    simp [a, d, smul_eq_mul]
  have hL : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod D =
      (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [L, E, A, ContinuousLinearEquiv.skewProd_apply,
      ContinuousLinearEquiv.unitsEquivAut_apply, hDecomp, add_comm]
  have hF : HasStrictFDerivAt (fun p : ℂ × ℂ => (p.1, P p))
      (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) ((b : ℂ), z) := by
    rw [← hL]
    exact hasStrictFDerivAt_fst.prodMk hP.hasStrictFDerivAt
  have htarget : ContinuousAt (fun t : ℂ => P (t, w)) (b : ℂ) := by
    have hPw := crowdyWegmannComplexMap_analyticAt m ((b : ℂ), w) (hden w hw)
    have ht : ContinuousAt (fun t : ℂ => (t, w)) (b : ℂ) :=
      continuousAt_id.prodMk continuousAt_const
    change ContinuousAt (crowdyWegmannComplexMap m ∘ (fun t : ℂ => (t, w))) (b : ℂ)
    exact ContinuousAt.comp (f := fun t : ℂ => (t, w)) (x := (b : ℂ))
      hPw.continuousAt ht
  have hcomplex := interior_collision_of_local_triangular_inverse P (b : ℂ) z w L
    hF htarget hz hne (by simpa [P, crowdyWegmannComplexMap_ofReal] using hzw)
  have hreal := Complex.continuous_ofReal.continuousAt.tendsto hcomplex
  filter_upwards [hreal] with b' hb'
  simpa [P, crowdyWegmannComplexMap_ofReal] using hb'

#print axioms interior_collision_of_local_triangular_inverse

#print axioms crowdyWegmann_deriv_ne_zero_of_lt_reciprocal

#print axioms crowdyWegmann_interior_collision_persists_aux

end RigidityBubbles
