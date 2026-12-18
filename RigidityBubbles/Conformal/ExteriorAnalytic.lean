module

public import RigidityBubbles.Conformal.Basic
public import RigidityBubbles.Analytic.LocalRoots
public import RigidityBubbles.Conformal.AnalyticInverse
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.Perfect
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! # Analytic normalization and expansion of the exterior map -/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- An injective function on an open complex domain is not locally constant. -/
theorem injOn_sub_analyticOrderAt_ne_top {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hinj : Set.InjOn f U) {x : ℂ} (hx : x ∈ U) :
    analyticOrderAt (fun z => f z - f x) x ≠ ⊤ := by
  intro ht
  have he : ∀ᶠ z in nhds x, f z - f x = 0 := analyticOrderAt_eq_top.mp ht
  obtain ⟨y, ⟨hy, hyU⟩, hyne⟩ :=
    preperfect_iff_nhds.mp hU.preperfect x hx {z | f z - f x = 0} he
  exact hyne (hinj hyU hx (sub_eq_zero.mp hy))

/-- The centered germ of an injective analytic map has a finite-order factorization. -/
theorem injOn_analytic_centered_factor {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hinj : Set.InjOn f U)
    {x : ℂ} (hx : x ∈ U) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q x ∧ q x ≠ 0 ∧
      (fun z => f z - f x) =ᶠ[nhds x]
        fun z => (z - x) ^ analyticOrderNatAt (fun z => f z - f x) x • q z := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := (hf x hx).sub analyticAt_const
  exact ha.analyticOrderAt_ne_top.mp (injOn_sub_analyticOrderAt_ne_top hU hinj hx)

/-- The centered germ of an injective analytic map has positive finite order. -/
theorem injOn_analytic_centered_order_ne_zero {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hinj : Set.InjOn f U)
    {x : ℂ} (hx : x ∈ U) :
    analyticOrderNatAt (fun z => f z - f x) x ≠ 0 := by
  obtain ⟨q, hq, hq0, he⟩ := injOn_analytic_centered_factor hU hf hinj hx
  intro hm
  have hxq := he.self_of_nhds
  apply hq0
  simpa [hm] using hxq.symm

/-- A first-order centered analytic factorization identifies the derivative
with its nonzero factor at the base point. -/
theorem deriv_ne_zero_of_centered_factor_one {f q : ℂ → ℂ} {x : ℂ}
    (hq : AnalyticAt ℂ q x) (hq0 : q x ≠ 0)
    (he : (fun z => f z - f x) =ᶠ[nhds x] fun z => (z - x) * q z) :
    deriv f x ≠ 0 := by
  have hprod : HasDerivAt (fun z => (z - x) * q z) (q x) x := by
    convert ((hasDerivAt_id x).sub_const x).mul hq.differentiableAt.hasDerivAt using 1 <;> simp [Pi.mul_def]
  have hcenter : HasDerivAt (fun z => f z - f x) (q x) x :=
    hprod.congr_of_eventuallyEq he
  have hf : HasDerivAt f (q x) x := by
    simpa using hcenter.add_const (f x)
  rw [hf.deriv]
  exact hq0

/-- A locally invertible analytic coordinate vanishing at `x` produces two
nearby distinct points with equal `n`th powers when `n > 1`. -/
theorem local_coordinate_power_collision {V : Set ℂ} {u : ℂ → ℂ} {x : ℂ}
    (hV : V ∈ nhds x) (hu : AnalyticAt ℂ u x) (hu0 : u x = 0)
    (hdu : deriv u x ≠ 0) {n : ℕ} (hn : 1 < n) :
    ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ u a ^ n = u b ^ n := by
  have hn0 : n ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hζne : ζ ≠ 1 := hζ.ne_one hn
  have hζnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one hn0
  have himg : u '' V ∈ nhds (0 : ℂ) := by
    rw [← hu0, ← hu.hasStrictDerivAt.map_nhds_eq hdu]
    exact Filter.image_mem_map hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp himg
  let w : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hw0 : w ≠ 0 := by
    dsimp [w]
    exact_mod_cast (ne_of_gt (half_pos hδ))
  have hwnorm : ‖w‖ = δ / 2 := by
    simp [w, Complex.norm_real, le_of_lt hδ]
  have hwball : w ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, hwnorm]
    linarith
  have hζwball : ζ * w ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hζnorm, one_mul, hwnorm]
    linarith
  obtain ⟨a, haV, ha⟩ := hball hwball
  obtain ⟨b, hbV, hb⟩ := hball hζwball
  refine ⟨a, haV, b, hbV, ?_, ?_⟩
  · intro hab
    have heq : w = ζ * w := ha.symm.trans ((congrArg u hab).trans hb)
    apply hζne
    apply mul_right_cancel₀ hw0
    simpa using heq.symm
  · rw [ha, hb, mul_pow, hζ.pow_eq_one, one_mul]

/-- An injective holomorphic function on an open set has nonvanishing derivative there. -/
theorem deriv_ne_zero_of_analyticOnNhd_injOn {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hinj : Set.InjOn f U) :
    ∀ z ∈ U, deriv f z ≠ 0 := by
  intro x hx
  let n : ℕ := analyticOrderNatAt (fun z => f z - f x) x
  have hn0 : n ≠ 0 := injOn_analytic_centered_order_ne_zero hU hf hinj hx
  obtain ⟨q, hq, hq0, hfactor⟩ := injOn_analytic_centered_factor hU hf hinj hx
  change (fun z => f z - f x) =ᶠ[nhds x] fun z => (z - x)^n • q z at hfactor
  by_cases hn1 : n = 1
  · apply deriv_ne_zero_of_centered_factor_one hq hq0
    simpa [hn1, smul_eq_mul] using hfactor
  · have hn : 1 < n := by omega
    obtain ⟨r, hr, hr0, hroot⟩ := exists_local_analytic_nth_root hq hq0 hn0
    let u : ℂ → ℂ := fun z => (z - x) * r z
    have hua : AnalyticAt ℂ u x := (analyticAt_id.sub analyticAt_const).mul hr
    have hu0 : u x = 0 := by simp [u]
    have hud : HasDerivAt u (r x) x := by
      convert ((hasDerivAt_id x).sub_const x).mul hr.differentiableAt.hasDerivAt using 1 <;> simp [u, Pi.mul_def]
    have hdu : deriv u x ≠ 0 := by rw [hud.deriv]; exact hr0
    let V : Set ℂ := U ∩ {z | f z - f x = (z - x)^n • q z ∧ r z ^ n = q z}
    have hV : V ∈ nhds x := Filter.inter_mem (hU.mem_nhds hx) (hfactor.and hroot)
    obtain ⟨a, ha, b, hb, hab, hp⟩ := local_coordinate_power_collision hV hua hu0 hdu hn
    have haeq : f a - f x = u a ^ n := by
      have hadata := ha.2
      change f a - f x = (a - x)^n • q a ∧ r a ^ n = q a at hadata
      rw [hadata.1, ← hadata.2]
      simp [u, mul_pow, smul_eq_mul]
    have hbeq : f b - f x = u b ^ n := by
      have hbdata := hb.2
      change f b - f x = (b - x)^n • q b ∧ r b ^ n = q b at hbdata
      rw [hbdata.1, ← hbdata.2]
      simp [u, mul_pow, smul_eq_mul]
    have heq : f a = f b := by
      have hsub : f a - f x = f b - f x := by rw [haeq, hbeq, hp]
      have hs := congrArg (fun z : ℂ => z + f x) hsub
      simpa using hs
    have haU : a ∈ U := ha.1
    have hbU : b ∈ U := hb.1
    exact (hab (hinj haU hbU heq)).elim

/-- The set-theoretic inverse of a holomorphic bijection with nonvanishing derivative
is analytic on its target. -/
theorem exists_analytic_inverse_of_bijOn {U V : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hb : Set.BijOn f U V)
    (hd : ∀ z ∈ U, deriv f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ Set.BijOn g V U ∧ Set.InvOn g f U V := by
  exact analytic_inverse_of_bijOn hU hf hb hd

/-- Precomposition by a disk rotation makes the derivative at the origin positive real. -/
theorem exists_disk_bijOn_positive_deriv {U : Set ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) (hb : Set.BijOn g (Metric.ball 0 1) U)
    (hg0 : g 0 = 0) (hd : deriv g 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧ Set.BijOn G (Metric.ball 0 1) U ∧
      G 0 = 0 ∧ ∃ a : ℝ, 0 < a ∧ deriv G 0 = (a : ℂ) := by
  let d : ℂ := deriv g 0
  let u : ℂ := (‖d‖ : ℂ) / d
  have hd0 : d ≠ 0 := hd
  have hdp : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hu : ‖u‖ = 1 := by
    simp [u, Complex.norm_real, ne_of_gt hdp]
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hrot : Set.BijOn (fun z : ℂ => u * z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, hu] using hz
    · intro x hx y hy heq
      exact mul_left_cancel₀ hu0 heq
    · intro y hy
      refine ⟨u⁻¹ * y, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, hu] using hy
      · simp [hu0]
  let G : ℂ → ℂ := fun z => g (u * z)
  have hGa : AnalyticOnNhd ℂ G (Metric.ball 0 1) := by
    intro z hz
    have hr : AnalyticAt ℂ (fun z : ℂ => u * z) z := analyticAt_const.mul analyticAt_id
    exact (hg (u * z) (hrot.1 hz)).comp hr
  have hGb : Set.BijOn G (Metric.ball 0 1) U := hb.comp hrot
  have hder : deriv G 0 = (‖d‖ : ℂ) := by
    dsimp [G]
    rw [deriv_comp_mul_left]
    simp only [mul_zero, smul_eq_mul]
    dsimp [u, d]
    field_simp [hd]
  refine ⟨G, hGa, hGb, ?_, ‖d‖, hdp, hder⟩
  simpa [G] using hg0


/-- The two inversions carry a disk bijection fixing zero to an exterior bijection. -/
theorem exterior_conjugate_bijOn {E : Set ℂ} {p : ℂ} (hp : p ∈ E) {G : ℂ → ℂ}
    (hb : Set.BijOn G (Metric.ball 0 1) ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ))
    (hG0 : G 0 = 0) :
    Set.BijOn (fun z : ℂ => p + (G z⁻¹)⁻¹) exteriorDisk Eᶜ := by
  have hzero : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have hinv_disk : ∀ z ∈ exteriorDisk, z⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have hz1 : 1 < ‖z‖ := hz
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz1
  have hexterior : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → w⁻¹ ∈ exteriorDisk := by
    intro w hw hw0
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    change 1 < ‖w⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).2 hw1
  have hGne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → G w ≠ 0 := by
    intro w hw hw0 hGw
    exact hw0 (hb.injOn hw hzero (hGw.trans hG0.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz1 : 1 < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hz1))
    have hw := hinv_disk z hz
    have hn := hGne z⁻¹ hw (inv_ne_zero hz0)
    have him := hb.mapsTo hw
    rcases him with hz' | ⟨y, hy, heq⟩
    · exact (hn (Set.mem_singleton_iff.mp hz')).elim
    · have hy0 : y - p ≠ 0 := by
        apply sub_ne_zero.mpr
        intro h
        subst y
        exact hy hp
      have hg : G z⁻¹ = (y - p)⁻¹ := heq.symm
      simpa [hg, hy0] using hy
  · intro x hx y hy heq
    have he : (G x⁻¹)⁻¹ = (G y⁻¹)⁻¹ := add_left_cancel heq
    have hg : G x⁻¹ = G y⁻¹ := inv_injective he
    have hxy : x⁻¹ = y⁻¹ := hb.injOn (hinv_disk x hx) (hinv_disk y hy) hg
    exact inv_injective hxy
  · intro y hy
    have hyp : y - p ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      subst y
      exact hy hp
    have ht : (y - p)⁻¹ ∈ ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ) := by
      exact Or.inr ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hGw⟩ := hb.surjOn ht
    have hw0 : w ≠ 0 := by
      intro hwz
      have ht0 : (y - p)⁻¹ ≠ 0 := inv_ne_zero hyp
      apply ht0
      simpa [hwz, hG0] using hGw.symm
    refine ⟨w⁻¹, hexterior w hw hw0, ?_⟩
    simp [hGw]


/-- Conjugating a disk map by the two inversions gives an analytic exterior map. -/
theorem exterior_conjugate_analytic {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1))
    (hinj : Set.InjOn G (Metric.ball 0 1)) (hG0 : G 0 = 0) (p : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => p + (G z⁻¹)⁻¹) exteriorDisk := by
  intro z hz
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hz1))
  have hzinv : z⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_one_of_one_lt₀ hz1
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have hGne : G z⁻¹ ≠ 0 := by
    intro heq
    have hzw : z⁻¹ = 0 := hinj hzinv h0 (heq.trans hG0.symm)
    exact inv_ne_zero hz0 hzw
  have hcomp : AnalyticAt ℂ (fun x => G x⁻¹) z :=
    (hG z⁻¹ hzinv).comp (analyticAt_inv hz0)
  have hc : AnalyticAt ℂ (fun _ : ℂ => p) z := analyticAt_const
  exact hc.add (hcomp.inv hGne)


/-- After dividing the exterior map by its leading coefficient, subtracting the simple
pole in the disk coordinate leaves a function analytic on the full unit disk. -/
theorem exists_analytic_exterior_regular_part {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (hinj : Set.InjOn G (Metric.ball 0 1))
    (hG0 : G 0 = 0) {a : ℝ} (ha : 0 < a) (hd : deriv G 0 = (a : ℂ)) (p : ℂ) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R (Metric.ball 0 1) ∧
      ∀ z ∈ exteriorDisk, (p + (G z⁻¹)⁻¹) / (↑(a⁻¹) : ℂ) - z = R z⁻¹ := by
  let D : ℂ → ℂ := dslope G 0
  have hD : AnalyticOnNhd ℂ D (Metric.ball 0 1) := hG.dslope 0
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hD0 : D 0 = (a : ℂ) := by simpa [D, dslope_same] using hd
  have hzero : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have hDne : ∀ w ∈ Metric.ball (0 : ℂ) 1, D w ≠ 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · simpa [hw0, hD0] using ha0
    · have hGne : G w ≠ 0 := by
        intro hh
        exact hw0 (hinj hw hzero (hh.trans hG0.symm))
      have hprod : w * D w = G w := by
        simpa [D, smul_eq_mul, hG0] using sub_smul_dslope G 0 w
      intro hd0
      apply hGne
      rw [← hprod, hd0, mul_zero]
  let K : ℂ → ℂ := fun w => (a : ℂ) / D w
  have hK : AnalyticOnNhd ℂ K (Metric.ball 0 1) :=
    analyticOnNhd_const.div hD hDne
  have hK0 : K 0 = 1 := by simp [K, hD0, ha0]
  let R : ℂ → ℂ := fun w => p / ((a⁻¹ : ℝ) : ℂ) + dslope K 0 w
  refine ⟨R, ?_, ?_⟩
  · exact analyticOnNhd_const.add (hK.dslope 0)
  · intro z hz
    have hz1 : 1 < ‖z‖ := hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hz1))
    have hw : z⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact inv_lt_one_of_one_lt₀ hz1
    have hdn : D z⁻¹ ≠ 0 := hDne _ hw
    have hGn : G z⁻¹ ≠ 0 := by
      intro hh
      exact inv_ne_zero hz0 (hinj hw hzero (hh.trans hG0.symm))
    have hprod : z⁻¹ * D z⁻¹ = G z⁻¹ := by
      simpa [D, smul_eq_mul, hG0] using sub_smul_dslope G 0 z⁻¹
    have hk : z⁻¹ * dslope K 0 z⁻¹ = (a : ℂ) / D z⁻¹ - 1 := by
      simpa [smul_eq_mul, hK0, K] using sub_smul_dslope K 0 z⁻¹
    dsimp [R]
    rw [Complex.ofReal_inv]
    rw [← hprod]
    field_simp [hz0, hdn, ha0] at hk ⊢
    linear_combination -hk


/-- The Taylor series of an analytic disk function, with its constant term separated. -/
theorem exists_disk_taylor_tail {R : ℂ → ℂ} (hR : AnalyticOnNhd ℂ R (Metric.ball 0 1)) :
    ∃ β : ℕ → ℂ, β 0 = R 0 ∧
      ∀ w ∈ Metric.ball 0 1,
        HasSum (fun n : ℕ => β (n + 1) * w ^ (n + 1)) (R w - R 0) := by
  let β : ℕ → ℂ := fun n => iteratedDeriv n R 0 / (n.factorial : ℂ)
  have hβ : β 0 = R 0 := by simp [β, iteratedDeriv_zero]
  refine ⟨β, hβ, ?_⟩
  intro w hw
  have hs : HasSum (fun n : ℕ => β n * w ^ n) (R w) := by
    simpa only [β, sub_zero, smul_eq_mul, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using
      Complex.hasSum_taylorSeries_on_ball hR.differentiableOn hw
  have ht := (hasSum_nat_add_iff' 1).2 hs
  simpa [hβ] using ht


#print axioms deriv_ne_zero_of_analyticOnNhd_injOn
#print axioms injOn_analytic_centered_order_ne_zero
#print axioms exists_disk_bijOn_positive_deriv
#print axioms exists_analytic_exterior_regular_part
#print axioms exists_disk_taylor_tail
#print axioms exterior_conjugate_analytic

#print axioms exterior_conjugate_bijOn

end RigidityBubbles
