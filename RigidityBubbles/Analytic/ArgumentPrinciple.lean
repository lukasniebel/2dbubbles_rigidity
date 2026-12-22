module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.Meromorphic.LogDeriv
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # The argument principle on a disk

For a function `h` which is analytic on a neighbourhood of a closed disk and has no
zeros on the boundary circle, the contour integral of `h' / h` is `2πi` times the
number of zeros in the disk, counted with multiplicity.
-/

@[expose] public section

noncomputable section

open Filter Metric Set MeromorphicOn
open scoped Topology

namespace RigidityBubbles

/-- The argument principle. The finite set `Z` consists of the zeros in the open disk,
and `analyticOrderNatAt h z` is the multiplicity of the zero `z`. -/
theorem argument_principle {h : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (closedBall c R)) (h0 : ∀ z ∈ sphere c R, h z ≠ 0) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ ball c R ∧ h z = 0) ∧
      (∀ z ∈ Z, 0 < analyticOrderNatAt h z) ∧
      ∮ z in C(c, R), logDeriv h z =
        2 * Real.pi * Complex.I * (∑ z ∈ Z, analyticOrderNatAt h z : ℕ) := by
  have hpre : IsPreconnected (closedBall c R) := (convex_closedBall c R).isPreconnected
  obtain ⟨p, hp⟩ : (sphere c R).Nonempty := NormedSpace.sphere_nonempty.2 hR.le
  -- No zero has infinite order, because `h` does not vanish on the circle.
  have htop : ∀ z ∈ closedBall c R, analyticOrderAt h z ≠ ⊤ := by
    intro z hz ht
    have hE := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz
      (analyticOrderAt_eq_top.1 ht)
    exact h0 p hp (hE (sphere_subset_closedBall hp))
  have hord : ∀ z ∈ closedBall c R,
      meromorphicOrderAt h z = ((analyticOrderNatAt h z : ℤ) : WithTop ℤ) := by
    intro z hz
    rw [(hh z hz).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (htop z hz)]
    rfl
  have hmero : MeromorphicOn h (closedBall c R) := hh.meromorphicOn
  let D := divisor h (closedBall c R)
  have hD : ∀ z ∈ closedBall c R, D z = analyticOrderNatAt h z := by
    intro z hz
    simp only [D, divisor_apply hmero hz, hord z hz, WithTop.untop₀_coe]
  have hDout : ∀ z ∉ closedBall c R, D z = 0 := fun z hz =>
    Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D hz
  have hzero : ∀ z ∈ closedBall c R, D z = 0 ↔ h z ≠ 0 := by
    intro z hz
    rw [hD z hz, Nat.cast_eq_zero, ← Nat.cast_inj (R := ℕ∞),
      Nat.cast_analyticOrderNatAt (htop z hz), Nat.cast_zero,
      (hh z hz).analyticOrderAt_eq_zero]
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  have hZ : ∀ z, z ∈ hfin.toFinset ↔ z ∈ ball c R ∧ h z = 0 := by
    intro z
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro hz
      have hzb : z ∈ closedBall c R := by
        by_contra hzb
        exact hz (hDout z hzb)
      have hhz : h z = 0 := by
        by_contra hne
        exact hz ((hzero z hzb).2 hne)
      refine ⟨lt_of_le_of_ne (mem_closedBall.1 hzb) fun he => h0 z he hhz, hhz⟩
    · rintro ⟨hzb, hhz⟩ hz
      exact (hzero z (ball_subset_closedBall hzb)).1 hz hhz
  refine ⟨hfin.toFinset, hZ, fun z hz => ?_, ?_⟩
  · obtain ⟨hzb, hhz⟩ := (hZ z).1 hz
    have hne := mt (hzero z (ball_subset_closedBall hzb)).1 (not_not.2 hhz)
    rw [hD z (ball_subset_closedBall hzb)] at hne
    exact Nat.pos_of_ne_zero fun hh0 => hne (by rw [hh0]; rfl)
  -- Extract the zeros: `h = ∏ (z - u) ^ D u * g` with `g` zero free.
  obtain ⟨g, hg, hg0, hfac⟩ := hmero.extract_zeros_poles
    (fun u => by rw [hord u u.2]; exact WithTop.coe_ne_top) hfin
  have hnear : ∀ z ∈ closedBall c R,
      h =ᶠ[𝓝 z] fun w => (∏ u ∈ hfin.toFinset, (w - u) ^ analyticOrderNatAt h u) * g w := by
    intro z hz
    have hprod : (∏ᶠ u, (fun w : ℂ => w - u) ^ D u) =
        fun w => ∏ u ∈ hfin.toFinset, (w - u) ^ analyticOrderNatAt h u := by
      have hs : (fun u => (fun w : ℂ => w - u) ^ D u).mulSupport ⊆ hfin.toFinset := by
        rw [Function.FactorizedRational.mulSupport]
        simp
      rw [finprod_eq_prod_of_mulSupport_subset _ hs]
      funext w
      rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [Pi.pow_apply, hD u (ball_subset_closedBall ((hZ u).1 hu).1), zpow_natCast]
    have hacc : AccPt z (𝓟 (closedBall c R)) := by
      have hpf : Preperfect (closedBall c R) := by
        rw [← closure_ball c hR.ne']
        exact isOpen_ball.preperfect.perfect_closure.acc
      exact hpf z hz
    have ha : AnalyticAt ℂ
        (fun w => (∏ u ∈ hfin.toFinset, (w - u) ^ analyticOrderNatAt h u) * g w) z :=
      (Finset.analyticAt_fun_prod _ fun u _ => by fun_prop).mul (hg z hz)
    have he := (hh z hz).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      ha.meromorphicAt hz hacc (by
        filter_upwards [hfac] with w hw
        rw [hw]
        change (∏ᶠ u, (fun w : ℂ => w - u) ^ D u) w * g w = _
        rw [hprod])
    exact ((hh z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ha.continuousAt).1 he
  -- The logarithmic derivative on the circle.
  have hlog : EqOn (logDeriv h) (fun z =>
      (∑ u ∈ hfin.toFinset, (analyticOrderNatAt h u : ℂ) * (z - u)⁻¹) + logDeriv g z)
      (sphere c R) := by
    intro z hz
    have hzc := sphere_subset_closedBall hz
    have hne (u : ℂ) (hu : u ∈ hfin.toFinset) : z - u ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact h0 z hz ((hZ z).1 hu).2
    have he := hnear z hzc
    rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply
      (fun w => (∏ u ∈ hfin.toFinset, (w - u) ^ analyticOrderNatAt h u) * g w)]
    have hdp : DifferentiableAt ℂ
        (fun w => ∏ u ∈ hfin.toFinset, (w - u) ^ analyticOrderNatAt h u) z := by fun_prop
    rw [logDeriv_fun_mul z (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (hne u hu))
      (hg0 ⟨z, hzc⟩) hdp (hg z hzc).differentiableAt,
      logDeriv_fun_prod (f := fun u w => (w - u) ^ analyticOrderNatAt h u)
        (fun u hu => pow_ne_zero _ (hne u hu)) fun u _ => by fun_prop]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have hd : DifferentiableAt ℂ (fun w : ℂ => w - u) z := by fun_prop
    rw [logDeriv_fun_pow hd]
    simp [logDeriv_apply]
  rw [circleIntegral.integral_congr hR.le hlog]
  have hcirc (u : ℂ) (hu : u ∈ hfin.toFinset) :
      ContinuousOn (fun z => (analyticOrderNatAt h u : ℂ) * (z - u)⁻¹) (sphere c R) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_)
    rw [sub_ne_zero]
    rintro rfl
    exact h0 _ hz ((hZ _).1 hu).2
  have hgd : AnalyticOnNhd ℂ (logDeriv g) (closedBall c R) := fun z hz =>
    (hg z hz).deriv.div (hg z hz) (hg0 ⟨z, hz⟩)
  have hgint : ∮ z in C(c, R), logDeriv g z = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le countable_empty
      hgd.continuousOn fun z hz => (hgd z (ball_subset_closedBall hz.1)).differentiableAt
  rw [circleIntegral.integral_add
      (ContinuousOn.circleIntegrable hR.le (continuousOn_finsetSum _ hcirc))
      ((hgd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le),
    hgint, add_zero, circleIntegral.integral_fun_sum fun u hu =>
      (hcirc u hu).circleIntegrable hR.le]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball ((hZ u).1 hu).1]
  ring

/-- If the contour integral of `h' / h` vanishes, then `h` has no zeros in the disk. -/
theorem no_zeros_of_integral_logDeriv_eq_zero {h : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (closedBall c R)) (h0 : ∀ z ∈ sphere c R, h z ≠ 0)
    (hi : ∮ z in C(c, R), logDeriv h z = 0) : ∀ z ∈ ball c R, h z ≠ 0 := by
  obtain ⟨Z, hZ, hpos, hint⟩ := argument_principle hR hh h0
  intro z hz hhz
  have hmem := (hZ z).2 ⟨hz, hhz⟩
  rw [hi, eq_comm, mul_eq_zero] at hint
  have hs := Nat.cast_eq_zero.1 (hint.resolve_left Complex.two_pi_I_ne_zero)
  exact (hpos z hmem).ne' (Finset.sum_eq_zero_iff.1 hs z hmem)

/-- If the contour integral of `h' / h` is `2πi`, then `h` has exactly one zero in the
disk. -/
theorem existsUnique_zero_of_integral_logDeriv_eq {h : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (closedBall c R)) (h0 : ∀ z ∈ sphere c R, h z ≠ 0)
    (hi : ∮ z in C(c, R), logDeriv h z = 2 * Real.pi * Complex.I) :
    ∃! z, z ∈ ball c R ∧ h z = 0 := by
  obtain ⟨Z, hZ, hpos, hint⟩ := argument_principle hR hh h0
  rw [hi, eq_comm, mul_eq_left₀ Complex.two_pi_I_ne_zero, Nat.cast_eq_one] at hint
  have hcard : Z.card = 1 := by
    have hle : Z.card ≤ 1 := by
      rw [← hint, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun z hz => hpos z hz
    have hne : Z.card ≠ 0 := by
      rw [Finset.card_ne_zero]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hint
    omega
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 hcard
  exact ⟨z, (hZ z).1 (Finset.mem_singleton_self z), fun w hw =>
    Finset.mem_singleton.1 ((hZ w).2 hw)⟩

end RigidityBubbles
