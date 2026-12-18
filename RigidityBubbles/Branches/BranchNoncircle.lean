module

public import RigidityBubbles.Main
public import RigidityBubbles.Branches.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Noncircularity of the test branches

A circle invariant under a nontrivial rotation about zero has constant
modulus. Compare the branch at the two phases `z^m = 1` and `z^m = -1`.
-/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- A nonidentity rotation preserving a sphere fixes its center. -/
theorem cw_sphere_center {c ω : ℂ} {r : ℝ} (hr : 0 < r)
    (hω : ‖ω‖ = 1) (hne : ω ≠ 1)
    (hrot : ∀ w ∈ Metric.sphere c r, ω * w ∈ Metric.sphere c r) : c = 0 := by
  have h₁ := hrot (c + (r:ℂ)) (by simp [abs_of_pos hr])
  have h₂ := hrot (c - (r:ℂ)) (by simp [abs_of_pos hr])
  rw [Metric.mem_sphere,dist_eq_norm,show ω*(c+(r:ℂ))-c = ω*c-c+ω*r by ring] at h₁
  rw [Metric.mem_sphere,dist_eq_norm,show ω*(c-(r:ℂ))-c = ω*c-c-ω*r by ring] at h₂
  have h₃ := norm_add_sq_real (ω*c-c) (ω*r)
  have h₄ := norm_sub_sq_real (ω*c-c) (ω*r)
  rw [h₁, norm_mul, hω, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h₃
  rw [h₂, norm_mul, hω, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h₄
  have hh : (ω-1)*c = 0 := by
    rw [sub_mul,one_mul,← norm_eq_zero]
    nlinarith
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)

/-- The half-step on an m-fold branch. -/
private theorem cw_half_step (m : ℕ) (hm : 2 ≤ m) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^m = -1 ∧ z^2 ≠ 1 := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (0:ℝ) < m := by linarith
  let t := Real.pi / m
  have ht : 0 < t := div_pos Real.pi_pos hp'
  have ht' : 2*t ≤ Real.pi := by
    rw [show 2*t = 2*Real.pi/m by unfold t; ring,div_le_iff₀ hp']
    exact mul_le_mul_of_nonneg_right hp Real.pi_pos.le |>.trans_eq (mul_comm _ _)
  refine ⟨Complex.exp ((t:ℂ)*Complex.I),Complex.norm_exp_ofReal_mul_I _,?_,?_⟩
  · rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast m, ← Complex.ofReal_mul,
      show (m:ℝ)*t = Real.pi by unfold t; field_simp, Complex.exp_pi_mul_I]
  · intro h
    rw [← Complex.exp_nat_mul] at h
    norm_num at h
    have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := (2:ℂ)*(t*Complex.I)) (y := 0)
      (by simp; linarith [Real.pi_pos]) (by simpa using ht') (by simp [Real.pi_pos])
      (by simp [Real.pi_pos.le]) (by simpa using h)
    have hi := congrArg Complex.im he
    simp at hi
    linarith

/-- Multiplying the input by an `m`-th root of unity rotates the entire image. -/
theorem cw_image_rotates (m : ℕ) (hm : 2 ≤ m) (b : ℝ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ≠ 1 ∧ ∀ w ∈ normalisedBranchMap m b '' Metric.sphere (0 : ℂ) 1,
      ω * w ∈ normalisedBranchMap m b '' Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨z,hz,hzm,hne⟩ := cw_half_step m hm
  let ω := z^2
  have hω : ‖ω‖ = 1 := by simp [ω,hz]
  have hm' : ω^m = 1 := by unfold ω; rw [← pow_mul,mul_comm,pow_mul,hzm]; norm_num
  refine ⟨ω,hω,hne,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨ω*w,mem_sphere_zero_iff_norm.mpr (by rw [norm_mul,hω,mem_sphere_zero_iff_norm.mp hw,
    one_mul]),?_⟩
  unfold normalisedBranchMap crowdyWegmannMap
  rw [mul_pow, hm',one_mul,Complex.real_smul,Complex.real_smul]
  ring

/-- At phase one the radius exceeds the leading scale. -/
theorem cw_radius_one (m : ℕ) (hm : 10 ≤ m) (b : ℝ) (hb : 0 < b)
    (ha : 0 < branchArea m b) :
    (Real.sqrt (branchArea m b))⁻¹ < ‖normalisedBranchMap m b 1‖ := by
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < m := by linarith
  let a := 4*(m:ℝ)*b / (((m:ℝ)-1)*(1+((m:ℝ)-1)*b))
  have h : 0 < a := by unfold a; positivity
  have he : crowdyWegmannMap m b 1 = ((1+a:ℝ):ℂ) := by
    simp [crowdyWegmannMap,a]
  rw [normalisedBranchMap,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact lt_mul_of_one_lt_right (by positivity) (by linarith)

/-- At phase minus one the radius is smaller than the leading scale. -/
theorem cw_radius_minus (m : ℕ) (hm : 10 ≤ m) (b : ℝ)
    (hb : b ∈ Set.Ioc 0 (1 / (3 * ((m : ℝ) + 1)))) (ha : 0 < branchArea m b) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖normalisedBranchMap m b z‖ < (Real.sqrt (branchArea m b))⁻¹ := by
  obtain ⟨z,hz,hzm,-⟩ := cw_half_step m (by omega)
  obtain ⟨hb₀,hb⟩ := hb
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < m := by linarith
  have hh := (le_div_iff₀ (by positivity : 0 < 3*((m:ℝ)+1))).mp hb
  have hd : 2/3 < 1-((m:ℝ)-1)*b := by linarith
  have hd' : 0 < 1-((m:ℝ)-1)*b := by linarith
  let a := 4*(m:ℝ)*b / (((m:ℝ)-1)*(1-((m:ℝ)-1)*b))
  have h : 0 < a := by unfold a; positivity
  have h' : a < 1 := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have he : crowdyWegmannMap m b z = ((1-a:ℝ):ℂ)*z := by
    unfold crowdyWegmannMap a
    rw [hzm,show (-1:ℂ) + ((m:ℂ)-1)*b = -(1-((m:ℂ)-1)*b) by ring]
    push_cast
    rw [mul_neg, div_neg]
    ring
  refine ⟨z,mem_sphere_zero_iff_norm.mpr hz,?_⟩
  rw [normalisedBranchMap,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  exact mul_lt_of_lt_one_right (by positivity) (by linarith)

/-- A test branch at a strictly positive parameter has noncircular boundary. -/
theorem cw_not_circle (m : ℕ) (hm : 10 ≤ m) (b : ℝ)
    (hb : b ∈ Set.Ioc 0 (1 / (3 * ((m : ℝ) + 1)))) (ha : 0 < branchArea m b) :
    ¬ IsCircle (normalisedBranchMap m b '' Metric.sphere (0 : ℂ) 1) := by
  rintro ⟨c, r, hr, he⟩
  obtain ⟨ω, hω, hne, hrot⟩ := cw_image_rotates m (by omega) b
  rw [he] at hrot
  have hc := cw_sphere_center hr hω hne hrot
  subst c
  have hnorm (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
      ‖normalisedBranchMap m b z‖ = r := by
    have h : normalisedBranchMap m b z ∈ Metric.sphere (0 : ℂ) r := he ▸
      Set.mem_image_of_mem (normalisedBranchMap m b) hz
    simpa [Metric.mem_sphere, dist_zero_right] using h
  obtain ⟨z, hz, hlt⟩ := cw_radius_minus m hm b hb ha
  have hgt := cw_radius_one m hm b hb.1 ha
  rw [hnorm z hz] at hlt
  rw [hnorm 1 (by simp)] at hgt
  exact (lt_irrefl r) (hlt.trans hgt)

/-- At phase one the radius exceeds the leading scale, for every `m ≥ 2`. -/
theorem cw_radius_one_of_two_le (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 < b)
    (ha : 0 < branchArea m b) :
    (Real.sqrt (branchArea m b))⁻¹ < ‖normalisedBranchMap m b 1‖ := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < m := by linarith
  let a := 4*(m:ℝ)*b / (((m:ℝ)-1)*(1+((m:ℝ)-1)*b))
  have h : 0 < a := by unfold a; positivity
  have he : crowdyWegmannMap m b 1 = ((1+a:ℝ):ℂ) := by
    simp [crowdyWegmannMap,a]
  rw [normalisedBranchMap,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact lt_mul_of_one_lt_right (by positivity) (by linarith)

/-- At phase minus one the radius is smaller than the leading scale, for every
`m ≥ 2` and every parameter with `4mb < (m − 1)(1 − (m − 1)b)`. -/
theorem cw_radius_minus_of_small (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb₀ : 0 < b)
    (hsmall : 4 * (m : ℝ) * b < ((m : ℝ) - 1) * (1 - ((m : ℝ) - 1) * b))
    (ha : 0 < branchArea m b) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖normalisedBranchMap m b z‖ < (Real.sqrt (branchArea m b))⁻¹ := by
  obtain ⟨z,hz,hzm,-⟩ := cw_half_step m hm
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < (m:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < m := by linarith
  have hd' : 0 < 1-((m:ℝ)-1)*b := by
    by_contra h
    have : ((m:ℝ)-1) * (1-((m:ℝ)-1)*b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp h)
    nlinarith
  let a := 4*(m:ℝ)*b / (((m:ℝ)-1)*(1-((m:ℝ)-1)*b))
  have h : 0 < a := by unfold a; positivity
  have h' : a < 1 := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have he : crowdyWegmannMap m b z = ((1-a:ℝ):ℂ)*z := by
    unfold crowdyWegmannMap a
    rw [hzm,show (-1:ℂ) + ((m:ℂ)-1)*b = -(1-((m:ℂ)-1)*b) by ring]
    push_cast
    rw [mul_neg, div_neg]
    ring
  refine ⟨z,mem_sphere_zero_iff_norm.mpr hz,?_⟩
  rw [normalisedBranchMap,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  exact mul_lt_of_lt_one_right (by positivity) (by linarith)

/-- A branch with `m ≥ 2` at a small positive parameter has noncircular boundary. -/
theorem cw_not_circle_of_small (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (hb : 0 < b)
    (hsmall : 4 * (m : ℝ) * b < ((m : ℝ) - 1) * (1 - ((m : ℝ) - 1) * b))
    (ha : 0 < branchArea m b) :
    ¬ IsCircle (normalisedBranchMap m b '' Metric.sphere (0 : ℂ) 1) := by
  rintro ⟨c, r, hr, he⟩
  obtain ⟨ω, hω, hne, hrot⟩ := cw_image_rotates m hm b
  rw [he] at hrot
  have hc := cw_sphere_center hr hω hne hrot
  subst c
  have hnorm (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
      ‖normalisedBranchMap m b z‖ = r := by
    have h : normalisedBranchMap m b z ∈ Metric.sphere (0 : ℂ) r := he ▸
      Set.mem_image_of_mem (normalisedBranchMap m b) hz
    simpa [Metric.mem_sphere, dist_zero_right] using h
  obtain ⟨z, hz, hlt⟩ := cw_radius_minus_of_small m hm b hb hsmall ha
  have hgt := cw_radius_one_of_two_le m hm b hb ha
  rw [hnorm z hz] at hlt
  rw [hnorm 1 (by simp)] at hgt
  exact (lt_irrefl r) (hlt.trans hgt)

end RigidityBubbles
