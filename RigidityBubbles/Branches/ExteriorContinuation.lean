module

public import RigidityBubbles.Branches.Collision
public import RigidityBubbles.Branches.CollisionPersistence
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Continuation of exterior injectivity from zero parameter -/

@[expose] public section

noncomputable section

open scoped BigOperators Topology

namespace RigidityBubbles

/-- The collision numerator multiplied through by the reciprocal powers, polynomial
in two closed disk coordinates even at zero. -/
def branchReciprocalCollision (m : ℕ) (b : ℝ) (u v : ℂ) : ℂ :=
  let A : ℂ := (m : ℂ) - 1
  (1 + A * b * u ^ m) * (1 + A * b * v ^ m) +
    (4 * (m : ℂ) / A) * b *
      (A * b * u ^ m * v ^ m -
        ∑ j ∈ Finset.range (m - 1), u ^ (m - j - 1) * v ^ (j + 1))

/-- Multiplying the exterior collision numerator by nonzero reciprocal powers clears
its negative exponents. -/
theorem branchReciprocalCollision_eq (m : ℕ) (hm : 2 ≤ m) (b : ℝ) {u v : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    branchReciprocalCollision m b u v = u ^ m * v ^ m * branchCollisionNumerator m b u⁻¹ v⁻¹ := by
  have huinv : u ^ m * u⁻¹ ^ m = 1 := by
    rw [← mul_pow]
    simp [hu]
  have hvinv : v ^ m * v⁻¹ ^ m = 1 := by
    rw [← mul_pow]
    simp [hv]
  have hterm : ∀ j ∈ Finset.range (m - 1),
      u ^ m * v ^ m * (u⁻¹ * v⁻¹ * (u⁻¹ ^ j * v⁻¹ ^ (m - 2 - j))) =
        u ^ (m - j - 1) * v ^ (j + 1) := by
    intro j hj
    have hj' : j < m - 1 := Finset.mem_range.mp hj
    have he₁ : m - j - 1 = m - (j + 1) := by omega
    have he₂ : j + 1 = m - (m - 1 - j) := by omega
    have hexp : m - 2 - j + 1 = m - 1 - j := by omega
    have hU : u ^ (m - j - 1) = u ^ m * (u⁻¹ * u⁻¹ ^ j) := by
      rw [he₁, pow_sub₀ u hu (by omega), pow_succ, mul_inv_rev]
      simp only [inv_pow]
    have hV : v ^ (j + 1) = v ^ m * (v⁻¹ * v⁻¹ ^ (m - 2 - j)) := by
      rw [he₂, pow_sub₀ v hv (by omega), ← hexp, pow_succ, mul_inv_rev]
      simp only [inv_pow]
    rw [hU, hV]
    ring
  have hsum : u ^ m * v ^ m * (u⁻¹ * v⁻¹ *
      ∑ j ∈ Finset.range (m - 1), u⁻¹ ^ j * v⁻¹ ^ (m - 2 - j)) =
      ∑ j ∈ Finset.range (m - 1), u ^ (m - j - 1) * v ^ (j + 1) := by
    calc
      _ = ∑ j ∈ Finset.range (m - 1),
          u ^ m * v ^ m * (u⁻¹ * v⁻¹ * (u⁻¹ ^ j * v⁻¹ ^ (m - 2 - j))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl hterm
  let A : ℂ := (m : ℂ) - 1
  have hbase : u ^ m * v ^ m * ((u⁻¹ ^ m + A * b) * (v⁻¹ ^ m + A * b)) =
      (1 + A * b * u ^ m) * (1 + A * b * v ^ m) := by
    calc
      _ = (u ^ m * u⁻¹ ^ m) * (v ^ m * v⁻¹ ^ m) +
          A * b * v ^ m * (u ^ m * u⁻¹ ^ m) +
          A * b * u ^ m * (v ^ m * v⁻¹ ^ m) +
          (A * b) ^ 2 * u ^ m * v ^ m := by ring
      _ = _ := by rw [huinv, hvinv]; ring
  have hsecond : u ^ m * v ^ m * (A * b - u⁻¹ * v⁻¹ *
      ∑ j ∈ Finset.range (m - 1), u⁻¹ ^ j * v⁻¹ ^ (m - 2 - j)) =
      A * b * u ^ m * v ^ m -
        ∑ j ∈ Finset.range (m - 1), u ^ (m - j - 1) * v ^ (j + 1) := by
    rw [← hsum]
    ring
  unfold branchReciprocalCollision branchCollisionNumerator
  dsimp only
  change (1 + A * b * u ^ m) * (1 + A * b * v ^ m) +
      (4 * (m : ℂ) / A) * b * (A * b * u ^ m * v ^ m -
        ∑ j ∈ Finset.range (m - 1), u ^ (m - j - 1) * v ^ (j + 1)) = _
  linear_combination -hbase - (4 * (m : ℂ) / A) * b * hsecond

/-- On either axis the reciprocal collision polynomial is the pole-free denominator in the other coordinate. -/
theorem branchReciprocalCollision_axes (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (u : ℂ) :
    branchReciprocalCollision m b 0 u = 1 + ((m : ℂ) - 1) * b * u ^ m ∧
    branchReciprocalCollision m b u 0 = 1 + ((m : ℂ) - 1) * b * u ^ m := by
  have hm0 : m ≠ 0 := by omega
  have hleft : (∑ j ∈ Finset.range (m - 1), (0 : ℂ) ^ (m - j - 1) * u ^ (j + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < m - 1 := Finset.mem_range.mp hj
    have hp : m - j - 1 ≠ 0 := by omega
    simp [hp]
  simp [branchReciprocalCollision, hm0, hleft]

/-- The reciprocal collision polynomial on the diagonal is the square of the critical factor. -/
theorem branchReciprocalCollision_diag (m : ℕ) (hm : 2 ≤ m) (b : ℝ) (u : ℂ) :
    branchReciprocalCollision m b u u = (1 - ((m : ℂ) + 1) * b * u ^ m) ^ 2 := by
  have hmne : (m : ℂ) - 1 ≠ 0 := by
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hm'))
  have hsum : (∑ j ∈ Finset.range (m - 1), u ^ (m - j - 1) * u ^ (j + 1)) =
      ((m - 1 : ℕ) : ℂ) * u ^ m := by
    calc
      _ = ∑ _j ∈ Finset.range (m - 1), u ^ m := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← pow_add]
        congr 1
        have hj' : j < m - 1 := Finset.mem_range.mp hj
        omega
      _ = _ := by simp
  unfold branchReciprocalCollision
  dsimp only
  rw [hsum, Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  field_simp [hmne]
  ring

/-- In the small parameter range, zeros on the closed bidisk exactly encode genuine
collisions of distinct finite points of the closed exterior. -/
theorem branch_closedExteriorCollision_iff_reciprocal (m : ℕ) (hm : 2 ≤ m) {b : ℝ}
    (hb : 0 ≤ b) (hsmall : b < 1 / ((m : ℝ) + 1)) :
    branchClosedExteriorCollision m b ↔
      ∃ u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ branchReciprocalCollision m b u v = 0 := by
  have hsmallA : ((m : ℝ) - 1) * b < 1 := branch_small_of_lt_reciprocal m hb hsmall
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hA0 : 0 ≤ ((m : ℝ) - 1) * b := mul_nonneg (sub_nonneg.mpr hm1) hb
  have hB0 : 0 ≤ ((m : ℝ) + 1) * b := mul_nonneg (by positivity) hb
  have hB : ((m : ℝ) + 1) * b < 1 := by
    have hp : 0 < (m : ℝ) + 1 := by positivity
    nlinarith [(lt_div_iff₀ hp).mp hsmall]
  have hAcast : ((m : ℂ) - 1) * (b : ℂ) = (((m : ℝ) - 1) * b : ℝ) := by
    push_cast
    ring
  have hBcast : ((m : ℂ) + 1) * (b : ℂ) = (((m : ℝ) + 1) * b : ℝ) := by
    push_cast
    ring
  have hnorm : ∀ (k : ℝ) (x : ℂ), 0 ≤ k → k < 1 → ‖x‖ ≤ 1 →
      ‖(k : ℂ) * x ^ m‖ < 1 := by
    intro k x hk hk1 hx
    have hp : ‖x‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, norm_pow]
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hp)]
  have hplus : ∀ (k : ℝ) (x : ℂ), 0 ≤ k → k < 1 → ‖x‖ ≤ 1 →
      1 + (k : ℂ) * x ^ m ≠ 0 := by
    intro k x hk hk1 hx heq
    have hn := hnorm k x hk hk1 hx
    have he : (k : ℂ) * x ^ m = -1 := by linear_combination heq
    rw [he] at hn
    norm_num at hn
  have hminus : ∀ (k : ℝ) (x : ℂ), 0 ≤ k → k < 1 → ‖x‖ ≤ 1 →
      1 - (k : ℂ) * x ^ m ≠ 0 := by
    intro k x hk hk1 hx heq
    have hn := hnorm k x hk hk1 hx
    have he : (k : ℂ) * x ^ m = 1 := by linear_combination -heq
    rw [he] at hn
    norm_num at hn
  constructor
  · rintro ⟨z, w, hz, hw, hne, heq⟩
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz; norm_num at hz
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw; norm_num at hw
    refine ⟨z⁻¹, w⁻¹, ?_, ?_, ?_⟩
    · rw [norm_inv]
      exact (inv_le_one₀ (norm_pos_iff.mpr hz0)).2 hz
    · rw [norm_inv]
      exact (inv_le_one₀ (norm_pos_iff.mpr hw0)).2 hw
    · rw [branchReciprocalCollision_eq m hm b (inv_ne_zero hz0) (inv_ne_zero hw0)]
      simp only [inv_inv]
      rw [(crowdyWegmann_eq_iff_collision_numerator_zero m hm hb hsmallA hz hw hne).mp heq]
      ring
  · rintro ⟨u, v, hu, hv, hP⟩
    have hu0 : u ≠ 0 := by
      intro hu0
      subst u
      rw [(branchReciprocalCollision_axes m hm b v).1, hAcast] at hP
      exact hplus (((m : ℝ) - 1) * b) v hA0 hsmallA hv hP
    have hv0 : v ≠ 0 := by
      intro hv0
      subst v
      rw [(branchReciprocalCollision_axes m hm b u).2, hAcast] at hP
      exact hplus (((m : ℝ) - 1) * b) u hA0 hsmallA hu hP
    have hne : u ≠ v := by
      intro h
      subst v
      rw [branchReciprocalCollision_diag m hm b u, hBcast] at hP
      have hf : 1 - ((((m : ℝ) + 1) * b : ℝ) : ℂ) * u ^ m ≠ 0 :=
        hminus (((m : ℝ) + 1) * b) u hB0 hB hu
      exact (pow_ne_zero 2 hf) hP
    have huz : 1 ≤ ‖u⁻¹‖ := by
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hu0)).2 hu
    have hvz : 1 ≤ ‖v⁻¹‖ := by
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hv0)).2 hv
    have hinvne : u⁻¹ ≠ v⁻¹ := by
      intro h
      apply hne
      simpa only [inv_inv] using congrArg Inv.inv h
    refine ⟨u⁻¹, v⁻¹, huz, hvz, hinvne, ?_⟩
    apply (crowdyWegmann_eq_iff_collision_numerator_zero m hm hb hsmallA huz hvz hinvne).mpr
    rw [branchReciprocalCollision_eq m hm b hu0 hv0] at hP
    exact (mul_eq_zero.mp hP).resolve_left (mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ hv0))

/-- The reciprocal collision polynomial is jointly continuous in the parameter and disk coordinates. -/
theorem branchReciprocalCollision_continuous (m : ℕ) :
    Continuous (fun p : ℝ × ℂ × ℂ => branchReciprocalCollision m p.1 p.2.1 p.2.2) := by
  unfold branchReciprocalCollision
  fun_prop

/-- The collision parameters in a compact small interval form a closed set by compact projection. -/
theorem isClosed_crowdyWegmann_collision_parameters (m : ℕ) (hm : 2 ≤ m) {B : ℝ}
    (hB : B < 1 / ((m : ℝ) + 1)) :
    IsClosed {b : Set.Icc (0 : ℝ) B | branchClosedExteriorCollision m (b : ℝ)} := by
  let I := Set.Icc (0 : ℝ) B
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let D := Metric.closedBall (0 : ℂ) 1
  let S : Set (I × ℂ × ℂ) := (Set.univ ×ˢ (D ×ˢ D)) ∩
    {p | branchReciprocalCollision m p.1 p.2.1 p.2.2 = 0}
  have hp : Continuous (fun p : I × ℂ × ℂ => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hD : IsCompact D := isCompact_closedBall _ _
  have hS : IsCompact S := (isCompact_univ.prod (hD.prod hD)).inter_right
    (isClosed_eq ((branchReciprocalCollision_continuous m).comp hp) continuous_const)
  have heq : {b : I | branchClosedExteriorCollision m (b : ℝ)} = Prod.fst '' S := by
    ext b
    constructor
    · intro hb
      obtain ⟨u, v, hu, hv, hP⟩ := (branch_closedExteriorCollision_iff_reciprocal m hm
        b.property.1 (b.property.2.trans_lt hB)).mp hb
      have huD : u ∈ D := by simpa [D, Metric.mem_closedBall] using hu
      have hvD : v ∈ D := by simpa [D, Metric.mem_closedBall] using hv
      exact ⟨(b, u, v), ⟨⟨Set.mem_univ _, huD, hvD⟩, hP⟩, rfl⟩
    · rintro ⟨⟨b', u, v⟩, ⟨⟨_, huD, hvD⟩, hP⟩, rfl⟩
      have hu : ‖u‖ ≤ 1 := by simpa [D, Metric.mem_closedBall] using huD
      have hv : ‖v‖ ≤ 1 := by simpa [D, Metric.mem_closedBall] using hvD
      exact (branch_closedExteriorCollision_iff_reciprocal m hm
        b'.property.1 (b'.property.2.trans_lt hB)).mpr ⟨u, v, hu, hv, hP⟩
  rw [heq]
  exact (hS.image continuous_fst).isClosed

/-- When a collision has a point in the open exterior, that point can be continued
locally in the parameter while keeping the other point fixed. -/
theorem crowdyWegmann_interior_collision_persists (m : ℕ) (hm : 2 ≤ m) {b : ℝ}
    (hb : 0 ≤ b) (hsmall : b < 1 / ((m : ℝ) + 1)) {z w : ℂ}
    (hz : 1 < ‖z‖) (hw : 1 ≤ ‖w‖) (hne : z ≠ w)
    (hzw : crowdyWegmannMap m b z = crowdyWegmannMap m b w) :
    ∀ᶠ b' in 𝓝 b, ∃ z' : ℂ, 1 < ‖z'‖ ∧ z' ≠ w ∧
      crowdyWegmannMap m b' z' = crowdyWegmannMap m b' w := by
  exact crowdyWegmann_interior_collision_persists_aux m hm hb hsmall hz hw hne hzw

/-- If the circle remains injective, every closed-exterior collision on the interval
has an interior witness and the collision parameters are relatively open. -/
theorem isOpen_crowdyWegmann_collision_parameters (m : ℕ) (hm : 2 ≤ m) {B : ℝ}
    (hB : B < 1 / ((m : ℝ) + 1))
    (hcircle : ∀ b ∈ Set.Icc (0 : ℝ) B, Set.InjOn (crowdyWegmannMap m b) {z | ‖z‖ = 1}) :
    IsOpen {b : Set.Icc (0 : ℝ) B | branchClosedExteriorCollision m (b : ℝ)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  obtain ⟨z, w, hz, hw, hne, hzw⟩ := hb
  have hsmall := b.property.2.trans_lt hB
  have hp : ∀ᶠ b' in 𝓝 (b : ℝ), branchClosedExteriorCollision m b' := by
    by_cases hz' : 1 < ‖z‖
    · exact (crowdyWegmann_interior_collision_persists m hm b.property.1 hsmall hz' hw hne hzw).mono
        (fun _ ⟨z', hz', hne', hzw'⟩ => ⟨z', w, hz'.le, hw, hne', hzw'⟩)
    · by_cases hw' : 1 < ‖w‖
      · exact (crowdyWegmann_interior_collision_persists m hm b.property.1 hsmall hw' hz hne.symm
          hzw.symm).mono (fun _ ⟨w', hw', hne', hwz'⟩ => ⟨w', z, hw'.le, hz, hne', hwz'⟩)
      · exact (hne (hcircle (b : ℝ) b.property (le_antisymm (le_of_not_gt hz') hz)
          (le_antisymm (le_of_not_gt hw') hw) hzw)).elim
  have ht : Filter.Tendsto (fun b' : Set.Icc (0 : ℝ) B => (b' : ℝ)) (𝓝 b) (𝓝 (b : ℝ)) :=
    continuous_subtype_val.continuousAt
  exact ht hp

/-- Injectivity on the circle along a small parameter interval preserves injectivity
on the closed exterior from the identity map at parameter zero. -/
theorem crowdyWegmann_closedExterior_inj_of_circle_inj (m : ℕ) (hm : 2 ≤ m) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : B < 1 / ((m : ℝ) + 1))
    (hcircle : ∀ b ∈ Set.Icc (0 : ℝ) B, Set.InjOn (crowdyWegmannMap m b) {z | ‖z‖ = 1}) :
    Set.InjOn (crowdyWegmannMap m B) {z | 1 ≤ ‖z‖} := by
  let C : Set (Set.Icc (0 : ℝ) B) := {b | branchClosedExteriorCollision m (b : ℝ)}
  let : PreconnectedSpace (Set.Icc (0 : ℝ) B) :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_Icc hB0).isPreconnected
  have hC : IsClopen C := ⟨isClosed_crowdyWegmann_collision_parameters m hm hB,
    isOpen_crowdyWegmann_collision_parameters m hm hB hcircle⟩
  intro z hz w hw heq
  by_contra hne
  have hBmem : (⟨B, hB0, le_rfl⟩ : Set.Icc (0 : ℝ) B) ∈ C := ⟨z, w, hz, hw, hne, heq⟩
  have hAll := hC.eq_univ ⟨_, hBmem⟩
  have hzero : (⟨0, le_rfl, hB0⟩ : Set.Icc (0 : ℝ) B) ∈ C := by
    rw [hAll]
    exact Set.mem_univ _
  change branchClosedExteriorCollision m 0 at hzero
  obtain ⟨z', w', _, _, hne', heq'⟩ := hzero
  rw [crowdyWegmannMap_zero] at heq'
  exact hne' heq'

end RigidityBubbles

#print axioms RigidityBubbles.branchReciprocalCollision_eq
#print axioms RigidityBubbles.branchReciprocalCollision_axes
#print axioms RigidityBubbles.branchReciprocalCollision_diag
#print axioms RigidityBubbles.branch_closedExteriorCollision_iff_reciprocal
#print axioms RigidityBubbles.branchReciprocalCollision_continuous
