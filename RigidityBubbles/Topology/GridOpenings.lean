module

public import RigidityBubbles.Topology.PlanarContraction
public import RigidityBubbles.Topology.PlanarGridCoordinates
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Affine transport of the normalized rectangle opening to grid coordinates. -/

@[expose] public section

noncomputable section

open Set

namespace RigidityBubbles

/-- Affine coordinates sending the normalized rectangle to a square of side `δ`. -/
def gridSquareAffine (a b δ : ℝ) (hδ : 0 < δ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (a + δ * (z.1 + 1) / 2, b + δ * z.2)
  invFun z := (2 * (z.1 - a) / δ - 1, (z.2 - b) / δ)
  left_inv z := by
    apply Prod.ext <;> dsimp <;> field_simp [ne_of_gt hδ] <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp <;> field_simp [ne_of_gt hδ] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The affine image of the normalized rectangle is the corresponding square. -/
theorem gridSquareAffine_image (a b δ : ℝ) (hδ : 0 < δ) :
    (gridSquareAffine a b δ hδ) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      Icc a (a + δ) ×ˢ Icc b (b + δ) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change (-1 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) at hz
    change (a ≤ a + δ * (z.1 + 1) / 2 ∧ a + δ * (z.1 + 1) / 2 ≤ a + δ) ∧
      (b ≤ b + δ * z.2 ∧ b + δ * z.2 ≤ b + δ)
    have h₁ := mul_nonneg hδ.le (show 0 ≤ z.1 + 1 by linarith [hz.1.1])
    have h₂ := mul_nonneg hδ.le (show 0 ≤ 1 - z.1 by linarith [hz.1.2])
    have h₃ := mul_nonneg hδ.le hz.2.1
    have h₄ := mul_nonneg hδ.le (show 0 ≤ 1 - z.2 by linarith [hz.2.2])
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · intro hx
    change (a ≤ x.1 ∧ x.1 ≤ a + δ) ∧ (b ≤ x.2 ∧ x.2 ≤ b + δ) at hx
    refine ⟨(gridSquareAffine a b δ hδ).symm x, ?_,
      (gridSquareAffine a b δ hδ).apply_symm_apply x⟩
    change (-1 ≤ 2 * (x.1 - a) / δ - 1 ∧ 2 * (x.1 - a) / δ - 1 ≤ 1) ∧
      (0 ≤ (x.2 - b) / δ ∧ (x.2 - b) / δ ≤ 1)
    have h₁ : 0 ≤ (x.1 - a) / δ := div_nonneg (sub_nonneg.mpr hx.1.1) hδ.le
    have h₂ : (x.1 - a) / δ ≤ 1 := (div_le_iff₀ hδ).2 (by linarith [hx.1.2])
    have h₃ : 0 ≤ (x.2 - b) / δ := div_nonneg (sub_nonneg.mpr hx.2.1) hδ.le
    have h₄ : (x.2 - b) / δ ≤ 1 := (div_le_iff₀ hδ).2 (by linarith [hx.2.2])
    rw [mul_div_assoc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨h₃, h₄⟩⟩

/-- The transported fixed set is the left, right and top sides of the square. -/
theorem gridSquareAffine_fixed_image (a b δ : ℝ) (hδ : 0 < δ) :
    (gridSquareAffine a b δ hδ) ''
      {z | z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (|z.1| = 1 ∨ z.2 = 1)} =
      {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b + δ)} := by
  ext x
  have hq : (gridSquareAffine a b δ hδ).symm x ∈
      Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ↔
      x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) := by
    rw [← gridSquareAffine_image a b δ hδ,
      Homeomorph.image_eq_preimage_symm]
    rfl
  have hs :
      (|2 * (x.1 - a) / δ - 1| = 1 ∨ (x.2 - b) / δ = 1) ↔
      (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b + δ) := by
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · rintro ((h | h) | h)
      · right; left
        field_simp [ne_of_gt hδ] at h
        nlinarith
      · left
        field_simp [ne_of_gt hδ] at h
        nlinarith
      · right; right
        field_simp [ne_of_gt hδ] at h
        linarith
    · rintro (h | h | h)
      · left; right
        rw [h]
        field_simp [ne_of_gt hδ]
        ring
      · left; left
        rw [h]
        field_simp [ne_of_gt hδ]
        ring
      · right
        rw [h]
        field_simp [ne_of_gt hδ]
        ring
  rw [Homeomorph.image_eq_preimage_symm]
  change ((gridSquareAffine a b δ hδ).symm x ∈
      Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (|2 * (x.1 - a) / δ - 1| = 1 ∨ (x.2 - b) / δ = 1)) ↔ _
  exact and_congr hq hs

/-- The normalized bottom-side opening, transported to square coordinates. -/
theorem gridSquare_transported_opening (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r ((gridSquareAffine a b δ hδ) ''
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      MapsTo r ((gridSquareAffine a b δ hδ) ''
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
        ((gridSquareAffine a b δ hδ) ''
          {z | z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (|z.1| = 1 ∨ z.2 = 1)}) ∧
      EqOn r id ((gridSquareAffine a b δ hδ) ''
        {z | z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (|z.1| = 1 ∨ z.2 = 1)}) := by
  obtain ⟨r, hr, hrmap, hrfix⟩ := exists_rectangle_retraction
  exact transport_cell_retraction (gridSquareAffine a b δ hδ) hr hrmap hrfix

/-- A square retracts onto its left, right and top sides. -/
theorem gridSquare_open_bottom (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (Icc a (a + δ) ×ˢ Icc b (b + δ)) ∧
      MapsTo r (Icc a (a + δ) ×ˢ Icc b (b + δ))
        {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
          (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b + δ)} ∧
      EqOn r id {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b + δ)} := by
  obtain ⟨r, hr, hm, hf⟩ := gridSquare_transported_opening a b δ hδ
  rw [gridSquareAffine_image] at hr hm
  rw [gridSquareAffine_fixed_image] at hm hf
  exact ⟨r, hr, hm, hf⟩

/-- Reflection in the horizontal midline of a coordinate square. -/
def gridSquareReflect (b δ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1, 2 * b + δ - z.2)
  invFun z := (z.1, 2 * b + δ - z.2)
  left_inv z := by ext <;> dsimp; ring
  right_inv z := by ext <;> dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A square retracts onto its left, right and bottom sides. -/
theorem gridSquare_open_top (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (Icc a (a + δ) ×ˢ Icc b (b + δ)) ∧
      MapsTo r (Icc a (a + δ) ×ˢ Icc b (b + δ))
        {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
          (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b)} ∧
      EqOn r id {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b)} := by
  let e := gridSquareReflect b δ
  have hQ : e '' (Icc a (a + δ) ×ˢ Icc b (b + δ)) =
      Icc a (a + δ) ×ˢ Icc b (b + δ) := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    change ((a ≤ x.1 ∧ x.1 ≤ a + δ) ∧ (b ≤ 2 * b + δ - x.2 ∧
      2 * b + δ - x.2 ≤ b + δ)) ↔
      ((a ≤ x.1 ∧ x.1 ≤ a + δ) ∧ (b ≤ x.2 ∧ x.2 ≤ b + δ))
    constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;>
      refine ⟨⟨h₁, h₂⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hT : e '' {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
      (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b + δ)} =
      {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a ∨ x.1 = a + δ ∨ x.2 = b)} := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    change (((a ≤ x.1 ∧ x.1 ≤ a + δ) ∧ (b ≤ 2*b+δ-x.2 ∧
      2*b+δ-x.2 ≤ b+δ)) ∧ (x.1=a ∨ x.1=a+δ ∨ 2*b+δ-x.2=b+δ)) ↔
      (((a ≤ x.1 ∧ x.1 ≤ a+δ) ∧ (b ≤ x.2 ∧ x.2 ≤ b+δ)) ∧
        (x.1=a ∨ x.1=a+δ ∨ x.2=b))
    constructor <;> rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩, hs⟩ <;>
      refine ⟨⟨⟨h₁,h₂⟩,⟨by linarith,by linarith⟩⟩, ?_⟩ <;>
      rcases hs with h | h | h <;> first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (by linarith))
  obtain ⟨r, hr, hm, hf⟩ := gridSquare_open_bottom a b δ hδ
  obtain ⟨R, hR, hRm, hRf⟩ := transport_cell_retraction e hr hm hf
  rw [hQ] at hR hRm
  rw [hT] at hRm hRf
  exact ⟨R, hR, hRm, hRf⟩

/-- Swap the two coordinate axes. -/
def gridSquareSwap : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.2, z.1)
  invFun z := (z.2, z.1)
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl
  continuous_toFun := continuous_snd.prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk continuous_fst

/-- A square retracts onto its right, bottom and top sides. -/
theorem gridSquare_open_left (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (Icc a (a + δ) ×ˢ Icc b (b + δ)) ∧
      MapsTo r (Icc a (a + δ) ×ˢ Icc b (b + δ))
        {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
          (x.1 = a + δ ∨ x.2 = b ∨ x.2 = b + δ)} ∧
      EqOn r id {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a + δ ∨ x.2 = b ∨ x.2 = b + δ)} := by
  obtain ⟨r, hr, hm, hf⟩ := gridSquare_open_bottom b a δ hδ
  obtain ⟨R, hR, hRm, hRf⟩ := transport_cell_retraction gridSquareSwap hr hm hf
  have hQ : gridSquareSwap '' (Icc b (b + δ) ×ˢ Icc a (a + δ)) =
      Icc a (a + δ) ×ˢ Icc b (b + δ) := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    change (x.2 ∈ Icc b (b + δ) ∧ x.1 ∈ Icc a (a + δ)) ↔
      (x.1 ∈ Icc a (a + δ) ∧ x.2 ∈ Icc b (b + δ))
    exact and_comm
  have hT : gridSquareSwap '' {x | x ∈ Icc b (b + δ) ×ˢ Icc a (a + δ) ∧
      (x.1 = b ∨ x.1 = b + δ ∨ x.2 = a + δ)} =
      {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a + δ ∨ x.2 = b ∨ x.2 = b + δ)} := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, gridSquareSwap]
    tauto
  rw [hQ] at hR hRm
  rw [hT] at hRm hRf
  exact ⟨R, hR, hRm, hRf⟩

/-- A square retracts onto its left, bottom and top sides. -/
theorem gridSquare_open_right (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ r : (ℝ × ℝ) → (ℝ × ℝ),
      ContinuousOn r (Icc a (a + δ) ×ˢ Icc b (b + δ)) ∧
      MapsTo r (Icc a (a + δ) ×ˢ Icc b (b + δ))
        {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
          (x.1 = a ∨ x.2 = b ∨ x.2 = b + δ)} ∧
      EqOn r id {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a ∨ x.2 = b ∨ x.2 = b + δ)} := by
  obtain ⟨r, hr, hm, hf⟩ := gridSquare_open_top b a δ hδ
  obtain ⟨R, hR, hRm, hRf⟩ := transport_cell_retraction gridSquareSwap hr hm hf
  have hQ : gridSquareSwap '' (Icc b (b + δ) ×ˢ Icc a (a + δ)) =
      Icc a (a + δ) ×ˢ Icc b (b + δ) := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    change (x.2 ∈ Icc b (b + δ) ∧ x.1 ∈ Icc a (a + δ)) ↔
      (x.1 ∈ Icc a (a + δ) ∧ x.2 ∈ Icc b (b + δ))
    exact and_comm
  have hT : gridSquareSwap '' {x | x ∈ Icc b (b + δ) ×ˢ Icc a (a + δ) ∧
      (x.1 = b ∨ x.1 = b + δ ∨ x.2 = a)} =
      {x | x ∈ Icc a (a + δ) ×ˢ Icc b (b + δ) ∧
        (x.1 = a ∨ x.2 = b ∨ x.2 = b + δ)} := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, gridSquareSwap]
    tauto
  rw [hQ] at hR hRm
  rw [hT] at hRm hRf
  exact ⟨R, hR, hRm, hRf⟩

end RigidityBubbles
