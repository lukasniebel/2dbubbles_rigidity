module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Green signed-area source port: ForMathlib/Topology/Order/Interval

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/ForMathlib/Topology/Order/Interval.lean (Git blob 77a075f79e75f4a4f40d75f0938ddc73da97884a). Apache-2.0; upstream authors retain attribution.
Declarations that this project does not use have been removed.
It belongs to the signed-area theorem used for Lemma 2.3 (`lem:minkowski`).
-/

@[expose] public section

namespace Set

/-- Closed real intervals have compact interval order topology. -/
instance instCompactIccSpaceIcc (a b : ℝ) : CompactIccSpace (Icc a b) :=
  ⟨fun {_ _} ↦ isClosed_Icc.isCompact⟩

end Set

open Set Filter
open scoped Topology

/-- Every compact real interval carries finite monotone partitions, with prescribed
endpoints, whose mesh eventually falls below any positive threshold. -/
theorem Set.Icc.exists_partitions_mesh_tendsto_zero {a b : ℝ} (hab : a ≤ b) :
    ∃ cuts : ∀ k : ℕ, Fin (k + 2) → Set.Icc a b,
      (∀ k, Monotone (cuts k)) ∧ (∀ k, (cuts k 0 : ℝ) = a) ∧
      (∀ k, (cuts k (Fin.last (k + 1)) : ℝ) = b) ∧
      ∀ δ > 0, ∀ᶠ k in Filter.atTop, ∀ i : Fin (k + 1),
        (cuts k i.succ : ℝ) - (cuts k i.castSucc : ℝ) < δ := by
  let cuts (k : ℕ) (i : Fin (k + 2)) : Set.Icc a b :=
    ⟨a + (b - a) * (i : ℝ) / (k + 1), by
      have hk : (0 : ℝ) < k + 1 := by positivity
      have hi : (i : ℝ) ≤ k + 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      constructor
      · exact le_add_of_nonneg_right (div_nonneg
          (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) hk.le)
      · have hmul := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab)
        have hdiv : (b - a) * (i : ℝ) / (k + 1) ≤ b - a :=
          (div_le_iff₀ hk).mpr hmul
        linarith⟩
  refine ⟨cuts, ?_, ?_, ?_, ?_⟩
  · intro k i j hij
    change a + (b - a) * (i : ℝ) / (k + 1) ≤ a + (b - a) * (j : ℝ) / (k + 1)
    gcongr
    exact_mod_cast hij
  · intro k
    simp [cuts]
  · intro k
    dsimp [cuts]
    push_cast
    rw [mul_div_cancel_right₀ _ (by positivity)]
    ring
  · intro δ hδ
    have ht : Filter.Tendsto (fun k : ℕ ↦ (b - a) / (k + 1))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk
    intro i
    convert hk using 1
    dsimp [cuts]
    push_cast
    ring

