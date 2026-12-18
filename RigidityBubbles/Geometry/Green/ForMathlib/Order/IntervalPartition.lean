module

public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Order.Fin.Basic

/-!
# Green signed-area source port: ForMathlib/Order/IntervalPartition

Ported from MovingSofa at revision 4d5569131940815f47a9ccf3e90a4c5043c56127,
MovingSofa/ForMathlib/Order/IntervalPartition.lean (Git blob d45a471aae53b47bbea48c75c14b418b88e94874). Apache-2.0; upstream authors retain attribution.
This supporting module contributes to the signed-area theorem; it is not a proof of
the project paper’s Minkowski identity.
-/

@[expose] public section

open Set

/-- Adjacent half-open intervals of a finite monotone sequence cover its endpoint interval. -/
theorem Monotone.iUnion_Ioc_fin {α : Type*} [LinearOrder α] {n : ℕ} (cuts : Fin (n+1) → α)
    (hcuts : Monotone cuts) :
    (⋃ i : Fin n, Ioc (cuts i.castSucc) (cuts i.succ)) = Ioc (cuts 0) (cuts (Fin.last n)) := by
  rw [← hcuts.biUnion_Ico_Ioc_map_succ 0 (Fin.last n)]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.castSucc, ⟨Fin.zero_le _, i.castSucc_lt_last⟩, ?_⟩
    simpa only [Fin.orderSucc_castSucc] using hi
  · rintro ⟨i, hi, hx⟩
    have hn : i.val < n := hi.2
    refine ⟨⟨i, hn⟩, ?_⟩
    change x ∈ Ioc (cuts (⟨i, hn⟩ : Fin n).castSucc)
      (cuts (Order.succ (⟨i, hn⟩ : Fin n).castSucc)) at hx
    simpa only [Fin.orderSucc_castSucc] using hx
