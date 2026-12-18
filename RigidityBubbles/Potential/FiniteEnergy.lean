module

public import RigidityBubbles.Potential.Perimeter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-! Finite-value interpretation of the energy in Lemma 5.5 and Proposition 5.6. -/

@[expose] public section

noncomputable section

namespace RigidityBubbles

/-- A finite nonnegative extended real has the same image in `EReal` as its
real value. -/
theorem ennreal_toEReal_eq_toReal (x : ENNReal) (hx : x ≠ ⊤) :
    (x : EReal) = ((x.toReal : ℝ) : EReal) := by
  lift x to NNReal using hx
  rfl

/-- Positive finite capacity gives finite energy and identifies it with the
negative logarithm of capacity. -/
theorem logEnergy_finite_of_capacity (E : Set ℂ)
    (hpos : 0 < logCapacity E) (hfin : logCapacity E < ⊤) :
    logEnergy E ≠ ⊥ ∧ logEnergy E ≠ ⊤ ∧
      logEnergy E = ((-Real.log (logCapacity E).toReal : ℝ) : EReal) := by
  have htop : logEnergy E ≠ ⊤ := by
    intro h
    have hz : logCapacity E = 0 := by simp [logCapacity, h]
    exact (ne_of_gt hpos) hz
  have hbot : logEnergy E ≠ ⊥ := by
    intro h
    have ht : logCapacity E = ⊤ := by simp [logCapacity, h]
    exact (ne_of_lt hfin) ht
  have hcap : logCapacity E = ENNReal.ofReal (Real.exp (-(logEnergy E).toReal)) := by
    unfold logCapacity
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_neg, EReal.exp_coe]
    simp only [EReal.toReal_coe]
  have hreal : (logEnergy E).toReal = -Real.log (logCapacity E).toReal := by
    rw [hcap, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, neg_neg]
  refine ⟨hbot, htop, ?_⟩
  rw [← EReal.coe_toReal htop hbot, hreal]

/-- With finite perimeter and positive finite capacity, the extended functional
agrees with the real-valued perimeter minus Weber-weighted log capacity. -/
theorem bubbleFunctional_eq_real_of_finite (E : Set ℂ) (We : ℝ)
    (hpos : 0 < logCapacity E) (hfin : logCapacity E < ⊤)
    (hper : deGiorgiPerimeter E < ⊤) :
    bubbleFunctional We E =
      (((deGiorgiPerimeter E).toReal - We * Real.pi *
        Real.log (logCapacity E).toReal : ℝ) : EReal) := by
  have henergy := (logEnergy_finite_of_capacity E hpos hfin).2.2
  have hp := ennreal_toEReal_eq_toReal (deGiorgiPerimeter E) (ne_of_lt hper)
  by_cases hWe : We = 0
  · subst We
    simp [bubbleFunctional, hp]
  · simp only [bubbleFunctional, ite_eq_right hWe, hp, henergy, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1
    ring

#print axioms logEnergy_finite_of_capacity
#print axioms bubbleFunctional_eq_real_of_finite

end RigidityBubbles
