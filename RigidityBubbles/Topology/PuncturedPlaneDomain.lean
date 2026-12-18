module

public import Mathlib.Analysis.Complex.Basic

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Punctured neighborhoods in the plane. -/

@[expose] public section

open Set

namespace RigidityBubbles

/-- Removing the center from an open ball in the complex plane leaves it path connected. -/
theorem punctured_complex_ball_pathConnected (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball p r \ {p}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall p r
  have he0 : e 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
  have hsource : e.source = Set.univ := OpenPartialHomeomorph.univBall_source p r
  have htarget : e.target = Metric.ball p r := OpenPartialHomeomorph.univBall_target p hr
  have hc : IsPathConnected ((e : ℂ → ℂ) '' ({0}ᶜ : Set ℂ)) :=
    (isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0).image'
      (OpenPartialHomeomorph.continuous_univBall p r).continuousOn
  have himage : (e : ℂ → ℂ) '' ({0}ᶜ : Set ℂ) = Metric.ball p r \ {p} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨htarget ▸ e.map_source (by rw [hsource]; trivial), ?_⟩
      intro h
      have hx0 : x = 0 := by
        have := e.left_inv (x := x) (by rw [hsource]; trivial)
        rw [h, OpenPartialHomeomorph.univBall_symm_apply_center] at this
        exact this.symm
      exact hx (by simp [hx0])
    · rintro ⟨hy, hyp⟩
      have hyt : y ∈ e.target := htarget.symm ▸ hy
      refine ⟨e.symm y, ?_, e.right_inv hyt⟩
      intro hx
      have hx0 : e.symm y = 0 := by simpa using hx
      have hy0 := e.right_inv hyt
      rw [hx0, he0] at hy0
      exact hyp (by simp [hy0])
  simpa only [himage] using hc

end RigidityBubbles

#print axioms RigidityBubbles.punctured_complex_ball_pathConnected
