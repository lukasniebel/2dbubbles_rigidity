module

public import RigidityBubbles.Analytic.Coefficients

/-!
# Burbea's sharp product inequality

The product inequality used in Lemma 5.4 (`lem:hardy-bergman-estimate`): for two
functions in the Hardy space `H²` of the disk the squared Bergman norm of the
product is at most the product of the squared Hardy norms. This is the case of two
square-integrable factors of [Burbea, *Sharp inequalities for holomorphic
functions*, Thm. 4.1]. The equality case for nonzero factors gives two
multiples of the same Szegő kernel `z ↦ 1 / (1 - conj ζ * z)` with `ζ` in the
disk. Both parts are proved from the coefficient form in
`RigidityBubbles.Analytic.Convolution`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace RigidityBubbles

/-- The Bergman norm of a product through the Cauchy product of the coefficients. -/
theorem bergmanA2Sq_mul_eq_weightedCoeffSqSum {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : DiskSeries f a) (hg : DiskSeries g b) :
    bergmanA2Sq (fun z => f z * g z) = weightedCoeffSqSum (diskConvolution a b) := by
  have h := diskSeries_neg_product hf hg (u := fun z => -(f z * g z)) (fun _ _ => rfl)
  have h' := bergmanA2Sq_eq_weightedCoeffSqSum h
  simpa [bergmanA2Sq, weightedCoeffSqSum] using h'

/-- Burbea's product inequality for two analytic functions on the disk. -/
theorem burbea_product_le {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) (hg : AnalyticOnNhd ℂ g unitDisk) :
    bergmanA2Sq (fun z => f z * g z) ≤ hardyH2Sq f * hardyH2Sq g := by
  have hfa := (diskTaylorCoeff_spec hf).1
  have hgb := (diskTaylorCoeff_spec hg).1
  rw [bergmanA2Sq_mul_eq_weightedCoeffSqSum hfa hgb, hardyH2Sq_eq_coeffSqSum hfa,
    hardyH2Sq_eq_coeffSqSum hgb]
  exact weightedCoeffSqSum_convolution_le _ _

/-- A function with geometric coefficients is a multiple of a Szegő kernel. -/
private theorem eqOn_szego_of_geometric {f : ℂ → ℂ} {a : ℕ → ℂ} {r : ℂ}
    (hf : DiskSeries f a) (hr : ‖r‖ < 1) (ha : ∀ n, a n = a 0 * r ^ n) :
    Set.EqOn f (fun z => a 0 / (1 - r * z)) unitDisk := by
  intro z hz
  have hz1 : ‖z‖ < 1 := hz
  have hrz : ‖r * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz1.le).trans_lt hr
  have h := (hasSum_geometric_of_norm_lt_one hrz).mul_left (a 0)
  have heq : (fun n => a 0 * (r * z) ^ n) = fun n => a n * z ^ n := by
    funext n
    rw [ha n, mul_pow, mul_assoc]
  rw [heq] at h
  exact (hf z hz).unique h

/-- Equality in Burbea's product inequality for two nonzero functions of finite
Hardy norm: both are nonzero multiples of one Szegő kernel. -/
theorem burbea_product_eq {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f unitDisk) (hg : AnalyticOnNhd ℂ g unitDisk)
    (hfH : hardyH2Sq f < ⊤) (hgH : hardyH2Sq g < ⊤)
    (hf0 : ∃ z ∈ unitDisk, f z ≠ 0) (hg0 : ∃ z ∈ unitDisk, g z ≠ 0)
    (heq : bergmanA2Sq (fun z => f z * g z) = hardyH2Sq f * hardyH2Sq g) :
    ∃ C₁ C₂ ζ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧ ζ ∈ unitDisk ∧
      Set.EqOn f (fun z => C₁ / (1 - conj ζ * z)) unitDisk ∧
      Set.EqOn g (fun z => C₂ / (1 - conj ζ * z)) unitDisk := by
  have hfa := (diskTaylorCoeff_spec hf).1
  have hgb := (diskTaylorCoeff_spec hg).1
  have hne {u : ℂ → ℂ} {c : ℕ → ℂ} (hu : DiskSeries u c)
      (h : ∃ z ∈ unitDisk, u z ≠ 0) : ∃ n, c n ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨z, hz, huz⟩ := h
    exact huz (eq_zero_of_diskSeries_coeff_zero hu hc z hz)
  rw [bergmanA2Sq_mul_eq_weightedCoeffSqSum hfa hgb, hardyH2Sq_eq_coeffSqSum hfa,
    hardyH2Sq_eq_coeffSqSum hgb] at heq
  rw [hardyH2Sq_eq_coeffSqSum hfa] at hfH
  rw [hardyH2Sq_eq_coeffSqSum hgb] at hgH
  obtain ⟨hC₁, hC₂, r, hr, har, hbr⟩ := weightedCoeffSqSum_convolution_eq_geometric
    (hne hfa hf0) (hne hgb hg0) hfH hgH heq
  refine ⟨_, _, conj r, hC₁, hC₂, ?_, ?_, ?_⟩
  · simpa [unitDisk] using hr
  · simpa only [Complex.conj_conj] using eqOn_szego_of_geometric hfa hr har
  · simpa only [Complex.conj_conj] using eqOn_szego_of_geometric hgb hr hbr

end RigidityBubbles
