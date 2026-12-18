module

public import RigidityBubbles.Euler.StreamFunction

/-! # From the stationary Euler equations to the hollow-vortex problem (1.1)

Section 1 of the manuscript: for a stationary bubble with irrotational outer
flow, the stream function solves (1.1) `eq:hollowvortex`. The steps are those
of the manuscript:

* the stream function of `Euler.StreamFunction` is harmonic, vanishes on the
  interface and is `α log|x| + O(1)` at infinity;
* Bernoulli's law for steady irrotational flow: `P + ρ|U|²/2` is constant in
  the fluid;
* on the interface `U·n = 0`, so `|U| = |∂ₙψ|`, and the Young–Laplace law
  `−P = σκ` turns Bernoulli's law into the jump equation
  `−(ρ/2)(∂ₙψ)² + σκ = λ`.

The normal derivative is the one-sided limit of `ψ(γ + rn)/r`, which equals the
tangential velocity `U·τ` on the interface.
-/

@[expose] public section

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology

namespace RigidityBubbles

/-- A real-linear functional on the plane is determined by its values at `1` and `i`. -/
theorem real_linear_apply_real (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [show (v.re : ℂ) + v.im * Complex.I = v.re • (1 : ℂ) + v.im • Complex.I by
    simp [Complex.real_smul], map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- For a unit tangent, the squared norm splits into tangential and normal parts. -/
theorem norm_sq_eq_planarDot_sq (a τ : ℂ) (hτ : ‖τ‖ = 1) :
    ‖a‖ ^ 2 = planarDot a τ ^ 2 + planarDot a (-(Complex.I * τ)) ^ 2 := by
  have h1 : τ.re ^ 2 + τ.im ^ 2 = 1 := by
    have := Complex.sq_norm τ
    rw [hτ, Complex.normSq_apply] at this
    nlinarith
  have h2 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h2]
  simp only [planarDot, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  linear_combination (a.re ^ 2 + a.im ^ 2) * h1.symm

/-- The Euclidean scalar product is bounded by the product of the norms. -/
theorem abs_planarDot_le (a b : ℂ) : |planarDot a b| ≤ ‖a‖ * ‖b‖ := by
  rw [planarDot_eq_re]
  calc |(star a * b).re| ≤ ‖star a * b‖ := Complex.abs_re_le_norm _
    _ = ‖a‖ * ‖b‖ := by rw [norm_mul, norm_star]

namespace StationaryBubbleFlow

variable (f : StationaryBubbleFlow)

/-- The derivative of the velocity in direction `i` is `−i` times its derivative
in direction `1` (Cauchy–Riemann equations of the conjugate velocity). -/
theorem fderiv_U_I {z : ℂ} (hz : z ∈ f.domain.exterior) :
    fderiv ℝ f.U z Complex.I = -Complex.I * fderiv ℝ f.U z 1 := by
  have hdiv := f.incompressible z hz
  have hcurl := f.irrotational z hz
  simp only [planarDivergence] at hdiv
  simp only [planarCurl] at hcurl
  apply Complex.ext <;> simp <;> linarith

/-- The pressure is differentiable in the fluid. -/
theorem P_hasFDerivAt {z : ℂ} (hz : z ∈ f.domain.exterior) :
    HasFDerivAt f.P (fderiv ℝ f.P z) z :=
  ((f.P_C1.differentiableOn (by norm_num)).differentiableAt
    (f.domain.exterior_isOpen.mem_nhds hz)).hasFDerivAt

/-- Bernoulli's law for steady irrotational flow: `P + ρ|U|²/2` is constant in
the fluid. -/
theorem bernoulli : ∃ B : ℝ, ∀ z ∈ f.domain.exterior,
    f.P z + f.density / 2 * ‖f.U z‖ ^ 2 = B := by
  let g : ℂ → ℝ := fun z => f.P z + f.density / 2 * ‖f.U z‖ ^ 2
  have hg : ∀ z ∈ f.domain.exterior, HasFDerivAt g (fderiv ℝ f.P z +
      (f.density / 2) • (2 • (innerSL ℝ (f.U z)).comp (fderiv ℝ f.U z))) z := fun z hz =>
    (f.P_hasFDerivAt hz).add ((f.U_hasFDerivAt hz).norm_sq.const_mul (f.density / 2))
  have hzero : ∀ z ∈ f.domain.exterior, fderiv ℝ g z = 0 := by
    intro z hz
    rw [(hg z hz).fderiv]
    have hm := f.momentum z hz
    have hmr := congrArg Complex.re hm
    have hmi := congrArg Complex.im hm
    rw [real_linear_apply (fderiv ℝ f.U z) (f.U z), f.fderiv_U_I hz] at hmr hmi
    simp [planarGradient] at hmr hmi
    ext1 v
    rw [real_linear_apply_real _ v]
    simp [innerSL_apply_apply, Complex.inner, f.fderiv_U_I hz, Complex.mul_re, Complex.mul_im]
    linear_combination v.re * hmr + v.im * hmi
  obtain ⟨z₀, hz₀⟩ := f.domain.exterior_isConnected.nonempty
  have hdiff : DifferentiableOn ℝ g f.domain.exterior :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  refine ⟨g z₀, fun z hz => ?_⟩
  exact f.domain.exterior_isOpen.is_const_of_fderiv_eq_zero
    f.domain.exterior_isConnected.isPreconnected hdiff (fun z hz => hzero z hz) hz hz₀

/-- The normal derivative of the stream function on the interface: the
tangential velocity. -/
def normalVelocity (s : ℝ) : ℝ :=
  planarDot (f.U (f.domain.curve s)) (deriv f.domain.curve s)

/-- The jump equation `−(ρ/2)(∂ₙψ)² + σκ = λ` almost everywhere on the
interface, with `λ = −(P + ρ|U|²/2)`. -/
theorem jump_law : ∃ lam : ℝ, ∀ᵐ s ∂(volume : Measure ℝ),
    -(f.density / 2) * (f.normalVelocity s) ^ 2 + f.tension * f.curvature s = lam := by
  obtain ⟨B, hB⟩ := f.bernoulli
  refine ⟨-B, ?_⟩
  filter_upwards [f.young_laplace] with s hs
  let g : ℂ → ℝ := fun z => f.P z + f.density / 2 * ‖f.U z‖ ^ 2
  have hcl := f.domain.curve_mem_closure_exterior s
  have : (𝓝[f.domain.exterior] (f.domain.curve s)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hU : Tendsto f.U (𝓝[f.domain.exterior] (f.domain.curve s))
      (𝓝 (f.U (f.domain.curve s))) :=
    ((f.U_continuous _ hcl).mono subset_closure).tendsto
  have h1 : Tendsto g (𝓝[f.domain.exterior] (f.domain.curve s))
      (𝓝 (-(f.tension * f.curvature s) + f.density / 2 * ‖f.U (f.domain.curve s)‖ ^ 2)) :=
    hs.add (tendsto_const_nhds.mul (hU.norm.pow 2))
  have h2 : Tendsto g (𝓝[f.domain.exterior] (f.domain.curve s)) (𝓝 B) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (hB z hz).symm)
  have heq := tendsto_nhds_unique h1 h2
  have hsplit := norm_sq_eq_planarDot_sq (f.U (f.domain.curve s)) (deriv f.domain.curve s)
    (f.domain.unit_speed s)
  have hk := f.kinematic s
  simp only [JordanInterior.normal] at hk
  rw [hk] at hsplit
  simp only [normalVelocity]
  linear_combination -heq + (f.density / 2) * hsplit

/-- The stream function has the tangential velocity as its one-sided normal
derivative at every point of the interface. -/
theorem normal_derivative {ψ : ℂ → ℝ} (hc : Continuous ψ)
    (h0 : ∀ z ∉ f.domain.exterior, ψ z = 0)
    (hgrad : ∀ z ∈ f.domain.exterior, DifferentiableAt ℝ ψ z ∧ skewGradient ψ z = f.U z)
    (s : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      |ψ (f.domain.curve s + (r : ℂ) * f.domain.normal s) / r - f.normalVelocity s| < ε := by
  set γ₀ := f.domain.curve s
  set n := f.domain.normal s
  set τ := deriv f.domain.curve s
  have hn : ‖n‖ = 1 := by
    simp only [n, JordanInterior.normal, norm_neg, norm_mul, Complex.norm_I, one_mul,
      f.domain.unit_speed s]
  obtain ⟨ε₀, hε₀, hout⟩ := f.domain.outward s
  have hcl := f.domain.curve_mem_closure_exterior s
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.continuousWithinAt_iff.mp (f.U_continuous γ₀ hcl) ε hε
  refine ⟨min ε₀ δ₁, lt_min hε₀ hδ₁, fun r hr hrδ => ?_⟩
  let φ : ℝ → ℝ := fun t => ψ (γ₀ + (t : ℂ) * n)
  have hmem : ∀ t : ℝ, 0 < t → t < min ε₀ δ₁ → γ₀ + (t : ℂ) * n ∈ f.domain.exterior :=
    fun t ht htδ => hout t ht (lt_of_lt_of_le htδ (min_le_left _ _))
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => γ₀ + (t : ℂ) * n) n t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp.mul_const n).const_add γ₀
    simpa using this
  have hφd : ∀ t ∈ Ioo (0 : ℝ) r, HasDerivAt φ (fderiv ℝ ψ (γ₀ + (t : ℂ) * n) n) t := by
    intro t ht
    have hd := (hgrad _ (hmem t ht.1 (ht.2.trans hrδ))).1
    exact hd.hasFDerivAt.comp_hasDerivAt t (hline t)
  have hφc : ContinuousOn φ (Icc 0 r) :=
    (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hr hφc hφd
  have hφ0 : φ 0 = 0 := by
    simp only [φ, Complex.ofReal_zero, zero_mul, add_zero]
    exact h0 _ (f.domain.curve_not_mem_exterior s)
  rw [hφ0, sub_zero, sub_zero] at hslope
  have hq : ψ (γ₀ + (r : ℂ) * n) / r = fderiv ℝ ψ (γ₀ + (ξ : ℂ) * n) n := hslope.symm
  rw [hq]
  set p := γ₀ + (ξ : ℂ) * n
  have hpe := hmem ξ hξ.1 (hξ.2.trans hrδ)
  have hgp := (hgrad p hpe).2
  have hx : fderiv ℝ ψ p 1 = (f.U p).im := by
    have := congrArg Complex.im hgp
    simpa [skewGradient] using this
  have hy : fderiv ℝ ψ p Complex.I = -(f.U p).re := by
    have := congrArg Complex.re hgp
    simp [skewGradient] at this
    linarith
  have hval : fderiv ℝ ψ p n = planarDot (f.U p) τ := by
    rw [real_linear_apply_real _ n, hx, hy]
    simp only [n, τ, JordanInterior.normal, planarDot, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hval]
  have hdist : dist p γ₀ < δ₁ := by
    rw [dist_eq_norm]
    simp only [p, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hξ.1, hn, mul_one]
    exact lt_of_lt_of_le (hξ.2.trans hrδ) (min_le_right _ _)
  have hUp := hU (subset_closure hpe) hdist
  rw [dist_eq_norm] at hUp
  have hτ : ‖τ‖ = 1 := f.domain.unit_speed s
  calc |planarDot (f.U p) τ - f.normalVelocity s|
      = |planarDot (f.U p - f.U γ₀) τ| := by
        show |planarDot (f.U p) τ - planarDot (f.U γ₀) τ| = _
        congr 1
        simp only [planarDot, Complex.sub_re, Complex.sub_im]
        ring
    _ ≤ ‖f.U p - f.U γ₀‖ * ‖τ‖ := abs_planarDot_le _ _
    _ < ε := by rw [hτ, mul_one]; exact hUp

end StationaryBubbleFlow

/-- The stationary bubble problem gives a solution of the hollow-vortex
problem (1.1) on the same domain, with the same physical parameters: the
stream function satisfies `∇⊥ψ = U` in the fluid and its normal derivative
is the tangential velocity. -/
theorem StationaryBubbleFlow.toHollowVortex (f : StationaryBubbleFlow) :
    ∃ h : HollowVortexSolution, h.domain = f.domain ∧ h.radius = f.radius ∧
      h.density = f.density ∧ h.tension = f.tension ∧ h.circulation = f.circulation ∧
      h.curvature = f.curvature ∧ h.normalDerivative = f.normalVelocity ∧
      (∀ z ∈ f.domain.exterior, DifferentiableAt ℝ h.ψ z ∧ skewGradient h.ψ z = f.U z) := by
  obtain ⟨ψ, hc, hh, h0, hinf, hgrad⟩ := f.exists_stream_function
  obtain ⟨lam, hjump⟩ := f.jump_law
  let h : HollowVortexSolution :=
    { domain := f.domain
      radius := f.radius
      density := f.density
      tension := f.tension
      circulation := f.circulation
      ψ := ψ
      pressure := lam
      curvature := f.curvature
      normalDerivative := f.normalVelocity
      radius_pos := f.radius_pos
      density_pos := f.density_pos
      tension_nonneg := f.tension_pos.le
      area := f.area
      ψ_C2 := fun z hz => (hh z hz).1.contDiffWithinAt
      harmonic := fun z hz => harmonicAt_coordinate_sum ψ z (hh z hz)
      zero_trace := by
        intro s ε hε
        have hz : ψ (f.domain.curve s) = 0 := h0 _ (f.domain.curve_not_mem_exterior s)
        obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := f.domain.curve s))
          ε hε
        refine ⟨δ, hδ, fun z _ hnear => ?_⟩
        simpa [Real.dist_eq, hz] using hd (by rwa [dist_eq_norm] : dist z (f.domain.curve s) < δ)
      infinity := hinf
      curvature_ae := f.curvature_ae
      normal_trace_ae := Filter.Eventually.of_forall fun s ε hε =>
        f.normal_derivative hc h0 hgrad s ε hε
      jump_ae := hjump }
  exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgrad⟩

end RigidityBubbles
