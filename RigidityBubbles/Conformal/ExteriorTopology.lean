module

public import RigidityBubbles.Topology.PuncturedDomainSeparation
public import RigidityBubbles.Topology.PlanarGridSimplyConnected

public import RigidityBubbles.Conformal.Basic
public import RigidityBubbles.Topology.JordanSeparation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Module.PerfectSpace
public import Mathlib.Tactic.Linarith

/-! # The planar domain obtained by inverting the exterior -/

@[expose] public section

open scoped Topology

namespace RigidityBubbles

/-- Jordan separation for a continuous, periodic, simple parametrization. -/
theorem jordan_curve_compl_two_regions {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hperiod : ∀ t, γ (t + 1) = γ t) (hinj : Set.InjOn γ (Set.Ico 0 1)) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsConnected A ∧ IsOpen B ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = (Set.range γ)ᶜ := by
  exact jordan_curve_periodic_two_regions hγ hperiod hinj

/-- If a closed set has connected interior and its frontier separates the plane into two
regions, its exterior is the other region. -/
theorem isConnected_exterior_of_two_regions {E A B : Set ℂ} (hE : IsClosed E)
    (hInterior : IsConnected (interior E)) (hA : IsOpen A) (hAc : IsConnected A)
    (hB : IsOpen B) (hBc : IsConnected B) (hAB : Disjoint A B)
    (hcover : A ∪ B = (frontier E)ᶜ) : IsConnected Eᶜ := by
  have hcover' : A ∪ B = interior E ∪ Eᶜ := by
    simpa [compl_frontier_eq_union_interior, interior_compl, hE.closure_eq] using hcover
  have hdis : Disjoint (interior E) Eᶜ := by
    apply Set.disjoint_left.mpr
    intro x hx hxE
    exact hxE (interior_subset hx)
  have hint : interior E ⊆ A ∪ B := by
    rw [hcover']
    exact Set.subset_union_left
  have hstep (X Y : Set ℂ) (hX : IsConnected X) (hXY : Disjoint X Y)
      (hcov : X ∪ Y = interior E ∪ Eᶜ) (hsub : interior E ⊆ X) : Y = Eᶜ := by
    have hXcover : X ⊆ interior E ∪ Eᶜ := by
      rw [← hcov]
      exact Set.subset_union_left
    have hXside := IsPreconnected.subset_or_subset isOpen_interior hE.isOpen_compl
      hdis hXcover hX.isPreconnected
    have hXint : X ⊆ interior E := by
      rcases hXside with h | h
      · exact h
      · obtain ⟨x, hx⟩ := hInterior.nonempty
        exact False.elim ((h (hsub hx)) (interior_subset hx))
    apply Set.Subset.antisymm
    · intro x hxY
      have hx : x ∈ interior E ∪ Eᶜ := by
        rw [← hcov]
        exact Or.inr hxY
      rcases hx with hxI | hxE
      · exact False.elim ((Set.disjoint_left.mp hXY) (hsub hxI) hxY)
      · exact hxE
    · intro x hxE
      have hx : x ∈ X ∪ Y := by
        rw [hcov]
        exact Or.inr hxE
      rcases hx with hxX | hxY
      · exact False.elim (hxE (interior_subset (hXint hxX)))
      · exact hxY
  rcases IsPreconnected.subset_or_subset hA hB hAB hint hInterior.isPreconnected with h | h
  · rw [← hstep A B hAc hAB hcover' h]
    exact hBc
  · have hcov : B ∪ A = interior E ∪ Eᶜ := by simpa [Set.union_comm] using hcover'
    rw [← hstep B A hBc hAB.symm hcov h]
    exact hAc

/-- Inversion sends the exterior of a compact set, together with infinity, to an open set. -/
theorem isOpen_inverted_exterior {E : Set ℂ} (hE : IsCompact E) {p : ℂ}
    (hp : p ∈ interior E) :
    IsOpen ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ) := by
  have hpE : p ∈ E := interior_subset hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hE.isBounded
  let M : ℝ := C + ‖p‖ + 1
  have hM : 0 < M := by
    have := hC p hpE
    dsimp [M]
    have := norm_nonneg p
    linarith
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  by_cases hw0 : w = 0
  · subst w
    have hball : Metric.ball (0 : ℂ) M⁻¹ ⊆
        ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ) := by
      intro v hv
      by_cases hv0 : v = 0
      · exact Or.inl (Set.mem_singleton_iff.mpr hv0)
      · have hvnorm : ‖v‖ < M⁻¹ := by simpa [Metric.mem_ball] using hv
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hlarge : M < ‖v‖⁻¹ := by
          have := (inv_lt_inv₀ (inv_pos.mpr hM) hvpos).2 hvnorm
          simpa using this
        have hout : p + v⁻¹ ∈ Eᶜ := by
          intro hmem
          have hbound := hC (p + v⁻¹) hmem
          have htri : ‖v⁻¹‖ ≤ ‖p + v⁻¹‖ + ‖p‖ := by
            have := norm_sub_le (p + v⁻¹) p
            simpa using this
          rw [norm_inv] at htri
          dsimp [M] at hlarge
          linarith
        exact Or.inr ⟨p + v⁻¹, hout, by simp⟩
    exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.mpr hM)) hball
  · have hwout : p + w⁻¹ ∈ Eᶜ := by
      rcases hw with hw | ⟨z, hz, rfl⟩
      · exact (hw0 (Set.mem_singleton_iff.mp hw)).elim
      · simpa [add_comm] using hz
    have hc : ContinuousAt (fun v : ℂ => p + v⁻¹) w :=
      continuousAt_const.add (continuousAt_id.inv₀ hw0)
    have hnear := hc (hE.isClosed.isOpen_compl.mem_nhds hwout)
    have hnonzero : {0}ᶜ ∈ 𝓝 w := isOpen_compl_singleton.mem_nhds hw0
    filter_upwards [hnear, hnonzero] with v hv hv0
    exact Or.inr ⟨p + v⁻¹, hv, by simp⟩

/-- The image of an exterior under inversion about an interior point lies in a ball. -/
theorem inverted_exterior_subset_ball {E : Set ℂ} {p : ℂ} (hp : p ∈ interior E) :
    ∃ R : ℝ, ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ) ⊆ Metric.ball 0 R := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  refine ⟨ε⁻¹ + 1, ?_⟩
  intro w hw
  rcases hw with hw | ⟨z, hz, rfl⟩
  · have hw0 : w = 0 := Set.mem_singleton_iff.mp hw
    subst w
    have hR : 0 < ε⁻¹ + 1 := add_pos (inv_pos.mpr hε) zero_lt_one
    simpa [Metric.mem_ball] using hR
  · have hd : ε ≤ dist z p := by
      apply le_of_not_gt
      intro hdist
      have hzball : z ∈ Metric.ball p ε := Metric.mem_ball.mpr hdist
      exact hz (interior_subset (hball hzball))
    have hnorm : ε ≤ ‖z - p‖ := by simpa [dist_eq_norm] using hd
    have hinv : ‖z - p‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hnorm
    have hlt : ‖z - p‖⁻¹ < ε⁻¹ + 1 := lt_of_le_of_lt hinv (lt_add_one _)
    simpa [Metric.mem_ball, dist_zero_right, norm_inv] using hlt

/-- Inversion and adjoining its image of infinity preserve connectedness of a connected
exterior when the inverted set is open. -/
theorem isConnected_inverted_exterior {E : Set ℂ} {p : ℂ} (hp : p ∈ E)
    (hEc : IsConnected Eᶜ) (ho : IsOpen ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ)) :
    IsConnected ({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ) := by
  let I : Set ℂ := (fun z : ℂ => (z - p)⁻¹) '' Eᶜ
  have hcont : ContinuousOn (fun z : ℂ => (z - p)⁻¹) Eᶜ := by
    intro z hz
    have hne : z - p ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      subst z
      exact hz hp
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt
  have hconn : IsConnected I := hEc.image _ hcont
  have hzero : (0 : ℂ) ∈ closure I := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hpre := preperfect_iff_nhds.mp ho.preperfect
    obtain ⟨v, ⟨hvV, hvU⟩, hvne⟩ := hpre 0 (by simp) V hV
    have hvI : v ∈ I := by
      rcases hvU with hv0 | hvI
      · exact (hvne (Set.mem_singleton_iff.mp hv0)).elim
      · exact hvI
    exact ⟨v, hvV, hvI⟩
  apply hconn.subset_closure
  · intro x hx
    exact Or.inr hx
  · intro x hx
    rcases hx with hx0 | hxI
    · have : x = 0 := Set.mem_singleton_iff.mp hx0
      simpa [this] using hzero
    · exact subset_closure hxI

/-- Away from zero, inversion identifies the complement of the inverted exterior
with the image of the original set with the center removed. -/
theorem compl_inverted_exterior_eq_image (E : Set ℂ) (p : ℂ) :
    (({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ)ᶜ) =
      (fun z : ℂ => (z - p)⁻¹) '' (E \ {p}) := by
  ext w
  constructor
  · intro hw
    have hw0 : w ≠ 0 := by
      intro h
      apply hw
      exact Or.inl (Set.mem_singleton_iff.mpr h)
    have hwE : p + w⁻¹ ∈ E := by
      by_contra hn
      apply hw
      exact Or.inr ⟨p + w⁻¹, hn, by simp⟩
    refine ⟨p + w⁻¹, ⟨hwE, ?_⟩, by simp⟩
    simp only [Set.mem_singleton_iff]
    intro heq
    have : w⁻¹ = 0 := by
      have := congrArg (fun x : ℂ => x - p) heq
      simpa using this
    exact (inv_ne_zero hw0) this
  · rintro ⟨z, ⟨hzE, hzp⟩, rfl⟩
    intro hw
    rcases hw with hw0 | ⟨y, hyE, hy⟩
    · have hz0 : z - p ≠ 0 := sub_ne_zero.mpr (by simpa using hzp)
      exact (inv_ne_zero hz0) (Set.mem_singleton_iff.mp hw0)
    · have hyz : y = z := by
        apply sub_left_injective (b := p)
        have hh := congrArg (fun x : ℂ => x⁻¹) hy
        simpa using hh
      apply hyE
      simpa [hyz] using hzE

/-- Once the punctured interior is connected, inversion carries the punctured
filled set to a connected complement. -/
theorem connected_compl_inverted_of_punctured_interior {E : Set ℂ} {p : ℂ}
    (hp : p ∈ interior E) (hE : E = closure (interior E))
    (hpunct : IsConnected (interior E \ {p})) :
    IsConnected (({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ)ᶜ) := by
  have hpclose : p ∈ closure (interior E \ {p}) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, ⟨hyU, hyI⟩, hyne⟩ :=
      preperfect_iff_nhds.mp isOpen_interior.preperfect p hp U hU
    exact ⟨y, hyU, hyI, by simpa using hyne⟩
  have hI : interior E ⊆ closure (interior E \ {p}) := by
    intro x hx
    by_cases h : x = p
    · simpa [h] using hpclose
    · exact subset_closure ⟨hx, by simpa using h⟩
  have hEc : E \ {p} ⊆ closure (interior E \ {p}) := by
    intro x hx
    have hclos := closure_mono hI
    have hxE : x ∈ closure (interior E) := by simpa [← hE] using hx.1
    simpa only [closure_closure] using hclos hxE
  have hconn : IsConnected (E \ {p}) := hpunct.subset_closure
    (fun x hx => ⟨interior_subset hx.1, hx.2⟩) hEc
  have hcont : ContinuousOn (fun z : ℂ => (z - p)⁻¹) (E \ {p}) := by
    intro z hz
    have hne : z - p ≠ 0 := sub_ne_zero.mpr (by simpa using hz.2)
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt
  rw [compl_inverted_exterior_eq_image]
  exact hconn.image _ hcont

/-- The complement of the inverted exterior is the connected image of the filled set
with the inversion center removed. -/
theorem isConnected_compl_inverted_exterior {E : Set ℂ} {p : ℂ}
    (hp : p ∈ interior E) (hE : E = closure (interior E))
    (hInterior : IsConnected (interior E)) :
    IsConnected (({0} ∪ (fun z : ℂ => (z - p)⁻¹) '' Eᶜ)ᶜ) := by
  exact connected_compl_inverted_of_punctured_interior hp hE
    (punctured_complex_domain_isConnected isOpen_interior hInterior hp)

/-- A bounded planar domain with connected complement is simply connected. -/
theorem isSimplyConnected_of_bounded_connected_compl {U : Set ℂ} (ho : IsOpen U)
    (hU : IsConnected U) (hbounded : ∃ R : ℝ, U ⊆ Metric.ball 0 R)
    (hcompl : IsConnected Uᶜ) : IsSimplyConnected U := by
  exact simplyConnected_of_bounded_connected_complement_grid ho hU hbounded hcompl

#print axioms isConnected_compl_inverted_exterior

end RigidityBubbles
