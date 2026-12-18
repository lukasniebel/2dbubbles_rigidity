module

public import RigidityBubbles.Topology.PlanarSimplyConnected
public import Mathlib.Analysis.Convex.MetricSpace
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Subpath

/-! Small chords of a curve with positive clearance lie in its domain. -/

@[expose] public section

open Set

namespace RigidityBubbles

/-- Uniform continuity and clearance give a single mesh size such that each
chord between sufficiently nearby parameter values remains in the domain. -/
theorem compact_curve_small_chords {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → ℂ} {U : Set ℂ} (hf : Continuous f) (hU : IsOpen U)
    (hsub : Set.range f ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ →
      segment ℝ (f x) (f y) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := compact_range_uniform_clearance hf hU hsub
  obtain ⟨δ, hδ, hdist⟩ :=
    (Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)) ε hε
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  apply Set.Subset.trans ?_ (hball x)
  apply (convex_ball (f x) ε).segment_subset
  · exact Metric.mem_ball_self hε
  · simpa [Metric.mem_ball, dist_comm] using hdist hxy

/-- Paths in a common convex subset of the domain are homotopic relative to
both endpoints, through paths in the domain. -/
theorem paths_homotopic_of_convex_container {U C : Set ℂ} (hC : Convex ℝ C)
    (hCU : C ⊆ U) {a b : U} (p q : Path a b)
    (hp : ∀ t, (p t : ℂ) ∈ C) (hq : ∀ t, (q t : ℂ) ∈ C) :
    p.Homotopic q := by
  let aC : C := ⟨a, by simpa using hp 0⟩
  let bC : C := ⟨b, by simpa using hp 1⟩
  let pC : Path aC bC := {
    toFun := fun t => ⟨p t, hp t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := by exact Subtype.ext (congrArg (fun z : U => (z : ℂ)) p.source)
    target' := by exact Subtype.ext (congrArg (fun z : U => (z : ℂ)) p.target) }
  let qC : Path aC bC := {
    toFun := fun t => ⟨q t, hq t⟩
    continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
    source' := by exact Subtype.ext (congrArg (fun z : U => (z : ℂ)) q.source)
    target' := by exact Subtype.ext (congrArg (fun z : U => (z : ℂ)) q.target) }
  let : ContractibleSpace C := hC.contractibleSpace ⟨a, aC.property⟩
  let inclusion : C(C, U) := ⟨fun z => ⟨z, hCU z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have h := (SimplyConnectedSpace.paths_homotopic pC qC).map inclusion
  convert h using 1 <;> apply Path.ext <;> funext t <;> rfl

/-- Replacing each subpath of a finite subdivision by a path in a common
convex container preserves the homotopy class relative to the endpoints. -/
theorem concat_homotopic_subpath_of_convex_containers {U : Set ℂ} {a b : U}
    (γ : Path a b) {n : ℕ} (t : Fin (n + 1) → unitInterval)
    (q : (k : Fin n) → Path (γ (t k.castSucc)) (γ (t k.succ)))
    (C : Fin n → Set ℂ) (hconv : ∀ k, Convex ℝ (C k))
    (hsub : ∀ k, C k ⊆ U)
    (hp : ∀ k s, ((γ.subpath (t k.castSucc) (t k.succ)) s : ℂ) ∈ C k)
    (hq : ∀ k s, (q k s : ℂ) ∈ C k) :
    (Path.concat (γ ∘ t) q).Homotopic (γ.subpath (t 0) (t (Fin.last n))) := by
  apply Path.Homotopic.trans ?_ (Path.Homotopic.concat_subpath γ t)
  apply Path.Homotopic.concat_hcomp
  intro k
  exact paths_homotopic_of_convex_container (hconv k) (hsub k) (q k)
    (γ.subpath (t k.castSucc) (t k.succ)) (hq k) (hp k)

end RigidityBubbles
