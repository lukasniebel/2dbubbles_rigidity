module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-! # Square removal and loop contraction in the plane -/

@[expose] public section

noncomputable section

open Set unitInterval

namespace RigidityBubbles

/-- The normalized rectangle retracts onto its top, left and right sides by projection along rays from
the point one unit below the midpoint of the bottom side. -/
theorem exists_rectangle_retraction :
    ∃ r : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn r (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo r (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        {z | z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (|z.1| = 1 ∨ z.2 = 1)} ∧
      EqOn r id {z | z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (|z.1| = 1 ∨ z.2 = 1)} := by
  let d (z : ℝ × ℝ) : ℝ := max |z.1| ((z.2 + 1) / 2)
  let r (z : ℝ × ℝ) : ℝ × ℝ := (z.1 / d z, (z.2 + 1) / d z - 1)
  have hleft (z : ℝ × ℝ) : |z.1| ≤ d z := le_max_left _ _
  have hright (z : ℝ × ℝ) : (z.2 + 1) / 2 ≤ d z := le_max_right _ _
  have hpos (z : ℝ × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) 1) : 0 < d z := by
    have hlo : 0 ≤ z.2 := hz.1
    linarith [hright z]
  have hle (z : ℝ × ℝ) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : d z ≤ 1 := by
    change z.1 ∈ Icc (-1 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 at hz
    have hhi : z.2 ≤ 1 := hz.2.2
    exact max_le (abs_le.mpr hz.1) (by linarith)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro z hz
    have hd : Continuous d := continuous_fst.abs.max ((continuous_snd.add continuous_const).div_const _)
    have hne : d z ≠ 0 := (hpos z hz.2).ne'
    have h₁ : ContinuousAt (fun w : ℝ × ℝ => w.1 / d w) z :=
      continuous_fst.continuousAt.div hd.continuousAt hne
    have h₂ : ContinuousAt (fun w : ℝ × ℝ => (w.2 + 1) / d w) z :=
      (continuous_snd.add continuous_const).continuousAt.div hd.continuousAt hne
    exact (h₁.prodMk (h₂.sub continuousAt_const)).continuousWithinAt
  · intro z hz
    have hd := hpos z hz.2
    have hylo : 0 ≤ z.2 := hz.2.1
    have hx := abs_le.mp (hleft z)
    change ((z.1 / d z ∈ Icc (-1 : ℝ) 1) ∧
      ((z.2 + 1) / d z - 1 ∈ Icc (0 : ℝ) 1)) ∧
      (|z.1 / d z| = 1 ∨ (z.2 + 1) / d z - 1 = 1)
    refine ⟨⟨⟨(le_div_iff₀ hd).2 (by linarith [hx.1]),
      (div_le_iff₀ hd).2 (by simpa using hx.2)⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · have h : 1 ≤ (z.2 + 1) / d z := (le_div_iff₀ hd).2 (by linarith [hle z hz])
      linarith
    · have h : (z.2 + 1) / d z ≤ 2 := (div_le_iff₀ hd).2 (by linarith [hright z])
      linarith
    · rcases le_total |z.1| ((z.2 + 1) / 2) with h | h
      · right
        have hd' : d z = (z.2 + 1) / 2 := max_eq_right h
        have hquot : (z.2 + 1) / d z = 2 := (div_eq_iff hd.ne').2 (by linarith)
        linarith
      · left
        rw [abs_div, abs_of_pos hd, show d z = |z.1| from max_eq_left h, div_self]
        simpa [show d z = |z.1| from max_eq_left h] using hd.ne'
  · rintro z ⟨hz, hx | hy⟩
    · have hd : d z = 1 := le_antisymm (hle z hz) (hx ▸ hleft z)
      simp [r, hd]
    · have hd : d z = 1 := le_antisymm (hle z hz) (by linarith [hright z])
      simp [r, hd]

/-- Glue maps on closed pieces when they agree on the overlap. -/
theorem exists_map_on_closed_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {T : Set Y} {f g : X → Y} (hA : IsClosed A) (hB : IsClosed B)
    (hf : ContinuousOn f A) (hg : ContinuousOn g B) (hfT : MapsTo f A T)
    (hgT : MapsTo g B T) (heq : EqOn f g (A ∩ B)) :
    ∃ F : X → Y, ContinuousOn F (A ∪ B) ∧ MapsTo F (A ∪ B) T ∧
      EqOn F f A ∧ EqOn F g B := by
  classical
  let F := A.piecewise f g
  have hFA : EqOn F f A := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hFB : EqOn F g B := by
    intro x hx
    by_cases ha : x ∈ A
    · exact (hFA ha).trans (heq ⟨ha, hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ ha
  refine ⟨F, (hf.congr hFA).union_of_isClosed (hg.congr hFB) hA hB, ?_, hFA, hFB⟩
  rintro x (hx | hx)
  · rw [hFA hx]
    exact hfT hx
  · rw [hFB hx]
    exact hgT hx

/-- A retraction of one closed piece extends by the identity to the other closed piece
when their overlap lies in the fixed part. -/
theorem extend_closed_piece_retraction {X : Type*} [TopologicalSpace X]
    {A B T : Set X} {r : X → X} (hA : IsClosed A) (hB : IsClosed B)
    (hTB : T ⊆ B) (hfix : EqOn r id T) (hr : ContinuousOn r B) (hrT : MapsTo r B T)
    (hAB : A ∩ B ⊆ T) :
    ∃ R : X → X, ContinuousOn R (A ∪ B) ∧ MapsTo R (A ∪ B) (A ∪ T) ∧ EqOn R id (A ∪ T) := by
  obtain ⟨R, hR, hRT, hRA, hRB⟩ := exists_map_on_closed_union (T := A ∪ T) hA hB continuous_id.continuousOn hr
    (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (hrT hx)) (fun _ hx => (hfix (hAB hx)).symm)
  refine ⟨R, hR, hRT, ?_⟩
  rintro x (hx | hx)
  · exact hRA hx
  · exact (hRB (hTB hx)).trans (hfix hx)

/-- Transport a retraction of one closed piece along an ambient homeomorphism. -/
theorem transport_cell_retraction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {B T : Set X} {r : X → X}
    (hr : ContinuousOn r B) (hrT : MapsTo r B T) (hrfix : EqOn r id T) :
    ∃ R : Y → Y, ContinuousOn R (e '' B) ∧ MapsTo R (e '' B) (e '' T) ∧ EqOn R id (e '' T) := by
  let R := e ∘ r ∘ e.symm
  have hsymm : MapsTo e.symm (e '' B) B := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  refine ⟨R, e.continuous.comp_continuousOn (hr.comp e.symm.continuous.continuousOn hsymm), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨r x, hrT hx, by simp [R]⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hrx : r x = x := hrfix hx
    simp [R, hrx]

/-- A continuous map into a path connected set extends over an attached closed interval whose
only possible intersections with its previous domain are the two assigned endpoints. -/
theorem extend_map_over_closed_interval {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {U : Set Y} {f : X → Y} (hA : IsClosed A) (hB : IsClosed B)
    (e : unitInterval ≃ₜ B) (h₀ : (e 0 : X) ∈ A) (h₁ : (e 1 : X) ∈ A)
    (hmeet : A ∩ B ⊆ {(e 0 : X), (e 1 : X)})
    (hf : ContinuousOn f A) (hfU : MapsTo f A U) (hU : IsPathConnected U) :
    ∃ F : X → Y, ContinuousOn F (A ∪ B) ∧ MapsTo F (A ∪ B) U ∧ EqOn F f A := by
  classical
  obtain ⟨p, hp⟩ := hU.joinedIn _ (hfU h₀) _ (hfU h₁)
  let g (x : X) : Y := if hx : x ∈ B then p (e.symm ⟨x, hx⟩) else f x
  have hgB (x : B) : g x = p (e.symm x) := by simp [g, x.property]
  have hg : ContinuousOn g B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : B => g x)
    simp_rw [hgB]
    exact p.continuous.comp e.symm.continuous
  have hgU : MapsTo g B U := by
    intro x hx
    rw [hgB ⟨x, hx⟩]
    exact hp _
  have heq : EqOn f g (A ∩ B) := by
    intro x hx
    have hx' := hmeet hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl
    · rw [hgB (e 0), e.symm_apply_apply, p.source]
    · rw [hgB (e 1), e.symm_apply_apply, p.target]
  obtain ⟨F, hF, hFU, hFA, _⟩ := exists_map_on_closed_union hA hB hf hg hfU hgU heq
  exact ⟨F, hF, hFU, hFA⟩

/-- In a finite closed cover of a connected set, the pieces meeting that set are mutually
reachable if intersecting traces can be joined by the chosen adjacency relation. -/
theorem finite_closed_cover_reachable {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {K : Set X} (hK : IsPreconnected K) (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (hcover : K ⊆ ⋃ i, C i) (adj : ι → ι → Prop)
    (hbridge : ∀ i j, (K ∩ (C i ∩ C j)).Nonempty → Relation.ReflTransGen adj i j)
    {b i : ι} (hb : (K ∩ C b).Nonempty) (hi : (K ∩ C i).Nonempty) :
    Relation.ReflTransGen adj b i := by
  classical
  by_contra hbad
  let A := ⋃ j : {j // Relation.ReflTransGen adj b j}, C j
  let B := ⋃ j : {j // ¬ Relation.ReflTransGen adj b j}, C j
  have hA : IsClosed A := isClosed_iUnion_of_finite (fun j => hC j)
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun j => hC j)
  have hdis (x : X) (hx : x ∈ K) (ha : x ∈ A) (hb' : x ∈ B) : False := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp ha
    obtain ⟨c, hc⟩ := mem_iUnion.mp hb'
    exact c.2 (a.2.trans (hbridge a c ⟨x, hx, ha, hc⟩))
  have hcov (x : X) (hx : x ∈ K) : x ∈ A ∪ B := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
    by_cases h : Relation.ReflTransGen adj b j
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
  have hcov' : K ⊆ Bᶜ ∪ Aᶜ := by
    intro x hx
    rcases hcov x hx with ha | hb'
    · exact Or.inl (fun hb' => hdis x hx ha hb')
    · exact Or.inr (fun ha => hdis x hx ha hb')
  obtain ⟨x, hxK, hx⟩ := hb
  obtain ⟨y, hyK, hy⟩ := hi
  have hxA : x ∈ A := mem_iUnion.mpr ⟨⟨b, .refl⟩, hx⟩
  have hyB : y ∈ B := mem_iUnion.mpr ⟨⟨i, hbad⟩, hy⟩
  obtain ⟨z, hzK, hzBn, hzAn⟩ := hK Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl hcov'
    ⟨x, hxK, fun hxB => hdis x hxK hxA hxB⟩ ⟨y, hyK, fun hyA => hdis y hyK hyA hyB⟩
  exact (hcov z hzK).elim hzAn hzBn

/-- An adjacency chain from a processed point to an unprocessed point has a first crossing. -/
theorem exists_crossing_of_reflTransGen {ι : Type*} {adj : ι → ι → Prop} {A : Set ι}
    {b i : ι} (h : Relation.ReflTransGen adj b i) (hb : b ∈ A) (hi : i ∉ A) :
    ∃ j ∈ A, ∃ k ∉ A, adj j k := by
  induction h with
  | refl => exact (hi hb).elim
  | @tail j k _ hjk ih =>
    by_cases hj : j ∈ A
    · exact ⟨j, hj, k, hi, hjk⟩
    · exact ih hj

/-- A finite collection of closed intervals attached along its endpoints admits an
extension of the existing map into a path connected space. -/
theorem extend_map_over_closed_intervals {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [DecidableEq ι]
    {A : Set X} {U : Set Y} {f : X → Y} (hA : IsClosed A)
    (B : ι → Set X) (hB : ∀ i, IsClosed (B i)) (e : ∀ i, unitInterval ≃ₜ B i)
    (h₀ : ∀ i, (e i 0 : X) ∈ A) (h₁ : ∀ i, (e i 1 : X) ∈ A)
    (hmeet : ∀ i, A ∩ B i ⊆ {(e i 0 : X), (e i 1 : X)})
    (hpair : ∀ i j, j ≠ i → B j ∩ B i ⊆ {(e i 0 : X), (e i 1 : X)})
    (hf : ContinuousOn f A) (hfU : MapsTo f A U) (hU : IsPathConnected U) (s : Finset ι) :
    ∃ F : X → Y, ContinuousOn F (A ∪ ⋃ i ∈ s, B i) ∧
      MapsTo F (A ∪ ⋃ i ∈ s, B i) U ∧ EqOn F f A := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨f, by simpa using hf, by simpa using hfU, fun _ _ => rfl⟩
  | @insert i s his ih =>
    obtain ⟨g, hg, hgU, hgA⟩ := ih
    let D := A ∪ ⋃ j ∈ s, B j
    have hD : IsClosed D := hA.union (isClosed_biUnion_finset (fun j _ => hB j))
    have hDi : D ∩ B i ⊆ {(e i 0 : X), (e i 1 : X)} := by
      rintro x ⟨hx, hxi⟩
      rcases hx with hx | hx
      · exact hmeet i ⟨hx, hxi⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        obtain ⟨hjs, hxj⟩ := mem_iUnion.mp hj
        exact hpair i j (fun h => his (h ▸ hjs)) ⟨hxj, hxi⟩
    obtain ⟨F, hF, hFU, hFg⟩ := extend_map_over_closed_interval hD (hB i) (e i)
      (Or.inl (h₀ i)) (Or.inl (h₁ i)) hDi hg hgU hU
    have hset : A ∪ ⋃ j ∈ insert i s, B j = D ∪ B i := by
      ext x
      simp only [D, mem_union, mem_iUnion, Finset.mem_insert]
      aesop
    refine ⟨F, ?_, ?_, fun x hx => (hFg (Or.inl hx)).trans (hgA hx)⟩
    · rw [hset]
      exact hF
    · rw [hset]
      exact hFU

/-- Starting from the stage that contains no bad cells, extend a map back through a valid
removal order. The given retractions fix the part on which the map must stay unchanged. -/
theorem extend_map_via_cell_peeling {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq ι] (stage : Finset ι → Set X) (bad : Finset ι) {G : Set X} {U : Set Y}
    {g : X → Y} (hg : ContinuousOn g (stage ∅)) (hgU : MapsTo g (stage ∅) U)
    (hpeel : ∀ A ⊆ bad, A.Nonempty → ∃ i ∈ A, ∃ r : X → X,
      ContinuousOn r (stage A) ∧ MapsTo r (stage A) (stage (A.erase i)) ∧ EqOn r id G) :
    ∃ F : X → Y, ContinuousOn F (stage bad) ∧ MapsTo F (stage bad) U ∧ EqOn F g G := by
  have aux (A : Finset ι) (hA : A ⊆ bad) :
      ∃ F : X → Y, ContinuousOn F (stage A) ∧ MapsTo F (stage A) U ∧ EqOn F g G := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases he : A = ∅
      · subst A
        exact ⟨g, hg, hgU, fun _ _ => rfl⟩
      · obtain ⟨i, hi, r, hr, hrA, hrG⟩ := hpeel A hA (Finset.nonempty_iff_ne_empty.mpr he)
        obtain ⟨F, hF, hFU, hFG⟩ := ih _ (Finset.erase_ssubset hi)
          ((Finset.erase_subset i A).trans hA)
        refine ⟨F ∘ r, hF.comp hr hrA, hFU.comp hrA, ?_⟩
        intro x hx
        change F (r x) = g x
        rw [show r x = x from hrG hx]
        exact hFG hx
  exact aux bad (fun _ hx => hx)

/-- Compose finitely many successive retractions while preserving their common fixed set. -/
theorem compose_cell_retractions {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (n : ℕ)
    (G : Set X) (hstep : ∀ i < n, ∃ r : X → X,
      ContinuousOn r (S i) ∧ MapsTo r (S i) (S (i + 1)) ∧ EqOn r id G) :
    ∃ r : X → X, ContinuousOn r (S 0) ∧ MapsTo r (S 0) (S n) ∧ EqOn r id G := by
  suffices reach : ∀ i ≤ n, ∃ r : X → X,
      ContinuousOn r (S 0) ∧ MapsTo r (S 0) (S i) ∧ EqOn r id G from reach n le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨id, continuous_id.continuousOn, fun _ hx => hx, fun _ _ => rfl⟩
  | succ i ih =>
    intro hi
    have hin : i < n := lt_of_lt_of_le (Nat.lt_succ_self i) hi
    obtain ⟨r, hr, hrS, hrG⟩ := ih hin.le
    obtain ⟨s, hs, hsS, hsG⟩ := hstep i hin
    refine ⟨s ∘ r, hs.comp hr hrS, hsS.comp hrS, ?_⟩
    intro x hx
    change s (r x) = x
    rw [show r x = x from hrG hx]
    exact hsG hx

/-- A map from a convex set into the desired domain contracts each loop it fixes within
that domain. -/
theorem loop_contraction_of_fixed_map {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {U Q : Set E} {a : E} (p : Path a a) (hQ : Convex ℝ Q) (hp : range p ⊆ Q)
    {f : E → E} (hf : ContinuousOn f Q) (hfU : MapsTo f Q U) (hfix : EqOn f id (range p)) :
    ∃ H : p.Homotopy (Path.refl a), ∀ t, H t ∈ U := by
  let c (t : unitInterval × unitInterval) : E :=
    (1 - (t.1 : ℝ)) • p t.2 + (t.1 : ℝ) • a
  have hpa : a ∈ range p := ⟨0, p.source⟩
  have hc : Continuous c := by
    dsimp only [c]
    fun_prop
  have hcQ (t : unitInterval × unitInterval) : c t ∈ Q :=
    hQ (hp (mem_range_self t.2)) (hp hpa) (sub_nonneg.mpr t.1.2.2) t.1.2.1 (sub_add_cancel _ _)
  have hh : Continuous (f ∘ c) :=
    continuousOn_univ.mp (hf.comp hc.continuousOn (fun t _ => hcQ t))
  refine ⟨{
    toFun := f ∘ c
    continuous_toFun := hh
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun t s hs => ?_ }, fun t => hfU (hcQ t)⟩
  · change f (c (0, t)) = p t
    simpa [c] using hfix (mem_range_self t)
  · change f (c (1, t)) = a
    simpa [c] using hfix hpa
  · rcases hs with rfl | rfl
    · change f (c (t, 0)) = p 0
      simpa [c, p.source, sub_smul] using hfix hpa
    · change f (c (t, 1)) = p 1
      simpa [c, p.target, sub_smul] using hfix hpa

end RigidityBubbles
