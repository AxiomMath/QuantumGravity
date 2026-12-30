import QG.Canonical.Evolution

/-! Gluing open common developments, compatibility under reversal, and the
local geometric suppliers used for continuation. -/

noncomputable section
open Filter
open scoped Topology Classical

namespace QG.Scalar.Geometry

open ScalarModel QG.Canonical.CommonDevelopment

private theorem inverse_fderiv {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set E} {f : E → E'} {g : E' → E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hl : Set.LeftInvOn g f U) :
    (fderiv ℝ g (f x)) ∘L (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
  have he : g ∘ f =ᶠ[𝓝 x] id := Filter.mem_of_superset (hU.mem_nhds hx) (fun _ hp => hl hp)
  exact ((hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv.symm.trans he.fderiv_eq).trans fderiv_id

/-- Reverse the spatial identification of the two initial slices. -/
def reverseSlice {O O' : Set Space3} (σ : SliceIdentification O O') : SliceIdentification O' O where
  toFun := σ.invFun
  invFun := σ.toFun
  maps := σ.invMaps
  invMaps := σ.maps
  leftInv := σ.rightInv
  rightInv := σ.leftInv
  smooth := fun n => (σ.smooth n).symm

/-- The actual complete Cauchy data match also in the opposite direction. -/
theorem reverseSlice_matches {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O')
    {σ : SliceIdentification O O'} {a b : CauchyData} (h : σ.matches a b) :
    (reverseSlice σ).matches b a := by
  intro s hs
  let r := σ.invFun s
  have hr : r ∈ O := σ.invMaps hs
  have hsr : σ.toFun r = s := σ.rightInv hs
  have hd : (fderiv ℝ σ.toFun r) ∘L (fderiv ℝ σ.invFun s) = ContinuousLinearMap.id ℝ Space3 :=
    inverse_fderiv hO' hs (((σ.smooth 1).2.contDiffAt (hO'.mem_nhds hs)).differentiableAt (by norm_num))
      (((σ.smooth 1).1.contDiffAt (hO.mem_nhds hr)).differentiableAt (by norm_num)) σ.rightInv
  have hd' (v : Space3) : fderiv ℝ σ.toFun r (fderiv ℝ σ.invFun s v) = v :=
    DFunLike.congr_fun hd v
  have hm := h r hr
  change a.scalar r = b.scalar (σ.toFun r) ∧ a.normalScalar r = b.normalScalar (σ.toFun r) ∧ _ at hm
  rw [hsr] at hm
  refine ⟨hm.1.symm, hm.2.1.symm, fun u v => ?_⟩
  obtain ⟨hm', hk'⟩ := hm.2.2 (fderiv ℝ σ.invFun s u) (fderiv ℝ σ.invFun s v)
  rw [hd', hd'] at hm' hk'
  exact ⟨hm'.symm, hk'.symm⟩

/-- An open isometry patch with inverse, scalar field, and time orientation.
The patch may be based at a later date and need not contain the initial slice. -/
structure OpenComparison (A B : Wait) where
  source : Set Four
  target : Set Four
  source_open : IsOpen source
  target_open : IsOpen target
  toFun : Four → Four
  invFun : Four → Four
  maps : Set.MapsTo toFun source target
  invMaps : Set.MapsTo invFun target source
  leftInv : Set.LeftInvOn invFun toFun source
  rightInv : Set.LeftInvOn toFun invFun target
  smooth : ∀ n : ℕ, ContDiffOn ℝ n toFun source ∧ ContDiffOn ℝ n invFun target
  carriesScalar : ∀ p ∈ source, A.scalar p = B.scalar (toFun p)
  isometry : ∀ p ∈ source, ∀ u v, metricPair (A.metric p) u v =
    metricPair (B.metric (toFun p)) (fderiv ℝ toFun p u) (fderiv ℝ toFun p v)
  future : ∀ p ∈ source, ∀ v, metricPair (A.metric p) v v < 0 →
    (0 < v.1 ↔ 0 < (fderiv ℝ toFun p v).1)

namespace OpenComparison

variable {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}

/-- Restrict attention to the open isometry data carried by a comparison. -/
def ofIdentification (F : Identification A B σ) : OpenComparison A B where
  source := F.source
  target := F.target
  source_open := F.source_domain.isOpen
  target_open := F.target_domain.isOpen
  toFun := F.toFun
  invFun := F.invFun
  maps := F.maps
  invMaps := F.invMaps
  leftInv := F.leftInv
  rightInv := F.rightInv
  smooth := F.smooth
  carriesScalar := F.carriesScalar
  isometry := F.isometry
  future := F.future

/-- An open patch is a comparison of the original waits if its regions are
subdevelopments and it extends the spatial identification. -/
def toIdentification (P : OpenComparison A B)
    (hS : IsSubdevelopment A O P.source) (hT : IsSubdevelopment B O' P.target)
    (hσ : ∀ r ∈ O, P.toFun (A.time,r) = (B.time,σ.toFun r)) : Identification A B σ where
  source := P.source
  target := P.target
  source_domain := hS
  target_domain := hT
  toFun := P.toFun
  invFun := P.invFun
  maps := P.maps
  invMaps := P.invMaps
  leftInv := P.leftInv
  rightInv := P.rightInv
  onSlice := hσ
  smooth := P.smooth
  carriesScalar := P.carriesScalar
  isometry := P.isometry
  future := P.future

private theorem derivative_rightInv (P : OpenComparison A B) {p : Four} (hp : p ∈ P.target) (v : Four) :
    fderiv ℝ P.toFun (P.invFun p) (fderiv ℝ P.invFun p v) = v := by
  have hd := inverse_fderiv P.target_open hp
    (((P.smooth 1).2.contDiffAt (P.target_open.mem_nhds hp)).differentiableAt (by norm_num))
    (((P.smooth 1).1.contDiffAt (P.source_open.mem_nhds (P.invMaps hp))).differentiableAt (by norm_num))
    P.rightInv
  exact DFunLike.congr_fun hd v

/-- Reversing an open comparison preserves the scalar, metric and future cone. -/
def symm (P : OpenComparison A B) : OpenComparison B A where
  source := P.target
  target := P.source
  source_open := P.target_open
  target_open := P.source_open
  toFun := P.invFun
  invFun := P.toFun
  maps := P.invMaps
  invMaps := P.maps
  leftInv := P.rightInv
  rightInv := P.leftInv
  smooth := fun n => (P.smooth n).symm
  carriesScalar := fun p hp => by
    simpa only [P.rightInv hp] using (P.carriesScalar _ (P.invMaps hp)).symm
  isometry := fun p hp u v => by
    simpa only [P.rightInv hp, P.derivative_rightInv hp] using
      (P.isometry _ (P.invMaps hp) (fderiv ℝ P.invFun p u) (fderiv ℝ P.invFun p v)).symm
  future := fun p hp v hv => by
    have he := P.isometry _ (P.invMaps hp) (fderiv ℝ P.invFun p v) (fderiv ℝ P.invFun p v)
    rw [P.rightInv hp, P.derivative_rightInv hp] at he
    simpa only [P.derivative_rightInv hp] using
      (P.future _ (P.invMaps hp) (fderiv ℝ P.invFun p v) (he ▸ hv)).symm

end OpenComparison

/-- Reverse a comparison at the original marked slices. -/
def reverseIdentification {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) : Identification B A (reverseSlice σ) :=
  (OpenComparison.ofIdentification F).symm.toIdentification F.target_domain F.source_domain
    (fun s hs => by
      have ho := F.onSlice (σ.invFun s) (σ.invMaps hs)
      rw [σ.rightInv hs] at ho
      change F.invFun (B.time,s) = (A.time, σ.invFun s)
      rw [← ho]
      exact F.leftInv (F.source_domain.slice _ (σ.invMaps hs)))

/-- Agreement of the two point maps on their corresponding overlaps. -/
def OpenComparison.Compatible {A B : Wait} (P Q : OpenComparison A B) : Prop :=
  Set.EqOn P.toFun Q.toFun (P.source ∩ Q.source) ∧
    Set.EqOn P.invFun Q.invFun (P.target ∩ Q.target)

private theorem OpenComparison.compatible_refl {A B : Wait} (P : OpenComparison A B) :
    P.Compatible P := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem OpenComparison.compatible_symm {A B : Wait} {P Q : OpenComparison A B}
    (h : P.Compatible Q) : Q.Compatible P :=
  ⟨fun _ hp => (h.1 ⟨hp.2,hp.1⟩).symm, fun _ hp => (h.2 ⟨hp.2,hp.1⟩).symm⟩

/-- Forward overlap consistency for the data on the marked slices. -/
def ForwardConsistency (A B : Wait) {O O' : Set Space3} (σ : SliceIdentification O O') : Prop :=
  ∀ F G : Identification A B σ, Set.EqOn F.toFun G.toFun (F.source ∩ G.source)

/-- Forward overlap consistency in the reverse ordering supplies exactly the
inverse overlap consistency required for gluing. -/
theorem compatible_of_forward {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (h : ForwardConsistency A B σ) (hrev : ForwardConsistency B A (reverseSlice σ))
    (F G : Identification A B σ) : (OpenComparison.ofIdentification F).Compatible (.ofIdentification G) :=
  ⟨h F G, hrev (reverseIdentification F) (reverseIdentification G)⟩

private def gluedFun {ι : Type*} (U : ι → Set Four) (f : ι → Four → Four) (x : Four) : Four :=
  if h : ∃ i, x ∈ U i then f h.choose x else 0

private theorem gluedFun_apply {ι : Type*} {U : ι → Set Four} {f : ι → Four → Four}
    (h : ∀ i j, Set.EqOn (f i) (f j) (U i ∩ U j)) {i : ι} {x : Four} (hx : x ∈ U i) :
    gluedFun U f x = f i x := by
  have he : ∃ j, x ∈ U j := ⟨i,hx⟩
  rw [gluedFun, dite_eq_left he]
  exact h he.choose i ⟨he.choose_spec,hx⟩

private theorem gluedFun_contDiffOn {ι : Type*} {U : ι → Set Four} {f : ι → Four → Four} {n : ℕ}
    (ho : ∀ i, IsOpen (U i)) (hs : ∀ i, ContDiffOn ℝ n (f i) (U i))
    (h : ∀ i j, Set.EqOn (f i) (f j) (U i ∩ U j)) :
    ContDiffOn ℝ n (gluedFun U f) (⋃ i, U i) := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have he : gluedFun U f =ᶠ[𝓝 x] f i := Filter.mem_of_superset ((ho i).mem_nhds hi) (fun _ hp => gluedFun_apply h hp)
  exact (((hs i).contDiffAt (ho i |>.mem_nhds hi)).congr_of_eventuallyEq he).contDiffWithinAt

/-- Glue any family of mutually compatible open comparison maps. -/
def OpenComparison.glue {A B : Wait} {ι : Type*} (P : ι → OpenComparison A B)
    (h : ∀ i j, (P i).Compatible (P j)) : OpenComparison A B where
  source := ⋃ i, (P i).source
  target := ⋃ i, (P i).target
  source_open := isOpen_iUnion fun i => (P i).source_open
  target_open := isOpen_iUnion fun i => (P i).target_open
  toFun := gluedFun (fun i => (P i).source) (fun i => (P i).toFun)
  invFun := gluedFun (fun i => (P i).target) (fun i => (P i).invFun)
  maps := fun _ hp => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [gluedFun_apply (fun i j => (h i j).1) hi]
    exact Set.mem_iUnion_of_mem i ((P i).maps hi)
  invMaps := fun _ hp => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [gluedFun_apply (fun i j => (h i j).2) hi]
    exact Set.mem_iUnion_of_mem i ((P i).invMaps hi)
  leftInv := fun _ hp => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [gluedFun_apply (fun i j => (h i j).1) hi,
      gluedFun_apply (fun i j => (h i j).2) ((P i).maps hi)]
    exact (P i).leftInv hi
  rightInv := fun _ hp => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [gluedFun_apply (fun i j => (h i j).2) hi,
      gluedFun_apply (fun i j => (h i j).1) ((P i).invMaps hi)]
    exact (P i).rightInv hi
  smooth := fun n => ⟨gluedFun_contDiffOn (fun i => (P i).source_open)
    (fun i => ((P i).smooth n).1) (fun i j => (h i j).1),
    gluedFun_contDiffOn (fun i => (P i).target_open) (fun i => ((P i).smooth n).2) (fun i j => (h i j).2)⟩
  carriesScalar := fun p hp => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [gluedFun_apply (fun i j => (h i j).1) hi]
    exact (P i).carriesScalar p hi
  isometry := fun p hp u v => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    have he : gluedFun (fun j => (P j).source) (fun j => (P j).toFun) =ᶠ[𝓝 p] (P i).toFun :=
      Filter.mem_of_superset ((P i).source_open.mem_nhds hi)
        (fun _ hx => gluedFun_apply (fun i j => (h i j).1) hx)
    rw [gluedFun_apply (fun i j => (h i j).1) hi, Filter.EventuallyEq.fderiv_eq he]
    exact (P i).isometry p hi u v
  future := fun p hp v hv => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    have he : gluedFun (fun j => (P j).source) (fun j => (P j).toFun) =ᶠ[𝓝 p] (P i).toFun :=
      Filter.mem_of_superset ((P i).source_open.mem_nhds hi)
        (fun _ hx => gluedFun_apply (fun i j => (h i j).1) hx)
    rw [Filter.EventuallyEq.fderiv_eq he]
    exact (P i).future p hi v hv

private theorem subdevelopment_iUnion {A : Wait} {O : Set Space3} {ι : Type*}
    {U : ι → Set Four} (h : ∀ i, IsSubdevelopment A O (U i)) (seed : ι) :
    IsSubdevelopment A O (⋃ i, U i) where
  isOpen := isOpen_iUnion fun i => (h i).isOpen
  inside := fun _ hp => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact (h i).inside hi
  slice := fun r hr => Set.mem_iUnion_of_mem seed ((h seed).slice r hr)
  towardsSlice := fun p hp q hq hreach => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion_of_mem i ((h i).towardsSlice p hi q hq hreach)

/-- The union of all comparisons of the marked data is itself a comparison. -/
def fullIdentification {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (seed : Identification A B σ) (h : ForwardConsistency A B σ)
    (hrev : ForwardConsistency B A (reverseSlice σ)) : Identification A B σ :=
  (OpenComparison.glue OpenComparison.ofIdentification (compatible_of_forward h hrev)).toIdentification
    (subdevelopment_iUnion (fun F => F.source_domain) seed)
    (subdevelopment_iUnion (fun F => F.target_domain) seed)
    (fun r hr => (gluedFun_apply h (seed.source_domain.slice r hr)).trans (seed.onSlice r hr))

/-- The union extends every open comparison of the marked data. -/
theorem fullIdentification_isFull {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (seed : Identification A B σ) (h : ForwardConsistency A B σ)
    (hrev : ForwardConsistency B A (reverseSlice σ)) :
    (fullIdentification seed h hrev).IsFull := by
  intro G
  exact ⟨fun _ hp => Set.mem_iUnion_of_mem G hp, fun _ hp => Set.mem_iUnion_of_mem G hp,
    fun _ hp => gluedFun_apply h hp⟩

/-- A paired limit already in the source is continued by the map itself. -/
theorem pairedLimit_of_mem_source {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) {p : ℕ → Four} {u v : Four}
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (huF : u ∈ F.source) : u ∈ F.source ∧ F.toFun u = v := by
  have hm := ((F.smooth 0).1.continuousOn u huF).continuousAt (F.source_domain.isOpen.mem_nhds huF)
  exact ⟨huF, tendsto_nhds_unique (hm.tendsto.comp hu) hv⟩

/-- A paired limit already in the target is continued by applying the local inverse. -/
theorem pairedLimit_of_mem_target {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) {p : ℕ → Four} {u v : Four}
    (hp : ∀ n, p n ∈ F.source) (hu : Tendsto p atTop (𝓝 u))
    (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v)) (hvF : v ∈ F.target) :
    u ∈ F.source ∧ F.toFun u = v := by
  have hm := ((F.smooth 0).2.continuousOn v hvF).continuousAt (F.target_domain.isOpen.mem_nhds hvF)
  have hlim : Tendsto p atTop (𝓝 (F.invFun v)) := by
    have ht := hm.tendsto.comp hv
    have he : F.invFun ∘ (F.toFun ∘ p) = p := funext fun n => F.leftInv (hp n)
    rwa [he] at ht
  have he := tendsto_nhds_unique hu hlim
  rw [he]
  exact ⟨F.invMaps hvF, F.rightInv hvF⟩

/-- The patch stays inside the original development and its causal segments
toward the marked slice stay in the union with the old comparison. -/
structure CausallyAttached (A : Wait) (O : Set Space3) (U V : Set Four) : Prop where
  inside : V ⊆ A.domain O
  towardsSlice : ∀ p ∈ V, ∀ q : Four, q.1 ∈ A.times →
    ((A.time ≤ q.1 ∧ Reaches A.metric A.times q p) ∨
      (q.1 ≤ A.time ∧ Reaches A.metric A.times p q)) → q ∈ U ∪ V

private theorem subdevelopment_union {A : Wait} {O : Set Space3} {U V : Set Four}
    (hU : IsSubdevelopment A O U) (hV : IsOpen V) (ha : CausallyAttached A O U V) :
    IsSubdevelopment A O (U ∪ V) where
  isOpen := hU.isOpen.union hV
  inside := Set.union_subset hU.inside ha.inside
  slice := fun r hr => Or.inl (hU.slice r hr)
  towardsSlice := fun p hp q hq hreach =>
    hp.elim (fun h => Or.inl (hU.towardsSlice p h q hq hreach))
      (fun h => ha.towardsSlice p h q hq hreach)

/-- A compatible patch attached causally on both sides enlarges the old comparison. -/
theorem extend_by_patch {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) (P : OpenComparison A B)
    (h : (OpenComparison.ofIdentification F).Compatible P)
    (hA : CausallyAttached A O F.source P.source)
    (hB : CausallyAttached B O' F.target P.target) :
    ∃ G : Identification A B σ, G.source = F.source ∪ P.source ∧
      G.target = F.target ∪ P.target ∧ Set.EqOn G.toFun F.toFun F.source := by
  let Q : Bool → OpenComparison A B := fun b => cond b (.ofIdentification F) P
  have hc : ∀ i j, (Q i).Compatible (Q j) := by
    intro i j
    cases i <;> cases j
    · exact P.compatible_refl
    · exact OpenComparison.compatible_symm h
    · exact h
    · exact (OpenComparison.ofIdentification F).compatible_refl
  let R := OpenComparison.glue Q hc
  have hS : R.source = F.source ∪ P.source := by
    rw [Set.union_eq_iUnion]
    change (⋃ b, (Q b).source) = _
    congr 1
    funext b
    cases b <;> rfl
  have hT : R.target = F.target ∪ P.target := by
    rw [Set.union_eq_iUnion]
    change (⋃ b, (Q b).target) = _
    congr 1
    funext b
    cases b <;> rfl
  have hF : Set.EqOn R.toFun F.toFun F.source := fun _ hp =>
    gluedFun_apply (fun i j => (hc i j).1) (i := true) hp
  exact ⟨R.toIdentification (hS ▸ subdevelopment_union F.source_domain P.source_open hA)
    (hT ▸ subdevelopment_union F.target_domain P.target_open hB)
    (fun r hr => (hF (F.source_domain.slice r hr)).trans (F.onSlice r hr)), hS, hT, hF⟩

/-- The remaining geometric extension is a local patch at exterior paired limits. -/
def BoundaryPatches {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    (F : Identification A B σ) : Prop :=
  ∀ (p : ℕ → Four) (u v : Four), (∀ n, p n ∈ F.source) →
    Tendsto p atTop (𝓝 u) → Tendsto (F.toFun ∘ p) atTop (𝓝 v) →
    u ∈ A.domain O → v ∈ B.domain O' → u ∉ F.source → v ∉ F.target →
    ∃ P : OpenComparison A B, u ∈ P.source ∧ (OpenComparison.ofIdentification F).Compatible P ∧
      CausallyAttached A O F.source P.source ∧ CausallyAttached B O' F.target P.target

/-- Interior paired limits continue a full comparison whenever the exterior
limit geometry supplies attached open patches. -/
theorem continues_of_full {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
    {F : Identification A B σ} (hF : F.IsFull) (hext : BoundaryPatches F) : F.Continues := by
  intro p u v hp hu hv huA hvB
  by_cases huF : u ∈ F.source
  · exact pairedLimit_of_mem_source F hu hv huF
  by_cases hvF : v ∈ F.target
  · exact pairedLimit_of_mem_target F hp hu hv hvF
  obtain ⟨P, huP, hc, hA, hB⟩ := hext p u v hp hu hv huA hvB huF hvF
  obtain ⟨G, hS, _, _⟩ := extend_by_patch F P hc hA hB
  have hm : u ∈ G.source := hS.symm ▸ Or.inr huP
  exact (huF ((hF G).1 hm)).elim

/-- Initial comparison, overlap consistency in both directions and local
boundary geometry suffice for agreement of the two waits. -/
theorem agrees_of_local {A B : Wait}
    (seed : ∀ O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
      σ.matches A.cauchy B.cauchy → Nonempty (Identification A B σ))
    (uniqueAB : ∀ O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
      σ.matches A.cauchy B.cauchy → ForwardConsistency A B σ)
    (uniqueBA : ∀ O' O, IsOpen O' → IsOpen O → ∀ σ : SliceIdentification O' O,
      σ.matches B.cauchy A.cauchy → ForwardConsistency B A σ)
    (boundary : ∀ O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
      σ.matches A.cauchy B.cauchy → ∀ F : Identification A B σ, F.IsFull → BoundaryPatches F) :
    Agrees A B := by
  intro O O' hO hO' σ hm
  obtain ⟨G⟩ := seed O O' hO hO' σ hm
  have h := uniqueAB O O' hO hO' σ hm
  have hrev := uniqueBA O' O hO' hO (reverseSlice σ) (reverseSlice_matches hO hO' hm)
  let F := fullIdentification G h hrev
  have hF : F.IsFull := fullIdentification_isFull G h hrev
  exact ⟨F, hF, continues_of_full hF (boundary O O' hO hO' σ hm F hF)⟩

/-- Local initial comparisons cover the marked source slice. Their causal
segments towards the two marked slices remain in the respective patches. -/
def InitialPatches {A B : Wait} {O O' : Set Space3} (σ : SliceIdentification O O') : Prop :=
  ∃ P : O → OpenComparison A B,
    (∀ r : O, (A.time, (r : Space3)) ∈ (P r).source) ∧
    (∀ i j, (P i).Compatible (P j)) ∧
    (∀ i, CausallyAttached A O ∅ (P i).source) ∧
    (∀ i, CausallyAttached B O' ∅ (P i).target) ∧
    ∀ i r, r ∈ O → (A.time, r) ∈ (P i).source →
      (P i).toFun (A.time, r) = (B.time, σ.toFun r)

/-- Gluing the initial patches gives a comparison of the whole marked slice. -/
theorem identification_of_initialPatches {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (h : InitialPatches (A := A) (B := B) σ) :
    Nonempty (Identification A B σ) := by
  obtain ⟨P, hcover, hc, hA, hB, hσ⟩ := h
  let R := OpenComparison.glue P hc
  have hsource : IsSubdevelopment A O R.source := {
    isOpen := R.source_open
    inside := fun _ hp => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact (hA i).inside hi
    slice := fun r hr => Set.mem_iUnion_of_mem (⟨r, hr⟩ : O) (hcover ⟨r, hr⟩)
    towardsSlice := fun p hp q hq hreach => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_iUnion_of_mem i (by simpa using (hA i).towardsSlice p hi q hq hreach) }
  have htarget : IsSubdevelopment B O' R.target := {
    isOpen := R.target_open
    inside := fun _ hp => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact (hB i).inside hi
    slice := fun s hs => by
      let i : O := ⟨σ.invFun s, σ.invMaps hs⟩
      have hm := (P i).maps (hcover i)
      rw [hσ i _ i.property (hcover i), σ.rightInv hs] at hm
      exact Set.mem_iUnion_of_mem i hm
    towardsSlice := fun p hp q hq hreach => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_iUnion_of_mem i (by simpa using (hB i).towardsSlice p hi q hq hreach) }
  refine ⟨R.toIdentification hsource htarget ?_⟩
  intro r hr
  let i : O := ⟨r, hr⟩
  exact (gluedFun_apply (fun i j => (hc i j).1) (hcover i)).trans (hσ i r hr (hcover i))

open scoped ContDiff
open QG.Canonical (comparisonWait comparisonTimes)

/-- Analytic and pointwise geometric facts available on each comparison wait. -/
structure SolvedWait (c : Constants) (A : Wait) : Prop where
  times_open : IsOpen A.times
  metric_smooth : ∀ i j : Index,
    ContDiffOn ℝ ∞ (fun p => A.metric p i j) (A.times ×ˢ Set.univ)
  scalar_smooth : ContDiffOn ℝ ∞ A.scalar (A.times ×ˢ Set.univ)
  equations : ∀ p : Four, p.1 ∈ A.times → fieldEq c A.metric A.scalar p = 0
  margins : ∀ p : Four, p.1 ∈ A.times →
    (spatialBlock (A.metric p)).PosDef ∧ 0 < lapseOf (A.metric p) ∧ (A.metric p).det < 0

/-- Each canonical wait has smooth fields, the field equations, and
pointwise metric margins on its own open interval. -/
theorem comparisonWait_solved {c : Constants} {x : Realized c} (e : QG.Canonical.Background x)
    {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y) (hsize : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Set.Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ) :
    SolvedWait c (comparisonWait e y δ t ht) := by
  have hsub : comparisonTimes e δ ⊆ Set.Icc (-(e.time / δ)) (e.time / δ) :=
    Set.Ioo_subset_Icc_self
  obtain ⟨I, _, hI, hsm⟩ := (e.regularSlices y δ hy hsize hδ).smooth
  have hstrip : comparisonTimes e δ ×ˢ (Set.univ : Set Space3) ⊆ I ×ˢ Set.univ :=
    Set.prod_mono (hsub.trans hI) (fun _ h => h)
  obtain ⟨hsol, _, heq⟩ := e.evolution y δ hy hsize hδ
  refine ⟨isOpen_Ioo, fun i j => (hsm.metric c i j).mono hstrip, hsm.scalar.mono hstrip, ?_, ?_⟩
  · intro p hp
    exact (heq p.1 (abs_le.mpr (hsub hp))).2.2.2 p.2
  · intro p hp
    obtain ⟨hb, hs, _⟩ := hsol.2 p.1 (hsub hp)
    obtain ⟨hh, hn, _, hd⟩ := (e.constrained _ hb hs).1.margins p.2
    change (spatialBlock (metricPath c e.lift (e.flow y) p)).PosDef ∧
      0 < lapseOf (metricPath c e.lift (e.flow y) p) ∧ (metricPath c e.lift (e.flow y) p).det < 0
    rw [metricPath, liftMetric, QG.Canonical.Energy.spatialBlock_assemble,
      QG.Canonical.Energy.lapseOf_assemble _ _ _ hh hn]
    exact ⟨hh, hn, by simpa only [Pi.zero_apply, add_zero, liftMetric] using hd⟩

/-- At the marked time the same solved fields satisfy the ADM velocity
identities for the data assigned to the wait. -/
theorem comparisonWait_velocities {c : Constants} {x : Realized c} (e : QG.Canonical.Background x)
    {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y) (hsize : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Set.Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ) (r : Space3) :
    QG.Canonical.RegularSlices.Velocities c e.lift (e.flow y) (comparisonWait e y δ t ht).time r :=
  (e.regularSlices y δ hy hsize hδ).velocity t (Set.Ioo_subset_Icc_self ht) r

/-- Geometric comparison inputs for one ordered pair of solved waits. -/
structure LocalGeometry (A B : Wait) : Prop where
  initial : ∀ O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
    σ.matches A.cauchy B.cauchy → InitialPatches (A := A) (B := B) σ
  overlap : ∀ O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
    σ.matches A.cauchy B.cauchy → ForwardConsistency A B σ
  boundary : ∀ O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
    σ.matches A.cauchy B.cauchy → ∀ F : Identification A B σ, F.IsFull → BoundaryPatches F

/-- Local initial and boundary extensions and overlap uniqueness on the
actual canonical waits imply canonical finite dependence. -/
theorem finiteDependence_of_localGeometry {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x)
    (geometry : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Set.Ioc 0 e.small →
      ∀ z ε, SmoothEnergy z → xNorm 6 z ≤ ε → ε ∈ Set.Ioc 0 e.small →
      ∀ t (ht : t ∈ comparisonTimes e δ) s (hs : s ∈ comparisonTimes e ε),
        SolvedWait c (comparisonWait e y δ t ht) → SolvedWait c (comparisonWait e z ε s hs) →
        LocalGeometry (comparisonWait e y δ t ht) (comparisonWait e z ε s hs)) :
    QG.Canonical.FiniteDependence e := by
  intro y δ hy hySize hδ z ε hz hzSize hε t ht s hs
  have hA := comparisonWait_solved e hy hySize hδ ht
  have hB := comparisonWait_solved e hz hzSize hε hs
  have hAB := geometry y δ hy hySize hδ z ε hz hzSize hε t ht s hs hA hB
  have hBA := geometry z ε hz hzSize hε y δ hy hySize hδ s hs t ht hB hA
  exact agrees_of_local (fun O O' hO hO' σ hm => identification_of_initialPatches (hAB.initial O O' hO hO' σ hm))
    hAB.overlap hBA.overlap hAB.boundary

end QG.Scalar.Geometry
