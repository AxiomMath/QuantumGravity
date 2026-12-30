import QG.Scalar.Geometry.Spacetime.BoundaryVerticalAccess
import QG.Scalar.Geometry.Spacetime.VerticalTransport
import QG.Scalar.Geometry.Spacetime.VerticalCompactPaths

/-! Paired exterior limits lie on the same side of their original marked
slices under a time-orientation preserving comparison. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

/-- A comparison takes the two open sides of its marked slice to the
corresponding sides, by strict increase on each vertical trace. -/
theorem Identification.image_time_of_vertical_trace {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hI : OrdConnected A.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    {p : Four} (hp : p ∈ F.source) :
    (A.time < p.1 → B.time < (F.toFun p).1) ∧ (p.1 < A.time → (F.toFun p).1 < B.time) := by
  obtain ⟨hr,hTrace⟩ := Identification.vertical_trace_closed F hI (fun q hq => (hVert q hq).le) hp
  let f : ℝ → ℝ := fun t => (F.toFun (t,p.2)).1
  have hm : f A.time = B.time := congrArg Prod.fst (F.onSlice p.2 hr)
  have hf {a b : ℝ} (hab : Icc a b ⊆ uIcc A.time p.1) : StrictMonoOn f (Icc a b) := by
    have hD (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt f (fderiv ℝ F.toFun (s,p.2) (1,0)).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt s
        ((OpenComparison.ofIdentification F).image_vertical_hasDerivAt (hTrace s (hab hs)))
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    intro s hs
    have hs' : s ∈ Icc a b := interior_subset hs
    have hsS := hTrace s (hab hs')
    have hsT := (interior_subset (F.source_domain.inside hsS)).1
    rw [(hD s hs').deriv]
    exact (F.future _ hsS (1,0) (hVert _ hsT)).mp zero_lt_one
  constructor
  · intro h
    have hmono := hf (a := A.time) (b := p.1) (by rw [uIcc_of_le h.le])
    rw [← hm]
    exact hmono ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
  · intro h
    have hmono := hf (a := p.1) (b := A.time) (by rw [uIcc_of_ge h.le])
    rw [← hm]
    exact hmono ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h

/-- A paired exterior limit in the two original developments has matching
strict temporal sides relative to the marked slices. -/
theorem Identification.paired_exterior_time_side {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hS : SolvedWait c A) (hI : OrdConnected A.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    {x : ℕ → Four} {u v : Four} (hx : ∀ n, x n ∈ F.source) (hu : Tendsto x atTop (𝓝 u))
    (hv : Tendsto (F.toFun ∘ x) atTop (𝓝 v))
    (huDom : u ∈ A.domain O) (hvDom : v ∈ B.domain O') (huOut : u ∉ F.source) (hvOut : v ∉ F.target) :
    (A.time < u.1 ∧ B.time < v.1) ∨ (u.1 < A.time ∧ v.1 < B.time) := by
  have huNe := (Identification.vertical_access_to_exterior_limit F hS hI hVert hx hu huDom huOut).1
  have hvNe : v.1 ≠ B.time := by
    intro h
    have heq : (B.time,v.2) = v := Prod.ext h.symm rfl
    have hvDev := (interior_subset hvDom : v ∈ development B.metric B.times B.time O')
    have hr := hvDev.2 v.2 (Or.inl (heq.symm ▸ Relation.ReflTransGen.refl))
    exact hvOut (heq ▸ F.target_domain.slice v.2 hr)
  rcases lt_or_gt_of_ne huNe with h | h
  · right
    refine ⟨h,lt_of_le_of_ne ?_ hvNe⟩
    have he : ∀ᶠ n in atTop, (x n).1 < A.time := hu.fst_nhds.eventually (isOpen_Iio.mem_nhds h)
    apply (isClosed_Iic : IsClosed (Iic B.time)).mem_of_tendsto hv.fst_nhds
    filter_upwards [he] with n hn
    exact ((Identification.image_time_of_vertical_trace F hI hVert (hx n)).2 hn).le
  · left
    refine ⟨h,lt_of_le_of_ne ?_ hvNe.symm⟩
    have he : ∀ᶠ n in atTop, A.time < (x n).1 := hu.fst_nhds.eventually (isOpen_Ioi.mem_nhds h)
    apply (isClosed_Ici : IsClosed (Ici B.time)).mem_of_tendsto hv.fst_nhds
    filter_upwards [he] with n hn
    exact ((Identification.image_time_of_vertical_trace F hI hVert (hx n)).1 hn).le

end QG.Scalar.Geometry
