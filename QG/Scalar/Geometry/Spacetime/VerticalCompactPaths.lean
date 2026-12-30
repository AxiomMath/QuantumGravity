import QG.Scalar.Geometry.Spacetime.CausalSeedRestriction

/-! Time and spatial containment of the vertical traces of an identification. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

variable {A B : Wait} {O O' : Set Space3} {σ : SliceIdentification O O'}
variable (F : Identification A B σ)

private theorem source_time {p : Four} (hp : p ∈ F.source) : p.1 ∈ A.times :=
  (interior_subset (F.source_domain.inside hp)).1

private theorem target_time {q : Four} (hq : q ∈ F.target) : q.1 ∈ B.times :=
  (interior_subset (F.target_domain.inside hq)).1

/-- The closed trace from an identification point to the marked slice lies
in the source, and its marked spatial coordinate belongs to the common data. -/
theorem Identification.vertical_trace_closed (hI : OrdConnected A.times) (hV : VerticalCausality A)
    {p : Four} (hp : p ∈ F.source) :
    p.2 ∈ O ∧ ∀ s ∈ uIcc A.time p.1, (s,p.2) ∈ F.source := by
  have ht := source_time F hp
  have hTo : Reaches A.metric A.times (A.time,p.2) p ∨ Reaches A.metric A.times p (A.time,p.2) :=
    (le_total A.time p.1).imp
      (fun h => vertical_reaches hI hV A.time_mem ht h p.2)
      (fun h => vertical_reaches hI hV ht A.time_mem h p.2)
  refine ⟨(interior_subset (F.source_domain.inside hp)).2 p.2 hTo, fun s hs => ?_⟩
  rcases le_total A.time p.1 with h | h
  · rw [uIcc_of_le h] at hs
    have hs' := hI.out A.time_mem ht hs
    exact F.source_domain.towardsSlice p hp (s,p.2) hs'
      (Or.inl ⟨hs.1,vertical_reaches hI hV hs' ht hs.2 p.2⟩)
  · rw [uIcc_of_ge h] at hs
    have hs' := hI.out ht A.time_mem hs
    exact F.source_domain.towardsSlice p hp (s,p.2) hs'
      (Or.inr ⟨hs.2,vertical_reaches hI hV ht hs' hs.1 p.2⟩)

private theorem maps_vertical_reaches
    (hV : VerticalCausality A)
    (hFuture : ∀ p ∈ F.source, ∀ v : Four, 0 ≤ v.1 →
      metricPair (A.metric p) v v ≤ 0 → 0 ≤ (fderiv ℝ F.toFun p v).1)
    {r : Space3} {a b : ℝ} (hab : a ≤ b)
    (hPath : ∀ s ∈ Icc a b, (s,r) ∈ F.source) :
    Reaches B.metric B.times (F.toFun (a,r)) (F.toFun (b,r)) := by
  let f : ℝ → Four := fun t => (a + (b-a) * t,r)
  have hF₀ : f 0 = (a,r) := by simp [f]
  have hF₁ : f 1 = (b,r) := by simp [f]
  rw [← hF₀, ← hF₁]
  apply Relation.ReflTransGen.single
  have hf : ContDiff ℝ 1 f :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const
  have hf' (t) : HasDerivAt f ((b-a),0) t := by
    have he := (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul (b-a))
    exact (by simpa only [id_eq, mul_one, zero_add] using he :
      HasDerivAt (fun t : ℝ => a + (b-a) * t) (b-a) t).prodMk (hasDerivAt_const t r)
  have hPath' : MapsTo f (Icc (0 : ℝ) 1) F.source := by
    intro t ht
    apply hPath
    have hl := mul_nonneg (sub_nonneg.mpr hab) ht.1
    have hr := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab)
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  refine (OpenComparison.ofIdentification F).maps_causalPiece (fun _ => target_time F)
    hFuture hf (fun t ht => ?_) hPath'
  have htime := source_time F (hPath' ht)
  have he : ((b-a), (0 : Space3)) = (b-a) • ((1,0) : Four) := by simp
  have hscale : metricPair (A.metric (f t)) ((b-a),0) ((b-a),0) =
      (b-a)^2 * metricPair (A.metric (f t)) (1,0) (1,0) := by
    rw [he]
    simp only [metricPair, ← coordinate_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [(hf' t).deriv]
  exact ⟨htime,sub_nonneg.mpr hab,hscale ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hV _ htime)⟩

/-- Image times lie between the two endpoint times. The source-orientation
speed bound confines each image position to a spatial ball about the endpoint
away from the marked slice. -/
theorem Identification.vertical_image_containment (hI : OrdConnected A.times)
    (hV : VerticalCausality A)
    (hFuture : ∀ p ∈ F.source, ∀ v : Four, 0 ≤ v.1 →
      metricPair (A.metric p) v v ≤ 0 → 0 ≤ (fderiv ℝ F.toFun p v).1)
    {C : ℝ} (hC : 0 ≤ C) (hspeed : CausalSpeedBound B C)
    {p : Four} (hp : p ∈ F.source) {s : ℝ} (hs : s ∈ uIcc A.time p.1) :
    (F.toFun (s,p.2)).1 ∈ uIcc B.time (F.toFun p).1 ∧
      ‖(F.toFun (s,p.2)).2 - (F.toFun p).2‖ ≤ C * |(F.toFun p).1 - B.time| := by
  let Y : ℝ → Four := fun t => F.toFun (t,p.2)
  have hy : Y p.1 = F.toFun p := by simp [Y]
  obtain ⟨hr,hP⟩ := Identification.vertical_trace_closed F hI hV hp
  have hm : (Y A.time).1 = B.time := congrArg Prod.fst (F.onSlice _ hr)
  have hR {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ uIcc A.time p.1) :
      (Y a).1 ≤ (Y b).1 ∧ ‖(Y b).2 - (Y a).2‖ ≤ C * ((Y b).1 - (Y a).1) :=
    reaches_of_speed_bound hspeed (maps_vertical_reaches F hV hFuture hab (fun t ht => hP t (hsub ht)))
  change (Y s).1 ∈ uIcc B.time _ ∧ ‖(Y s).2 - _‖ ≤ _
  rw [← hy]
  rcases le_total A.time p.1 with h | h
  · have hS : s ∈ Icc A.time p.1 := uIcc_of_le h ▸ hs
    have h₁ := hR hS.1 (by rw [uIcc_of_le h]; exact Icc_subset_Icc_right hS.2)
    have h₂ := hR hS.2 (by rw [uIcc_of_le h]; exact Icc_subset_Icc_left hS.1)
    rw [hm] at h₁
    rw [uIcc_of_le (h₁.1.trans h₂.1), abs_of_nonneg (sub_nonneg.mpr (h₁.1.trans h₂.1))]
    refine ⟨⟨h₁.1,h₂.1⟩, ?_⟩
    rw [norm_sub_rev]
    exact h₂.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁.1 _) hC)
  · have hS : s ∈ Icc p.1 A.time := uIcc_of_ge h ▸ hs
    have h₁ := hR hS.1 (by rw [uIcc_of_ge h]; exact Icc_subset_Icc_right hS.2)
    have h₂ := hR hS.2 (by rw [uIcc_of_ge h]; exact Icc_subset_Icc_left hS.1)
    rw [hm] at h₂
    rw [uIcc_of_ge (h₁.1.trans h₂.1), abs_of_nonpos (sub_nonpos.mpr (h₁.1.trans h₂.1)),
      neg_sub]
    exact ⟨⟨h₁.1,h₂.1⟩, h₁.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right h₂.1 _) hC)⟩

end QG.Scalar.Geometry
