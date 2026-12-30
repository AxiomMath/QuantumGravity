import QG.Scalar.Measurements.Stations.Variation.StationEquatorSource
import QG.Scalar.Fields.Peierls.WaitCausalFlux

/-! Vanishing of the station source pairing against a late-zero homogeneous variation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Fields
open private faceTimeTranslate_smooth from QG.Scalar.Measurements.NullFaces.Operators.FaceGreenTranslation
open private fieldEq_germ from QG.Scalar.Integration.Charts.Proper
open private strip_dates strip_complete green_eqOn carrier_translate
  from QG.Scalar.Measurements.Stations.Optics.StripGreen

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}

/-- A homogeneous variation that vanishes after an interior date pairs to zero
with every complete source on the station slab. -/
theorem seedMaster_wardLate (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ)
    (hd : Canonical.Regular e (stripHistory z τ))
    (F : StationEquatorFamily D) (S : StationSlabSource D) (W : Source)
    (hW : ∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab))
    (hEq : ∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0)
    {cutoff : ℝ} (hCutoff : cutoff ∈ D.slab)
    (hLate : ∀ p : Four, p.1 ∈ D.slab → cutoff < p.1 → W.1 p = 0 ∧ W.2 p = 0) :
    sourcePair D.g S.val W = 0 := by
  let d := stripHistory z τ
  let I := ScalarModel.interior d 1
  let g := Canonical.waitMetric e d 1
  let φ := Canonical.waitScalar e d 1
  let T := faceTimeTranslate (-τ)
  let V := faceTranslateSource (-τ)
  have hI : (fun t : ℝ => t + -τ) ⁻¹' D.slab = I := by
    rw [hSlab, (strip_dates z hτ).1]
  have hT (p : Four) (hp : p.1 ∈ I) : (T p).1 ∈ D.slab := by
    rw [← hI] at hp
    exact hp
  obtain ⟨hg, hφ⟩ := stripHistory_fields D hτ hd
  have hJ : CompleteSource g φ I (V S.val) := strip_complete D hτ hSlab hd S.property
  have hGreen : Green c g φ I (V S.val) (V (F.R S)) true := by
    have ht := faceGreen_translate (F.green S).1 (-τ)
    rw [hI] at ht
    exact green_eqOn isOpen_Ioo hg.symm hφ.symm ht
  have hCarry : WaitSpatialCarrier d 1 (V (F.R S)) := by
    intro l u hsub
    change Icc l u ⊆ I at hsub
    rw [← hI] at hsub
    exact carrier_translate (-τ) (F.green S).2.2.1 hsub
  have hW' (n : ℕ) : ContDiffOn ℝ n (V W).1 (Prod.fst ⁻¹' I) ∧
      ContDiffOn ℝ n (V W).2 (Prod.fst ⁻¹' I) :=
    ⟨(hW n).1.comp (faceTimeTranslate_smooth (-τ) n).contDiffOn hT,
     (hW n).2.comp (faceTimeTranslate_smooth (-τ) n).contDiffOn hT⟩
  have hOpen : IsOpen I := isOpen_Ioo
  have hEq' (p : Four) (hp : p.1 ∈ I) : ((V W).1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (g + s • (V W).1) (φ + s • (V W).2) p) 0 0 := by
    obtain ⟨hs, he⟩ := hEq _ (hT p hp)
    have hn := (hOpen.preimage (continuous_fst : Continuous (Prod.fst : Four → ℝ))).mem_nhds hp
    have hgm : g =ᶠ[𝓝 p] D.g ∘ T := mem_of_superset hn fun _ h => hg h
    have hφm : φ =ᶠ[𝓝 p] D.field ∘ T := mem_of_superset hn fun _ h => hφ h
    refine ⟨hs, ?_⟩
    convert he using 1
    funext s
    exact (fieldEq_germ c (hgm.add (EventuallyEq.rfl (f := s • (V W).1)))
      (hφm.add (EventuallyEq.rfl (f := s • (V W).2)))).trans
      (faceFieldEq_translate c (-τ) (D.g + s • W.1) (D.field + s • W.2) p)
  let p₀ : Four := (cutoff + τ, 0)
  have hp₀ : p₀.1 ∈ I := by
    rw [← hI]
    change cutoff + τ + -τ ∈ D.slab
    simpa using hCutoff
  let K := locus (V S.val) ∪ {p₀}
  have hK : Prod.fst '' K ⊆ I := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · exact hJ.2.2.2.1 (mem_image_of_mem Prod.fst hp)
    · rw [mem_singleton_iff.mp hp]
      exact hp₀
  obtain ⟨E⟩ := exists_waitSlabExhaustion ⟨p₀.1, hp₀⟩
    ((completeSource_locus_compact hJ).union isCompact_singleton) hK
  have hspan : Icc E.before E.after ⊆ I :=
    (Icc_subset_Icc (E.lo_before 0).le (E.after_hi 0).le).trans (E.inside 0)
  have hAfter : E.after ∈ I := hspan ⟨E.ordered.le, le_rfl⟩
  have hCutoffAfter : cutoff + τ < E.after :=
    (E.source_dates (mem_image_of_mem Prod.fst (show p₀ ∈ K from
      Or.inr (mem_singleton p₀)))).2
  have hJ' : CompleteSource g φ (Ioo E.before E.after) (V S.val) :=
    ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun _ h => E.source_dates (image_mono subset_union_left h),
      fun p hp => hJ.2.2.2.2 p (hspan (Ioo_subset_Icc_self hp))⟩
  have hPair : sourcePair g (V S.val) (V W) = sourcePair D.g S.val W :=
    sourcePair_shift (a := -τ) S.property (by rw [hI]; exact hg) W
  rw [← hPair, wait_retardedFlux_after e hd
    (show 1 < d.length by simp [d, stripHistory]) E.ordered.le hspan hJ' hW' hEq' hGreen hCarry]
  refine integral_eq_zero_of_ae (.of_forall fun r => ?_)
  have hn : {p : Four | p.1 ∈ I ∧ cutoff + τ < p.1} ∈ 𝓝 (E.after, r) :=
    ((hOpen.inter isOpen_Ioi).preimage continuous_fst).mem_nhds ⟨hAfter, hCutoffAfter⟩
  have hzero : ∀ᶠ p in 𝓝 (E.after, r), (V W).1 p = 0 ∧ (V W).2 p = 0 :=
    mem_of_superset hn fun p hp => hLate (T p) (hT p hp.1) (by
      change cutoff < p.1 + -τ
      linarith [hp.2])
  exact einsteinScalarLagrangeCurrent_zero_of_germ
    (Or.inl ⟨hzero.mono fun _ h => h.1, hzero.mono fun _ h => h.2⟩) 0

end QG.Scalar.Measurements.Stations
