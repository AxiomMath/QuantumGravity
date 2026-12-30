import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! Uniform optical coefficient bounds on compact families of closed cones. -/

noncomputable section

open Set
open QG.ScalarModel.Null (Param)
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationOpticalControl_time {O : Set (Param × ℝ × ℝ)} (ho : IsOpen O)
    {Y : Param × ℝ × ℝ → ℝ} (hY : ContDiffOn ℝ ∞ Y O) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun q : Param × ℝ × ℝ => stationWaveTime (fun p => Y (q.1,p)) i q.2) O := by
  induction i with
  | zero => simpa only [stationWaveTime,iteratedDeriv_zero,Prod.mk.eta] using hY
  | succ i ih =>
    let G (q : Param × ℝ × ℝ) := stationWaveTime (fun p => Y (q.1,p)) i q.2
    have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ G q (0,1,0)) O :=
      (ih.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
    refine hD.congr fun q hq => ?_
    have hLine : HasDerivAt (fun s : ℝ => (q.1,s,q.2.2)) (0,1,0) q.2.1 :=
      (hasDerivAt_const q.2.1 q.1).prodMk
        ((hasDerivAt_id' q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
    have hGAt : DifferentiableAt ℝ G q := (ih.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
    have h := (hGAt.hasFDerivAt.comp_hasDerivAt q.2.1 hLine).deriv
    simpa only [Function.comp_def,G,stationWaveTime,iteratedDeriv_succ] using h

theorem stationOpticalControl {O : Set (Param × ℝ × ℝ)} (ho : IsOpen O)
    {K : Set Param} (hK : IsCompact K) {a d : ℝ} (had : a ≤ d)
    (hIn : ∀ θ ∈ K, ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 → (θ,p) ∈ O)
    {u v : Param × ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O)
    (hp : ∀ q ∈ O, 0 < 1+q.2.2^2*u q) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ B ≥ C, ∀ θ ∈ K, ∀ {b t : ℝ}, b ≤ d → a ≤ t → ∀ j ≤ n,
      StationWaveControl b t B j (fun p => u (θ,p)) (fun p => v (θ,p)) := by
  let T : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2}
  have hTClosed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
  have hTContain : T ⊆ Icc a d ×ˢ Icc 0 (d-a) := by
    intro p hp
    exact ⟨⟨hp.1,by linarith [hp.2.1,hp.2.2]⟩,⟨hp.2.2,by linarith [hp.1,hp.2.1]⟩⟩
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hTClosed hTContain
  let S := K ×ˢ T
  have hS : IsCompact S := hK.prod hT
  have hSub : S ⊆ O := fun q hq => hIn q.1 hq.1 q.2 hq.2.1 hq.2.2.1 hq.2.2.2
  let k (q : Param × ℝ × ℝ) := 1 + q.2.2^2 * u q
  have hkc : ContinuousOn k O :=
    continuousOn_const.add ((continuous_snd.snd.continuousOn.pow 2).mul hu.continuousOn)
  have hki : ContinuousOn (fun q => (k q)⁻¹) O := hkc.inv₀ (fun q hq => (hp q hq).ne')
  let jetSize (q : Param × ℝ × ℝ) (i : ℕ) :=
    |stationWaveTime (fun p => u (q.1,p)) i q.2| + |stationWaveTime (fun p => v (q.1,p)) i q.2|
  let jetSum (q : Param × ℝ × ℝ) := ∑ i ∈ Finset.range (n+2), jetSize q i
  have hSum : ContinuousOn jetSum O :=
    continuousOn_finsetSum _ fun i _ =>
      (continuous_abs.comp_continuousOn (stationOpticalControl_time ho hu i).continuousOn).add
        (continuous_abs.comp_continuousOn (stationOpticalControl_time ho hv i).continuousOn)
  let bound (q : Param × ℝ × ℝ) := max (k q) (max (k q)⁻¹ (jetSum q))
  have hBound : ContinuousOn bound O := hkc.sup (hki.sup hSum)
  obtain ⟨M,hM⟩ := hS.bddAbove_image (hBound.mono hSub)
  let C := max (1 + (d-a)) M
  have hC : 1 ≤ C := (show (1:ℝ) ≤ 1 + (d-a) by linarith).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro B hB θ hθ b t hb ht j hj
  have hCone (p : ℝ × ℝ) (hp₁ : t ≤ p.1) (hp₂ : p.1+p.2 ≤ b) (hp₃ : 0 ≤ p.2) : (θ,p) ∈ S :=
    ⟨hθ,ht.trans hp₁,hp₂.trans hb,hp₃⟩
  constructor
  · intro p hp₁ hp₂ hp₃
    have hNear := ho.mem_nhds (hSub (hCone p hp₁ hp₂ hp₃))
    have hSlice : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (θ,p)) := contDiff_const.prodMk contDiff_id
    exact ⟨((hu.contDiffAt hNear).comp p hSlice.contDiffAt).of_le (by simp),
      ((hv.contDiffAt hNear).comp p hSlice.contDiffAt).of_le (by simp)⟩
  · intro p hp₁ hp₂ hp₃
    have hq := hCone p hp₁ hp₂ hp₃
    have hr : p.2 ≤ d-a := (hTContain hq.2).2.2
    have hqB : bound (θ,p) ≤ B := (hM (mem_image_of_mem bound hq)).trans
      ((le_max_right _ _).trans hB)
    obtain ⟨hku,hrest⟩ := max_le_iff.mp hqB
    obtain ⟨hkiB,hJet⟩ := max_le_iff.mp hrest
    refine ⟨hr.trans ((show d-a ≤ 1 + (d-a) by linarith).trans ((le_max_left _ _).trans hB)),
      inv_le_of_inv_le₀ (hp (θ,p) (hSub hq)) hkiB, hku, ?_⟩
    intro i hi
    have hiRange : i ∈ Finset.range (n+2) := Finset.mem_range.mpr (by omega)
    have hiSum : jetSize (θ,p) i ≤ jetSum (θ,p) :=
      Finset.single_le_sum (f := jetSize (θ,p)) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hiRange
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hiSum.trans hJet),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hiSum.trans hJet)⟩

end QG.Scalar.Measurements.Stations
