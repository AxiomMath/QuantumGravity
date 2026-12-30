import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! Current regularity and trace cost on the closed wave triangle. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open private stationWaveBall_mem stationWaveBall_face from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

theorem stationVary_current {B : ℝ} (hB : 1 ≤ B) :
    ∃ L ≥ (1:ℝ), ∀ {R : ℝ}, 0 < R → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl R 0 B 0 u v → ∀ (m : ModeIndex) (Y : ℝ × ℝ → ℝ) (f : Profile),
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 → ContDiffAt ℝ 2 Y p) →
      (∀ s ∈ Icc 0 R, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) →
      (∀ x ∈ Ioc 0 R, Y (R-x,x) = f m x) →
      ContDiff ℝ ∞ (f m) → HasCompactSupport (f m) → tsupport (f m) ⊆ Ici B⁻¹ →
      let S := seedMasterGraphTriangle 1 R
      let E := stationWaveDensity (stationWaveMass id u m) Y
      let F := stationWaveFlux Y
      (∃ E₀ F₀ : ℝ × ℝ → ℝ, ContinuousOn E₀ S ∧ ContinuousOn F₀ S ∧
        (∀ s ∈ Icc 0 R, F₀ (s,0) = 0) ∧
        ∀ p ∈ S, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p) ∧
      (∀ p ∈ S, 0 < p.2 → ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧ 0 ≤ E p) ∧
      (∀ x ∈ Ioc 0 R, 0 ≤ E (R-x,x) + F (R-x,x)) ∧
      IntervalIntegrable (fun x => E (0,x)) volume 0 R ∧
      IntervalIntegrable (fun x => E (R-x,x) + F (R-x,x)) volume 0 R ∧
      (∫ x in (0:ℝ)..R, E (R-x,x) + F (R-x,x)) ≤ L * stationCellTraceEnergy f m := by
  obtain ⟨L,hL,hCoeff⟩ := stationWavePotential_bounds hB 0
  refine ⟨L,hL,?_⟩
  intro R hR u v hBox m Y f hY hAxis hTrace hf hfCompact hfSupport S E F
  let W := stationWaveMass id u m
  have hBPos : 0 < B := zero_lt_one.trans_le hB
  have hW (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 W p ∧ 0 ≤ W p ∧ (B⁻¹ ≤ p.2 → W p ≤ L * (1+(m.degree:ℝ))^2) := by
    obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
    obtain ⟨hu,hv⟩ := hBox.regular p ht htx hr.le
    obtain ⟨hx,hl,hh,hj⟩ := hBox.bounds p ht htx hr.le
    obtain ⟨hReg,_,hPos,_,_,_,_,hUpper⟩ := hCoeff m id u v p contDiffAt_id hu hv hr hx hl hh hj
    exact ⟨hReg,zero_le_one.trans hPos,hUpper⟩
  have hY₂ (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) : ContDiffAt ℝ 2 Y p :=
    hY p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hr
  have hY₁ (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 Y p := by
    obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
    rcases hp.1.1.eq_or_lt with he | hr
    · have heq : p = (p.1,0) := Prod.ext rfl he.symm
      rw [heq]
      exact (hAxis p.1 ⟨ht, by linarith only [htx,he]⟩).1
    · exact (hY₂ p hp hr).of_le (by norm_num)
  let k (p : ℝ × ℝ) := p.2^2 + angular m * (1+p.2^2*u p)
  have hu : ContinuousOn u S := fun p hp =>
    (hBox.regular p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2
      hp.1.1).1.continuousAt.continuousWithinAt
  have hk : ContinuousOn k S := (continuous_snd.continuousOn.pow 2).add
    (continuousOn_const.mul (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu)))
  have hFactor (p : ℝ × ℝ) (_ : p ∈ S) (hr : 0 < p.2) : k p = p.2^2 * W p := by
    dsimp only [k,W,stationWaveMass,id]
    field_simp
  obtain ⟨E₀,F₀,hE₀,hF₀,hFluxZero,hMatch⟩ :=
    stationWaveAxis hR W Y k hk hFactor hY₁ (fun t ht => (hAxis t ht).2)
  have hInterior (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) :
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧ 0 ≤ E p := by
    obtain ⟨hEr,hFr,_⟩ := stationWaveCurrent (hW p hp hr).1 (hY₂ p hp hr)
    have hPos := (hW p hp hr).2.1
    refine ⟨hEr,hFr,?_⟩
    change 0 ≤ stationWaveDensity W Y p
    unfold stationWaveDensity
    positivity
  have hGraph (x : ℝ) (hx : x ∈ Ioc 0 R) : 0 ≤ E (R-x,x) + F (R-x,x) := by
    have hp := stationWaveBall_face hx
    have hPos := (hW _ hp hx.1).2.1
    change 0 ≤ stationWaveDensity W Y (R-x,x) + stationWaveFlux Y (R-x,x)
    rw [stationWaveCurrent_trace W R x (hY₁ _ hp).differentiableAt_one]
    positivity
  have hFaceCont (x : ℝ) (hx : x ∈ Ioc 0 R) : ContinuousAt (fun y : ℝ => W (R-y,y)) x :=
    (hW _ (stationWaveBall_face hx) hx.1).1.continuousAt.comp
      (f := fun y => (R-y,y)) ((continuous_const.sub continuous_id).prodMk continuous_id).continuousAt
  have hTraceCost := stationWaveTraceCost W Y f m hL hR hFaceCont
    (fun x hx => (hY₁ _ (stationWaveBall_face hx)).differentiableAt_one)
    hTrace hf hfCompact (fun _ hx => (inv_pos.mpr hBPos).trans_le (hfSupport hx))
    (fun x hx hxR => by
      have hx₀ := (inv_pos.mpr hBPos).trans_le (show B⁻¹ ≤ x from hfSupport hx)
      exact (hW _ (stationWaveBall_face ⟨hx₀,hxR⟩) hx₀).2.2 (hfSupport hx))
  refine ⟨⟨E₀,F₀,hE₀,hF₀,hFluxZero,hMatch⟩,hInterior,hGraph,?_,hTraceCost⟩
  have hCut : MapsTo (fun r : ℝ => ((0:ℝ),r)) (Icc 0 R) S :=
    fun _ hr => ⟨hr,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩
  have hCutCont : ContinuousOn (fun r => E₀ (0,r)) (Icc 0 R) :=
    hE₀.comp (continuous_const.prodMk continuous_id).continuousOn hCut
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
  exact ((hCutCont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun
    (fun _ hr => (hMatch _ (hCut ⟨hr.1.le,hr.2⟩) hr.1).1) measurableSet_Ioc

end QG.Scalar.Measurements.Stations
