import QG.Scalar.Measurements.Stations.Optics.StationRawGraph
import QG.Scalar.Measurements.Stations.Optics.StationCorrectedEnergy

/-! Uniform accuracy for the direct evolution, physical axes, and selected rows. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (boundedReal_congr lower_X)
open QG.Scalar.Geometry.DifferenceProof (amplitudeSum amplitudeReal mapSub mapValid normCongr)
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private weightedLinear from QG.Scalar.Geometry.Normalization.DifferenceCalculus
open private toEnergy_toAmp X_zero_iff from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private prefixNorm_sum from QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private stationEnergy_congr from QG.Scalar.Measurements.Stations.Cells.StationSourceTransport
open private stationIdealEnergy_dilate from QG.Scalar.Measurements.Stations.Optics.StationCorrectedEnergy

set_option autoImplicit false
set_option maxHeartbeats 1600000

def StationLaunchGraph (c : Constants) (ε : ℝ) (g f : Amp) : Prop :=
  Amplitude g ∧ normAmp (g-f) ≤ ε ∧ X 3 (toEnergy c (g-f)) ∧ xNorm 3 (toEnergy c (g-f)) ≤ ε

theorem stationLaunchGraph_transport {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Set.Icc 0 (τ/2),
    ∀ f g : Amp, Amplitude f → StationLaunchGraph c η g f →
    let T := S [(B.z θ,t)]
    StationLaunchGraph c ε (T.direct g) (T.direct f) := by
  have hHalf : 0 < τ/2 := half_pos hτ
  obtain ⟨d, hd, _, K, hK, hGrowth⟩ := stationRawGraph_growth F (R := 1) hHalf zero_lt_one
  obtain ⟨L, hL, hMatch⟩ := hF.singletons
  let M := max L K
  have hM : 0 < M := zero_lt_one.trans_le (hK.trans (le_max_right _ _))
  refine ⟨d, hd, ?_⟩
  intro χ hχ b p B hsmall ε hε
  let η := ε/M
  have hη : 0 < η := div_pos hε hM
  have hBudget : M*η = ε := mul_div_cancel₀ ε hM.ne'
  refine ⟨η, hη, ?_⟩
  intro θ hθ t ht f g hf hg A
  let z := B.z θ
  have hA : BoundedReal A.direct := A.continuous.1
  have hReg : Canonical.Regular e [(z,τ/2)] := by
    apply (B.D θ).regular.2.2.2.2.2.2.2
    rw [B.slab]
    exact ⟨by linarith only [hτ], by linarith only [hτ]⟩
  obtain ⟨R, hR, _⟩ := hMatch hReg
  rw [uIcc_of_le hHalf.le] at hR
  obtain ⟨hBound, hOrd, hCore⟩ := hR t ht
  have hFlow := hGrowth (Canonical.CarrierLabels.smoothLabels c z) (hsmall θ hθ).le t
    ((abs_of_nonneg ht.1).trans_le ht.2)
  have hDiff := mapSub hA hg.1 hf
  have hInput := amplitude_sub hg.1 hf
  have hDirect : normAmp (A.direct (g-f)) ≤ L*normAmp (g-f) :=
    (normCongr (hOrd _ hInput)).le.trans (hBound.2 _ hInput).1
  have hGraph :
      X 3 (toEnergy c (A.direct (g-f))) ∧
        xNorm 3 (toEnergy c (A.direct (g-f))) ≤ K*xNorm 3 (toEnergy c (g-f)) := by
    refine stationRawGraph_extend c 3 hA (zero_lt_one.trans_le hK) (fun w hw hSmooth => ?_)
      hInput hg.2.2.1
    let v := toEnergy c w
    have hv := QG.Scalar.Fields.toAmp_toEnergy c w
    have hAmp := (amplitude_congr hv).mpr hw
    have hEq : A.direct w =ᵐ[volume] toAmp c (F.tangent (energyData c z) v t) :=
      (boundedReal_congr hA hw hAmp hv.symm).trans (hCore v ⟨hSmooth, hAmp⟩)
    have hWeighted := xWeight_congr (m := 3)
      ((stationEnergy_congr c hEq).trans (toEnergy_toAmp c _))
    exact ⟨(amplitude_congr hWeighted).mpr ((hFlow.2.2 hSmooth).1 3),
      (normCongr hWeighted).le.trans ((hFlow.2.2 hSmooth).2 3 le_rfl)⟩
  have hWeighted := xWeight_congr (m := 3) (stationEnergy_congr c hDiff)
  refine ⟨mapValid hA hg.1, ?_, (amplitude_congr hWeighted).mp hGraph.1, ?_⟩
  · rw [← normCongr hDiff]
    exact hDirect.trans ((mul_le_mul_of_nonneg_left hg.2.1 (zero_le_one.trans hL)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left L K) hη.le).trans_eq hBudget))
  · rw [xNorm, ← normCongr hWeighted]
    exact hGraph.2.trans ((mul_le_mul_of_nonneg_left hg.2.2.2 (zero_le_one.trans hK)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right L K) hη.le).trans_eq hBudget))

theorem stationLaunchGraph_axis {c : Constants} {b : ℝ} (hb : 0 < b) :
    ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ {L : ℝ}, 0 < L → ∀ f g : Amp, Amplitude f →
      StationLaunchGraph c η (dilate L⁻¹ g) (dilate L⁻¹ f) → Canonical.StationSources.axisError b L ε g f := by
  intro ε hε
  let s := Real.sqrt (c.hbar/b)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos c.quantum hb)
  let M := max 1 s⁻¹
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let η := ε/M
  have hη : 0 < η := div_pos hε hM
  have hBudget : M*η = ε := mul_div_cancel₀ ε hM.ne'
  have hUnweighted : η ≤ ε := by
    have hOne : 1*η ≤ M*η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le
    rwa [one_mul, hBudget] at hOne
  have hWeighted : s⁻¹*η ≤ ε := (mul_le_mul_of_nonneg_right (le_max_right 1 s⁻¹) hη.le).trans_eq hBudget
  refine ⟨η, hη, ?_⟩
  intro L hL f g hf h
  let u := g-f
  let v := weightedAmp u (fun p => Real.sqrt (b*L*‖p‖))
  have hInv := inv_pos.mpr hL
  have hSub : dilate L⁻¹ u = dilate L⁻¹ g - dilate L⁻¹ f := by
    funext p j
    simp only [u, dilate, Pi.sub_apply, mul_sub]
  have hU : Amplitude (dilate L⁻¹ u) := hSub.symm ▸ amplitude_sub h.1 (dilate_valid hInv hf)
  have hUbound : normAmp u ≤ η := by
    have hBound := h.2.1
    rw [← hSub] at hBound
    simpa only [normAmp, dilate_pair hInv] using hBound
  have hQ := lower_X (by decide : 0 ≤ 3) h.2.2.1
  rw [← hSub] at hQ
  have hEnergy : Amplitude (toEnergy c (dilate L⁻¹ u)) ∧
      normAmp (toEnergy c (dilate L⁻¹ u)) ≤ η := by
    refine ⟨?_, ?_⟩
    · exact (X_zero_iff _).mp hQ.1
    · rw [← Geometry.Dirichlet.xNorm_zero_eq_normAmp]
      exact hQ.2.trans (hSub.symm ▸ h.2.2.2)
  have hScale : toEnergy c (dilate L⁻¹ u) = s • dilate L⁻¹ v :=
    stationIdealEnergy_dilate c hb hL u
  have hRecover : dilate L (s⁻¹ • toEnergy c (dilate L⁻¹ u)) = v := by
    rw [hScale, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, dilate_inverse hL]
  change Amplitude u ∧ normAmp u ≤ ε ∧ Amplitude v ∧ normAmp v ≤ ε
  refine ⟨dilate_inverse hL u ▸ dilate_valid hL hU, hUbound.trans hUnweighted, ?_, ?_⟩
  · exact hRecover ▸ dilate_valid hL (amplitudeReal _ hEnergy.1)
  · rw [← hRecover, show normAmp (dilate L (s⁻¹ • toEnergy c (dilate L⁻¹ u))) =
      normAmp (s⁻¹ • toEnergy c (dilate L⁻¹ u)) by simp only [normAmp, dilate_pair hL],
      normAmp_real_smul _ hEnergy.1, abs_of_nonneg (inv_pos.mpr hs).le]
    exact (mul_le_mul_of_nonneg_left hEnergy.2 (inv_pos.mpr hs).le).trans hWeighted

private theorem stationLaunchGraph_sum {ι : Type} [Fintype ι] (a : ι → ℝ)
    {η : ℝ} {v : ι → Amp} (hv : ∀ i, Amplitude (v i) ∧ normAmp (v i) ≤ η) :
    Amplitude (∑ i, a i • v i) ∧ normAmp (∑ i, a i • v i) ≤ (∑ i, |a i|)*η := by
  have hValid (i : ι) : Amplitude (a i • v i) := amplitudeReal _ (hv i).1
  refine ⟨amplitudeSum _ (fun i _ => hValid i), (prefixNorm_sum _ _ (fun i _ => hValid i)).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [normAmp_real_smul _ (hv i).1]
    exact mul_le_mul_of_nonneg_left (hv i).2 (abs_nonneg _)

theorem stationLaunchGraph_mix {c : Constants} {N : ℕ} {k : Scale N} (A : Canonical.StationRows.Layout k) :
    ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ {L : ℝ}, 0 < L → ∀ f g : A.Ports → Amp,
      (∀ i, Amplitude (f i) ∧ StationLaunchGraph c η (dilate L⁻¹ (g i)) (dilate L⁻¹ (f i))) →
      ∀ i : k.Ports, ∀ y : Amp, y =ᵐ[volume] A.selected f i →
        StationLaunchGraph c ε (dilate L⁻¹ (A.selected g i)) (dilate L⁻¹ y) := by
  classical
  let a (i : k.Ports) (r : Fin A.rows) := A.mixing i.2.1 i.2.2 r (A.select i.1.1)
  let M := 1 + ∑ i, ∑ r, |a i r|
  have hM : 0 < M := by
    have hSum : 0 ≤ ∑ i, ∑ r, |a i r| := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact add_pos_of_pos_of_nonneg zero_lt_one hSum
  intro ε hε
  let η := ε/M
  have hη : 0 < η := div_pos hε hM
  refine ⟨η, hη, ?_⟩
  intro L hL f g h i y hy
  let j (r : Fin A.rows) : A.Ports := ((r,i.1.2),i.2)
  let v (r : Fin A.rows) := dilate L⁻¹ (g (j r)) - dilate L⁻¹ (f (j r))
  have hSelected (u : A.Ports → Amp) :
      dilate L⁻¹ (A.selected u i) = ∑ r, a i r • dilate L⁻¹ (u (j r)) := by
    funext p m
    simp only [Canonical.StationRows.Layout.selected, a, j, dilate, Finset.sum_apply,
      Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hDiff : dilate L⁻¹ (A.selected g i) - dilate L⁻¹ y =ᵐ[volume] ∑ r, a i r • v r := by
    refine (EventuallyEq.rfl.sub (dilate_congr_amp (inv_pos.mpr hL) hy)).trans (EventuallyEq.of_eq ?_)
    rw [hSelected g, hSelected f]
    simp only [v, smul_sub, Finset.sum_sub_distrib]
  have hRow : (∑ r, |a i r|)*η ≤ ε := by
    have hSum : (∑ r, |a i r|) ≤ M := (Finset.single_le_sum
      (f := fun i => ∑ r, |a i r|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    exact (mul_le_mul_of_nonneg_right hSum hη.le).trans_eq (mul_div_cancel₀ ε hM.ne')
  have hV := stationLaunchGraph_sum (a i) (v := v) fun r =>
    ⟨amplitude_sub (h _).2.1 (dilate_valid (inv_pos.mpr hL) (h _).1), (h _).2.2.1⟩
  let W : Amp →ₗ[ℝ] Amp := ((weightedLinear (fun k => bracket k^3)).comp
    (weightedLinear (fun k => Real.sqrt (c.hbar*‖k‖)))).restrictScalars ℝ
  have hGraph := stationLaunchGraph_sum (a i) (v := fun r => W (v r)) fun r =>
    ⟨(h (j r)).2.2.2.1, (h (j r)).2.2.2.2⟩
  have hWeighted :
      W (dilate L⁻¹ (A.selected g i) - dilate L⁻¹ y) =ᵐ[volume] ∑ r, a i r • W (v r) := by
    have he := xWeight_congr (m := 3) (stationEnergy_congr c hDiff)
    change W (dilate L⁻¹ (A.selected g i) - dilate L⁻¹ y) =ᵐ[volume] W (∑ r, a i r • v r) at he
    simpa only [map_sum, map_smul] using he
  refine ⟨?_, (normCongr hDiff).le.trans (hV.2.trans hRow),
    (amplitude_congr hWeighted).mpr hGraph.1, (normCongr hWeighted).le.trans (hGraph.2.trans hRow)⟩
  rw [hSelected g]
  exact amplitudeSum _ fun r _ => amplitudeReal _ (h (j r)).2.1

end QG.Scalar.Measurements.Stations
