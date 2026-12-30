import QG.Scalar.Geometry.Radial.Evolution.RadialBandHessian
import QG.Scalar.Geometry.Dirichlet.HamiltonReadings
import QG.Scalar.Geometry.Flow.ReadingFirst
import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation
import QG.Scalar.Geometry.Radial.Evolution.RadialBandTaper
import QG.Boson.Annulus.InverseSlice
import QG.Boson.Cyclic

/-! Identification of the cut Hessian with the differentiated physical velocity by label tests. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.RegularFlow QG.Boson

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open private radial_band_pair radialBandAmplitudeMap_apply from QG.Scalar.Geometry.Radial.Evolution.RadialBandPairing
open private label_hamiltonian_velocity from QG.Scalar.Geometry.Dirichlet.HamiltonReadings
open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private mulAmp_X from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private radial_band_weight_bound radial_band_xWeight from QG.Scalar.Geometry.Radial.Evolution.RadialBandHessian

private theorem exists_tapered_slice (χ : Space3 → ℝ) (hs : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (he : ∀ k, χ (-k) = χ k) (f : Slice) :
    ∃ g : Slice, ∀ k i, fourierSlice g k i = (χ k : ℂ) * fourierSlice f k i := by
  let C (k : Space3) : ℂ := χ k
  have hCs : ContDiff ℝ ∞ C := Complex.ofRealCLM.contDiff.comp hs
  have hCc : HasCompactSupport C := hc.comp_left Complex.ofReal_zero
  let F (i : Component) := Labels.transformSchwartz (Labels.sliceComponent i f)
  let G (i : Component) : 𝓢(Space3, ℂ) := hCc.mul_right.toSchwartzMap (hCs.mul (F i).smooth')
  have hG (k : Space3) (i : Component) : G i k = (χ k : ℂ) * fourierSlice f k i := by
    change (χ k : ℂ) * F i k = _
    rw [show F i k = fourierSlice f k i from
      (Labels.fourierSlice_component f k i).symm]
  have hScr (k : Space3) : Screen k (fun i => G i k) := by
    simp_rw [hG]
    exact screen_smul (χ k : ℂ) (fourierSlice_screen f k)
  have hMate (i : Component) (k : Space3) : conj (G i (-k)) = G i k := by
    have h := congrFun (congrFun (fourierSlice_mate f) k) i
    change conj (fourierSlice f (-k) i) = fourierSlice f k i at h
    rw [hG, hG, he, map_mul, Complex.conj_ofReal, h]
  obtain ⟨g, hg⟩ := Annulus.fourierSlice_preimage G hScr hMate
  exact ⟨g, fun k i => (hg k i).trans (hG k i)⟩

private theorem exists_tapered_label (χ : Space3 → ℝ) (hs : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (he : ∀ k, χ (-k) = χ k) (f : Label) :
    ∃ g : Label, amplitude 1 g = weightedAmp (amplitude 1 f) χ ∧
      energyData units g = weightedAmp (energyData units f) χ := by
  obtain ⟨g₀, h₀⟩ := exists_tapered_slice χ hs hc he f.1
  obtain ⟨g₁, h₁⟩ := exists_tapered_slice χ hs hc he f.2
  have h : amplitude 1 (g₀,g₁) = weightedAmp (amplitude 1 f) χ := by
    funext k i
    simp only [amplitude, h₀, h₁, weightedAmp, Pi.smul_apply, Complex.real_smul]
    ring
  exact ⟨(g₀,g₁), h, by
    simp only [energyData, show units.hbar = 1 from rfl, h]
    funext k
    simp only [toEnergy, weightedAmp, smul_smul, mul_comm (χ k)]⟩

private theorem tapered_reading (f v : Amp) (χ : Space3 → ℝ) :
    ell units f (weightedAmp v χ) = ell units (weightedAmp f χ) v := by
  have h : weightedAmp (toAmp units f) χ = toAmp units (weightedAmp f χ) := by
    funext k
    simp only [toAmp, weightedAmp, smul_smul, mul_comm (χ k)]
  rw [ell, ell, radial_band_pair, h]

private theorem eq_of_label_readings {v w : Amp}
    (hv : Amplitude (toAmp units v)) (hw : Amplitude (toAmp units w))
    (h : ∀ z : Label, ell units (amplitude 1 z) v = ell units (amplitude 1 z) w) :
    v =ᵐ[volume] w := by
  let V := ampLp (toAmp units v)
  let W := ampLp (toAmp units w)
  have hTest (z : Label) : (⟪V, ampLp (amplitude 1 z)⟫_ℂ).im =
      (⟪W, ampLp (amplitude 1 z)⟫_ℂ).im := by
    rw [ampLp_inner hv (amplitude_valid one_pos z), ampLp_inner hw (amplitude_valid one_pos z)]
    have hz := h z
    simp only [ell, ← pair_toAmp_left] at hz
    linarith
  have hd := amplitude_smul Complex.I (amplitude_sub hv hw)
  obtain ⟨z,hz⟩ := label_approx one_pos hd
  rw [ampLp_smul _ (amplitude_sub hv hw), ampLp_sub hv hw] at hz
  have hAt (P : RealFrameAmbient) : Continuous (fun Z : RealFrameAmbient => (⟪P,Z⟫_ℂ).im) :=
    Complex.continuous_im.comp (continuous_const.inner continuous_id)
  have hEq := tendsto_nhds_unique ((hAt V).continuousAt.tendsto.comp hz)
    (((hAt W).continuousAt.tendsto.comp hz).congr fun n => (hTest (z n)).symm)
  have hZero : ‖V-W‖ ^ (2 : ℕ) = 0 := by
    have he : (⟪V-W, Complex.I • (V-W)⟫_ℂ).im = 0 := by
      rw [inner_sub_left, Complex.sub_im, hEq, sub_self]
    rw [inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add] at he
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (V-W)).symm.trans he
  have he := ae_of_ampLp_eq hv hw (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hZero)))
  filter_upwards [energy_amp_ae v, energy_amp_ae w, he] with k hvk hwk hk
  exact hvk.symm.trans (by rw [toEnergy, weightedAmp, hk]; exact hwk)

/-- A derivative of the actual entrance velocity in energy coordinates
gives the differentiated Hamilton reading against each Schwartz label.
The local smoothness needed in time follows from the same buffered slab. -/
theorem radial_entrance_reading_velocity_of_phase
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {u w : Amp} (hu : SmoothEnergy u)
    (hw : X 0 w) (N : ℝ → Amp)
    (hN : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun r => coordinates 0 (A.flow t r (A.y t + s • u)))
        (coordinates 0 (N s)) t)
    (hD : HasDerivAt (fun s => coordinates 0 (N s)) (coordinates 0 w) 0)
    (v : Label) :
    HasDerivAt (fun s : ℝ => deriv (fun r : ℝ =>
      ell units (amplitude 1 v) (A.flow t r (A.y t + s • u))) t)
      (ell units (amplitude 1 v) w) 0 := by
  let M := QG.Scalar.Fields.ellPhase units v
  have hEq {y : Amp} (hy : X 0 y) :
      M (coordinates 0 y) = ell units (amplitude 1 v) y :=
    QG.Scalar.Fields.ellPhase_coordinates units v hy
  have hDeriv := M.hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt (fun s => M (coordinates 0 (N s))) (M (coordinates 0 w)) 0 at hDeriv
  rw [hEq hw] at hDeriv
  apply hDeriv.congr_of_eventuallyEq
  obtain ⟨I,hI,_,htI,_,_,_,_,_,ε,hε,_,_,_,_,hMotion⟩ :=
    A.moves {t} isCompact_singleton
  obtain ⟨_,_,_,hSlab,_⟩ := hMotion t (mem_singleton t)
  have hSmall : ∀ᶠ s : ℝ in 𝓝 0, |s| * xNorm 6 u < ε :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 u < ε by simpa using hε))
  filter_upwards [hSmall, hN] with s hs hn
  have hNear : admissible (A.y t) ε (A.y t + s • u) := by
    refine ⟨fun m => x_add ((A.lift t).2.1 m) (x_smul s (hu m)), ?_⟩
    rw [add_comm, add_sub_cancel_right, xNorm_smul s (hu 6)]
    exact hs
  let F (r : ℝ) := A.flow t r (A.y t + s • u)
  have hTime (r : ℝ) (hr : r ∈ I) : X 0 (F r) :=
    ((hSlab _ hNear).2.2 r hr).1.1 0
  have hRate := M.hasFDerivAt.comp_hasDerivAt t hn
  have hAround : ∀ᶠ r in 𝓝 t, r ∈ I := hI.mem_nhds (htI (mem_singleton t))
  exact (hRate.congr_of_eventuallyEq (hAround.mono
    fun r hr => (hEq (hTime r hr)).symm)).deriv

/-- Identify the twice tapered Hessian with the twice tapered derivative
of the actual entrance velocity. The premise tests the uncut derivative
only on Schwartz labels. The conclusion holds as an equality in the
screened energy space on every order-zero input. -/
theorem radial_selected_band_velocity
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (V : Amp → Amp)
    (hV : ∀ u, SmoothEnergy u → SmoothEnergy (V u) ∧ ∀ v : Label,
      HasDerivAt (fun s : ℝ => deriv (fun r : ℝ =>
        ell units (amplitude 1 v) (A.flow t r (A.y t + s • u))) t)
        (ell units (amplitude 1 v) (V u)) 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ H : Amp → Amp,
      (∀ u v : Amp, X 0 u → X 0 v →
        (pairAmp (H (weightedAmp u (radialBandTaper a b))) (weightedAmp v (radialBandTaper a b))).re =
          (pairAmp (H (weightedAmp v (radialBandTaper a b))) (weightedAmp u (radialBandTaper a b))).re) ∧
      ∀ u, X 0 u →
        radialBandRate (radialBandTaper a b) H u =ᵐ[volume]
          weightedAmp (V (weightedAmp u (radialBandTaper a b))) (radialBandTaper a b) := by
  let χ := radialBandTaper a b
  have hχs : ContDiff ℝ ∞ χ := radialBandTaper_smooth a b
  have hχ := hχs.continuous.measurable
  have hχB (k : Space3) : |χ k| ≤ 1 := by
    rw [abs_of_nonneg (radialBandTaper_mem a b k).1]
    exact (radialBandTaper_mem a b k).2
  obtain ⟨n,hn⟩ := exists_nat_ge (2*b)
  have hχS (k : Space3) (hk : (n : ℝ) ≤ ‖k‖) : χ k = 0 :=
    radialBandTaper_zero_high a hb (hn.trans hk)
  have hχK : HasCompactSupport χ := by
    apply (isCompact_closedBall (0 : Space3) (n : ℝ)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge (fun hn' => hk (hχS k hn'))
  have hχE (k : Space3) : χ (-k) = χ k := by
    simp [χ, radialBandTaper, radialUpperTaper]
  have hSmooth {u : Amp} (hu : X 0 u) : SmoothEnergy (weightedAmp u χ) := by
    intro m
    have hM : Measurable (fun k => ((bracket k ^ m * χ k : ℝ) : ℂ)) := by
      have hbr : Measurable (bracket : Space3 → ℝ) := by unfold bracket; fun_prop
      exact Complex.continuous_ofReal.measurable.comp ((hbr.pow_const m).mul hχ)
    have hh := mulAmp_X hu hM (radial_band_weight_bound n hχB hχS m)
    rw [X, radial_band_xWeight]
    rwa [X, xWeight_zero_eq] at hh
  obtain ⟨H, _, B, hRead, hH⟩ := radial_selected_band_hessian A t χ hχ hχB n hχS
  refine ⟨H, fun u v hu hv => ((hH u hu).2.2 v hv).2, fun u hu => ?_⟩
  let U := weightedAmp u χ
  let F := weightedAmp (H U) χ
  let v := weightedAmp (V U) χ
  have huS : SmoothEnergy U := hSmooth hu
  have hF : SmoothEnergy F := (hH u hu).1
  have hV₀ : X 0 v := hSmooth ((hV U huS).1 0) 0
  have hF₀ : X 0 (vectorField F) := vectorField_X0 (hF 2)
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (units.hbar * a))⁻¹
  have hLow (k : Space3) (hk : ‖k‖ < a) : χ k = 0 :=
    radialBandTaper_zero_low ha b hk.le
  apply eq_of_label_readings
  · exact (radialBandAmplitudeMap_apply units ha hN hF₀ (.of_forall fun k hk => by
      funext i
      simp [F, vectorField, weightedAmp, hLow k hk])).1
  · exact (radialBandAmplitudeMap_apply units ha hN hV₀ (.of_forall fun k hk => by
      simp [v, weightedAmp, hLow k hk])).1
  intro z
  obtain ⟨w, hw, hwE⟩ := exists_tapered_label χ hχs hχK hχE z
  have hE : X 0 (energyData units z) := Canonical.CarrierLabels.smoothLabels units z 0
  have hPair := ((hH u hu).2.2 (energyData units z) hE).1
  change ell units (amplitude 1 z) (vectorField F) = ell units (amplitude 1 z) v
  rw [← show units.hbar = 1 from rfl, label_hamiltonian_velocity,
    show units.hbar = 1 from rfl, show v = weightedAmp (V U) χ from rfl, tapered_reading, ← hw]
  rw [hPair, ← hwE]
  exact (hRead U huS w).unique ((hV U huS).2 w)

end QG.Scalar.Geometry.Dirichlet
