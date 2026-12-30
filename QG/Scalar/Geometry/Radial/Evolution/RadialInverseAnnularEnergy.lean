import QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification
import QG.Scalar.Geometry.Flow.ReadingFirst
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Fields.Reconstruction.ReconstructRank

/-! Annular separation for uncut endpoints represented in energy. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Canonical.BH.Calibration

open private equal_of_annular_signal from QG.Scalar.Geometry.Normalization.RecenterWeighted
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification
open private amplitude_congr from QG.Scalar.Geometry.Flow.ReadingFirst
open private weighted_amp_pair weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private annular_weight_away energyRoot_contDiffAt from QG.Scalar.Fields.Reconstruction.ReconstructRank

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- Exact annular pairings separate an energy endpoint from an ordinary
amplitude. A bounded multiplier makes both sides ordinary amplitudes,
and is strictly positive away from the null singleton at zero. -/
theorem equal_of_annular_energy_pairings (p : Prior) (c : Constants) {y v : Amp}
    (hy : X 0 y) (hv : Amplitude v)
    (h : ∀ b, Annular b → (pairAmp (toAmp c y) b).im = (pairAmp v b).im) :
    toAmp c y =ᵐ[volume] v := by
  let r (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  let χ (k : Space3) := r k / (1 + r k)
  let ψ (k : Space3) := (1 + r k)⁻¹
  have hr (k : Space3) : 0 ≤ r k := Real.sqrt_nonneg _
  have hrMeas : Measurable r := by dsimp only [r]; fun_prop
  have hχMeas : Measurable χ := hrMeas.div (measurable_const.add hrMeas)
  have hψMeas : Measurable ψ := (measurable_const.add hrMeas).inv
  have hden (k : Space3) : 0 < 1 + r k := by linarith only [hr k]
  have hχBound (k : Space3) : |χ k| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (hr k) (hden k).le)]
    exact (div_le_one (hden k)).mpr (by linarith)
  have hψBound (k : Space3) : |ψ k| ≤ 1 * bracket k ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (inv_nonneg.mpr (hden k).le)]
    exact inv_le_one_of_one_le₀ (by linarith only [hr k])
  have hχSmooth (m : ℕ) (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ m χ k := by
    have hs : ContDiffAt ℝ m r k := energyRoot_contDiffAt c m hk
    exact hs.div (contDiffAt_const.add hs) (hden k).ne'
  have hWeighted : weightedAmp (toAmp c y) χ =ᵐ[volume] weightedAmp y ψ := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hk' : r k ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
    change χ k • ((r k)⁻¹ • y k) = ψ k • y k
    rw [smul_smul, show χ k * (r k)⁻¹ = ψ k by
      simp only [χ, ψ, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hk', one_mul]]
  have hyχ : Amplitude (weightedAmp (toAmp c y) χ) :=
    amplitude_congr hWeighted.symm (weighted_amplitude_of_X hy hψMeas hψBound).1
  have hvχ : Amplitude (weightedAmp v χ) := weighted_amp_of_bound hv hχMeas zero_le_one hχBound
  have hEq := equal_of_annular_signal (p := p) hyχ hvχ (fun b hb => by
    unfold signal
    rw [weighted_amp_pair, weighted_amp_pair, h _ (annular_weight_away hb hχSmooth)])
  filter_upwards [hEq, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k he hk
  have hχpos : 0 < χ k := div_pos (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))) (hden k)
  change χ k • (toAmp c y) k = χ k • v k at he
  simpa only [inv_smul_smul₀ hχpos.ne'] using congrArg (fun w => (χ k)⁻¹ • w) he

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Exact annular readings of the forward energy endpoints, together with
the endpoint pairings, identify the backward energy endpoint with the
installed inverse and recover its ordinary amplitude. -/
theorem radial_inverse_eq_of_annular_energy_endpoints
    (A : Canonical.BH.Continuation g J) (p : Prior) {a d : ℝ} {C : Amp → ℝ}
    (hJets : QG.Canonical.BH.RegularFlow.Jets (A.y a) (A.flow a d) (A.tangent a d) C)
    {f y : Amp} (hf : Amplitude f) (hy : X 0 y)
    (hForward : ∀ b, Annular b → ∃ z, X 0 z ∧
      (∀ c, Annular c → HasDerivAt
        (fun s => ell units c (A.flow a d (ray (A.y a) b s)))
        (2 * (pairAmp (toAmp units z) c).im) 0) ∧
      (pairAmp (toAmp units y) b).im = (pairAmp f (toAmp units z)).im) :
    toAmp units y =ᵐ[volume] (A.tangent a d).inverse f ∧ Amplitude (toAmp units y) := by
  let S := A.tangent a d
  obtain ⟨M, hM⟩ := S.continuous.2
  obtain ⟨N, hN⟩ := S.continuous.1
  have hInv : Amplitude (S.inverse f) := (hM f hf).1
  have hEq : toAmp units y =ᵐ[volume] S.inverse f := by
    apply equal_of_annular_energy_pairings p units hy hInv
    intro b hb
    obtain ⟨z, hz, hd, hPair⟩ := hForward b hb
    have hDir : Amplitude (S.direct b) := (hN b hb.1).1
    have he : toAmp units z =ᵐ[volume] S.direct b := by
      apply equal_of_annular_energy_pairings p units hz hDir
      intro c hc
      have hDeriv := (hd c hc).unique (hJets.readingFirst b hb.1 (annular_toEnergy_smooth hb) c hc)
      linarith only [hDeriv]
    rw [hPair, realFrame_pair_congr EventuallyEq.rfl he,
      ← realFrame_pair_congr (S.onto f hf).1 EventuallyEq.rfl,
      S.symplectic _ _ hInv hb.1]
  exact ⟨hEq, amplitude_congr hEq.symm hInv⟩

end QG.Scalar.Geometry.Dirichlet
