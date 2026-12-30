import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalDetector
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInput
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScale

/-! Selected finite-count replacements of the two incident placements. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open Scattering.RadialRegistration (base)
open private labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem incident_detector_scaled (c : Constants) {L : ℝ} (hL : 1 ≤ L) (f : Amp)
    (R : Op completedHilbert)
    (detect : ∀ v : completedHilbert.E,
      (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 →
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      ‖u - R u‖ ≤ (L^10)⁻¹)
    (v : completedHilbert.E)
    (hv : (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v)
    (hvNorm : ‖v‖ ≤ L^(1/4:ℝ)) :
    let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
    ‖u - R u‖ ≤ (L^8)⁻¹ := by
  intro u
  let a := L^(1/4:ℝ)
  let v₀ := ((a⁻¹ : ℝ) : ℂ) • v
  let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 0 < a := Real.rpow_pos_of_pos hL₀ _
  have hBand : (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v₀ = v₀ := by
    rw [show v₀ = ((a⁻¹ : ℝ) : ℂ) • v from rfl, map_smul, hv]
  have hNorm : ‖v₀‖ ≤ 1 := by
    rw [show v₀ = ((a⁻¹ : ℝ) : ℂ) • v from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_left hvNorm (inv_nonneg.mpr ha.le)).trans_eq
      (inv_mul_cancel₀ ha.ne')
  have hScale : u = (a : ℂ) • U v₀ := by
    simp only [u, U, v₀, LinearIsometryEquiv.trans_apply, map_smul, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_smul]
  have hDetect : ‖U v₀ - R (U v₀)‖ ≤ (L^10)⁻¹ := detect v₀ hBand hNorm
  have haL : a ≤ L^2 := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hL (show (1/4:ℝ) ≤ (2 : ℕ) by norm_num)
  rw [hScale, R.map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ a * (L^10)⁻¹ := mul_le_mul_of_nonneg_left hDetect ha.le
    _ ≤ L^2 * (L^10)⁻¹ := mul_le_mul_of_nonneg_right haL (by positivity)
    _ = _ := by field_simp

/-- A single selected detector works for both placements of every incident
input at the meeting dyad. The neighbourhood and finite menu index are fixed
before the incident scale and the incident vectors. -/
theorem newton_global_incident (c : Constants) :
    ∃ G : ℕ → ℕ → Set (Op completedHilbert),
      (∀ m j, (G m j).Finite ∧ ∀ R ∈ G m j, NewtonHitSelected (newtonGlobalBand c m j) 15 R) ∧
      ∀ (s : Schedule) (y : Amp), Amplitude y → 0 < normAmp y →
        ∀ b A : ℝ, 0 < b → 0 < A → ∃ η > (0 : ℝ), ∃ m : ℕ, 1 ≤ m ∧
          ∀ᶠ L : ℝ in atTop, ∀ f : Amp, Amplitude f →
            (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
            Amplitude (toEnergy c f) → normAmp (toEnergy c f - y) ≤ η →
            b ≤ normAmp (toEnergy c f)^2 →
            normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
            ∀ d : ℝ, b*L ≤ d → d ≤ A*L →
              |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
              ∀ j : ℕ, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
                ∃ R ∈ G m j, ∀ v : completedHilbert.E,
                  (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
                  (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
                  ‖v‖ ≤ L^(1/4:ℝ) →
                  let n := ⌈L^4⌉₊
                  let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
                  let w := newtonColourInput c L f v
                  let E : Spectrum completedHilbert := (base c).F.energy
                  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
                  ∀ x, x = w ∨ x = N w →
                    finiteCount (base c) n x ∧ E.P (newtonColourBand d 3) x = x ∧ ‖x‖ ≤ ‖v‖ ∧
                    ∃ a : Bool, let M := newtonHitPlacement c s j a d
                      x = M w ∧ ‖x - M (R (newtonHitQ n u))‖ ≤ 4*(L^8)⁻¹ ∧
                      ‖u - R u‖ ≤ (L^8)⁻¹ := by
  obtain ⟨G, hG, select⟩ := newton_global_detectors c
  refine ⟨G, hG, ?_⟩
  intro s y hy hy₀ b A hb hA
  obtain ⟨η, hη, select⟩ := select y hy hy₀
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  obtain ⟨m, hm, select⟩ := select (b/(8*c.mass)) (8*A/c.mass) 1
    (by positivity) (by positivity) zero_lt_one
  refine ⟨η, hη, m, hm, ?_⟩
  filter_upwards [select 10, newton_hit_scale c hb hA m, newton_colour_input (c := c) hb,
    eventually_ge_atTop (1 : ℝ)] with L pick scale place hL
  intro f hf hWeights hEnergy hClose hLower h17 d hd hUpper hDrift j hj
  obtain ⟨_, hjLow, hjHigh, _, _, _⟩ := scale hd hUpper j hj
  have hSize : normAmp f ≤ L^(1/4:ℝ) := by
    refine (normAmp_le_of_component_le hf (hWeights 17) fun p i => ?_).trans h17
    have hp := labelWeight_ge_one 17 p
    rw [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hp)]
    exact le_mul_of_one_le_left (norm_nonneg _) hp
  obtain ⟨R, hR, detect⟩ := pick j hjLow hjHigh f hf hEnergy (by rwa [one_mul]) hClose
  refine ⟨R, hR, ?_⟩
  intro v hvBand hvGraph hvNorm n u w E N x hx
  obtain ⟨hwEnergy, hwCount, hwNorm, hwErr, _⟩ := place hf hWeights hEnergy hLower h17 hvGraph
  have hd₀ : 0 < d := (mul_pos hb (zero_lt_one.trans_le hL)).trans_le hd
  have hSub : newtonColourBand (L * normAmp (toEnergy c f)^2) 1 ⊆ newtonColourBand d 3 := by
    obtain ⟨lo, hi⟩ := abs_le.mp hDrift
    exact Icc_subset_Icc (by linarith only [lo, hd₀]) (by linarith only [hi, hd₀])
  let P := E.P (newtonColourBand d 3)
  have hwBand : P w = w :=
    (congrArg P hwEnergy.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub w).trans hwEnergy)
  let Q := newtonHitQ n
  have hQw : Q w = w := hwCount
  have hDetect : ‖u - R u‖ ≤ (L^8)⁻¹ :=
    incident_detector_scaled c hL f R detect v hvBand hvNorm
  have hComm : R (Q u) = Q (R u) :=
    DFunLike.congr_fun (((hG m j).2 R hR).count n).eq u
  have hReplacement : ‖w - R (Q u)‖ ≤ 3 * (L^8)⁻¹ := calc
    _ = ‖Q (w - R u)‖ := by rw [map_sub, hQw, hComm]
    _ ≤ ‖w - R u‖ := ((Q.le_of_opNorm_le (newtonHitQ_le n)) _).trans_eq (one_mul _)
    _ ≤ ‖w - u‖ + ‖u - R u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith only [show ‖w - u‖ ≤ 2 * (L^8)⁻¹ by rwa [norm_sub_rev], hDetect]
  have hPlace : ∃ a : Bool, x = newtonHitPlacement c s j a d w := by
    rcases hx with rfl | rfl
    · exact ⟨false, by simpa only [newtonHitPlacement, Bool.false_eq_true, ite_false,
        one_mul] using hwBand.symm⟩
    · exact ⟨true, by change N w = N (P w); rw [hwBand]⟩
  obtain ⟨a, ha⟩ := hPlace
  let M := newtonHitPlacement c s j a d
  have hMx : x = M w := ha
  obtain ⟨hM, hMQ, hPM⟩ := newton_hit_residual_placements c s j n d a
  have hMComm : M (Q w) = Q (M w) := DFunLike.congr_fun hMQ.eq w
  have hxCount : finiteCount (base c) n x := by
    change Q x = x
    rw [hMx, ← hMComm, hQw]
  have hxBand : P x = x := by
    rw [hMx]
    exact DFunLike.congr_fun hPM w
  have hContract (z : completedHilbert.E) : ‖M z‖ ≤ ‖z‖ :=
    ((M.le_of_opNorm_le hM) z).trans_eq (one_mul _)
  refine ⟨hxCount, hxBand, ((congrArg norm hMx).trans_le (hContract w)).trans hwNorm,
    a, hMx, ?_, hDetect⟩
  calc
    _ = ‖M (w - R (Q u))‖ := by rw [hMx, map_sub]
    _ ≤ ‖w - R (Q u)‖ := hContract _
    _ ≤ 3 * (L^8)⁻¹ := hReplacement
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end QG.Scalar.Fields
