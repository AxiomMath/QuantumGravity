import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalIncident
import QG.Scalar.Dynamics.Einstein.Opening.OpeningGlobalDetectors
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadEnergy

/-! Finite-count replacements of both incident placements on the moving band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Laboratory
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open Scattering.RadialRegistration (base)
open private incident_detector_scaled from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalIncident
open private labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A single detector from the finite menu handles both placements of every
incident vector on a given moving meeting band. -/
theorem opening_global_incident (c : Constants) :
    ∃ G : ℕ → ℕ → Set (Op completedHilbert),
      (∀ m j, (G m j).Finite ∧ ∀ R ∈ G m j, NewtonHitSelected (newtonGlobalBand c m j) 15 R) ∧
      ∀ (s : Schedule) (y : Amp), Amplitude y → 0 < normAmp y →
        ∃ η > (0 : ℝ), ∃ K > (0 : ℝ), ∀ W : Windows,
          ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, 0 < b → L^(-1/100 : ℝ) ≤ b →
            let d := L*b^2
            L^(99/100 : ℝ) ≤ d → d ≤ L →
            1 ≤ (W.stage (d/(8*c.mass)) : ℝ)^(23/32 : ℝ)*b^2 →
            ∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
            ∀ f : Amp, Amplitude f →
              (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
              Amplitude (toEnergy c f) → normAmp (toEnergy c (b⁻¹ • f) - y) ≤ η →
              L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
              normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
              |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
              ∃ m : ℕ, 1 ≤ m ∧ m ≤ j ∧ (m : ℝ)*r j ≤ K*L ∧
                ∃ R ∈ G m j, ∀ v : completedHilbert.E,
                  (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8 : ℝ))) v = v →
                  (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
                  ‖v‖ ≤ L^(1/4 : ℝ) →
                  let n := ⌈L^4⌉₊
                  let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
                  let w := newtonColourInput c L f v
                  let E : Spectrum completedHilbert := (base c).F.energy
                  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
                  ‖u - w‖ ≤ 2 * (L^8)⁻¹ ∧
                  ∀ x, x = w ∨ x = N w →
                    finiteCount (base c) n x ∧ E.P (newtonColourBand d 3) x = x ∧ ‖x‖ ≤ ‖v‖ ∧
                    ∃ a : Bool, let M := newtonHitPlacement c s j a d
                      x = M w ∧ ‖x - M (R (newtonHitQ n u))‖ ≤ 4*(L^8)⁻¹ ∧
                      ‖u - R u‖ ≤ (L^8)⁻¹ := by
  obtain ⟨G, hG, select⟩ := opening_global_detectors c
  refine ⟨G, hG, ?_⟩
  intro s y hy hy₀
  obtain ⟨η, hη, K, hK, pick⟩ := select y hy hy₀
  refine ⟨η, hη, K, hK, fun W => ?_⟩
  filter_upwards [pick W 10, opening_colour_input (c := c), eventually_ge_atTop (1 : ℝ)]
    with L hit place hL
  intro b hb hbLo d hdLo hdHi hLoad j hMeet f hf hWeights hEnergy hClose hLower h17 hDrift
  have hSize : normAmp f ≤ L^(1/4 : ℝ) := by
    refine (normAmp_le_of_component_le hf (hWeights 17) fun p i => ?_).trans h17
    have hp := labelWeight_ge_one 17 p
    rw [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hp)]
    exact le_mul_of_one_le_left (norm_nonneg _) hp
  obtain ⟨m, hm₁, hmj, hmBudget, R, hR, detect⟩ :=
    hit hb hbLo hdLo hdHi hLoad j hMeet f hf hEnergy hSize hClose
  refine ⟨m, hm₁, hmj, hmBudget, R, hR, ?_⟩
  intro v hvBand hvGraph hvNorm n u w E N
  obtain ⟨hwEnergy, hwCount, hwNorm, hwErr, _⟩ := place hf hWeights hEnergy hLower h17 hvGraph
  refine ⟨hwErr, ?_⟩
  intro x hx
  have hd₀ : 0 < d := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).trans_le hdLo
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

end QG.Scalar.Dynamics.Einstein
