import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDivisionCut
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingInnerApertureBank
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalized
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeightedError
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

/-! A fixed endpoint register approximates every packet within its position and momentum margins. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.Boson QG.Canonical QG.Scalar.Geometry
open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap Topology

open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private x_zero_iff from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointVelocitySynthesis

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

private theorem energy_triangle {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    normAmp (f-h) ≤ normAmp (f-g) + normAmp (g-h) := by
  rw [← ampLp_norm (amplitude_sub hf hh),← ampLp_norm (amplitude_sub hf hg),
    ← ampLp_norm (amplitude_sub hg hh),ampLp_sub hf hh,ampLp_sub hf hg,ampLp_sub hg hh]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The chosen lattice, Gram normalization and slot scales give the required
energy comparison before the actual flight coefficients are extracted. -/
theorem pilotGrazingLocalizedBank (c : Constants) (cut : ContDiffBump (0 : Space3)) (hi : ℝ)
    {δ κ₀ radius α : ℝ} (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hB : 0 < radius) (hα : 0 < α)
    {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (q : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {x : Realized c} {w : Field x}
      {lo β U₀ Cgram Agram ε : ℝ} {z κ : Space3}
      (input : PilotGrazingReciprocalInput cut N δ κ₀ radius lo hi β U₀ Cgram Agram ε z κ)
      {W : PilotGrazingInstalledCosts} {C L d cap err K : ℝ} {rawBand band : Annulus} {E : BumpFrame w},
    PilotGrazingInstalledBank W N C L K d cap ε err z κ rawBand band input.tensor E →
    K = κ₀*(N:ℝ)^(9/4:ℝ) →
    ∀ y p : Space3, ‖y‖ ≤ hi → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ‖y-z‖ ≤ (δ/N)/16 → ‖K • p - κ‖ ≤ radius*K*(δ/N)/2 →
    ∀ v : Amp, SmoothEnergy v → PilotGrazingLocalized c q U N K y p v →
    ∃ a : Fin E.n → Bool → ℝ, normAmp (v - grazingEnergySynthesis E K a) ≤ pilotDecay N 6 := by
  obtain ⟨V,hV,divide⟩ :=
    pilotGrazingDivisionCut hU (le_max_left 1 hi) hα hδ hκ₀ q 7
  obtain ⟨A,_,energy⟩ := pilotGrazingWeightedFields c
  filter_upwards [divide,pilotGrazingInnerApertureBank c cut hi hδ hκ₀ hB hV q 7,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (A+2)] with N divideAt bankAt hN
  intro x w lo β U₀ Cgram Agram ε z κ input W C L d cap err K rawBand band E bank
    hK y p hy hp hp₂ hCross hyz hClose v hv hLoc
  have hKraw : κ₀*(ε^9)⁻¹ = K := input.K_eq.trans hK.symm
  have hKpos : 0 < K := zero_lt_one.trans_le (input.K_ge.trans_eq hKraw)
  have hD : δ*ε^4 = δ/(N:ℝ) := input.d_eq
  let l := Real.sqrt K
  obtain ⟨H,hH,hOdd,a,b,ha,hb,hInitial⟩ := hLoc
  dsimp only at divideAt
  rw [← hK] at divideAt
  choose f hf hApprox using fun s => divideAt (hD ▸ input.d_le) y p z
    (hy.trans (le_max_right _ _)) hp hp₂ hCross hyz (H s) (hH s) (hOdd s)
  have physical := bankAt input bank hKpos
  dsimp only at physical
  rw [hKraw,hD] at physical
  obtain ⟨v₀,a₀,b₀,ha₀,hb₀,hEnd⟩ := physical y p hp₂ hClose f hf
  let h (s : Bool) := fun u => (N:ℂ)^q * (pilotGrazingInnerCut ((δ/(N:ℝ))⁻¹ • (u-z)) : ℂ) *
    pilotGrazingModulate l y p (f s) u
  let G (s : Bool) (i j : Axis) := fun u =>
    (N:ℂ)^q * pilotGrazingModulate l y p (H s i j) u - grazingPolynomialTensor i j (h s) u
  let δ₀ := ((N:ℝ)⁻¹)^7
  have hE := energy (δ := δ₀) (by dsimp only [δ₀]; positivity) a b a₀ b₀ G
    (fun s i j => (hApprox s i j).1)
    (fun i j u => by
      change a.val i j u - a₀.val i j u = _
      rw [ha,ha₀]
      exact (Complex.sub_re _ _).symm)
    (fun i j u => by
      change b.val i j u - b₀.val i j u = _
      rw [hb,hb₀]
      exact (Complex.sub_re _ _).symm)
    (fun s i j => (hApprox s i j).2)
  have h₁ := energyData_amplitude c ((a,0),(b,0))
  have h₂ := energyData_amplitude c ((a₀,0),(b₀,0))
  have h₃ := (x_zero_iff _).mp (grazingEnergySynthesis_smooth E K v₀ 0)
  refine ⟨v₀,(energy_triangle ((x_zero_iff _).mp (hv 0)) h₁ h₃).trans ?_⟩
  have hRight := (energy_triangle h₁ h₂ h₃).trans (add_le_add hE hEnd)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr input.N_pos
  calc
    _ ≤ δ₀ + (A*δ₀ + δ₀) := add_le_add hInitial hRight
    _ = (A+2)*δ₀ := by ring
    _ ≤ (N:ℝ)*δ₀ := mul_le_mul_of_nonneg_right hN (by dsimp only [δ₀]; positivity)
    _ = pilotDecay N 6 := by
      have he : pilotDecay N 6 = ((N:ℝ)⁻¹)^6 := by
        rw [pilotDecay,Real.rpow_neg_eq_inv_rpow,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rw [he,show δ₀ = ((N:ℝ)⁻¹)^7 from rfl,pow_succ',← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]

end QG.Scalar.Measurements.Stations
