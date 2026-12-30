import QG.Scalar.Measurements.Survey.Launches.PilotGrazingApertureSynthesis
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCubeDetuning
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingApertureRate

/-! Rapid approximation of a compact grazing aperture by the installed span. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.Boson QG.Canonical QG.Scalar.Geometry
open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff Topology

set_option autoImplicit false

/-- A detuned smooth aperture with the prescribed derivative budget has a rapidly accurate
approximation in the installed two-slot grazing span. -/
theorem pilotGrazingApertureApprox (c : Constants) (cut : ContDiffBump (0 : Space3)) (hi : ℝ)
    {δ κ₀ radius : ℝ} (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hB : 0 < radius) (q r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    let m := 8*(q+r+16)
    ∀ᶠ N : ℕ in atTop, ∀ {x : Realized c} {w : Field x}
      {lo α U Cgram Agram ε : ℝ} {z κ : Space3}
      (input : PilotGrazingReciprocalInput cut N δ κ₀ radius lo hi α U Cgram Agram ε z κ)
      {W : PilotGrazingInstalledCosts} {C L d cap err K : ℝ} {rawBand band : Annulus} {E : BumpFrame w},
    PilotGrazingInstalledBank W N C L K d cap ε err z κ rawBand band input.tensor E →
    0 < K →
    let D := δ*ε^4
    let Kraw := κ₀*(ε^9)⁻¹
    ∀ ξ : Space3, ‖ξ‖ ≤ 3*D*Kraw → ‖ξ-D • κ‖ ≤ radius*Kraw*D^2/2 →
    ∀ f : Bool → Space3 → ℂ, (∀ s, ContDiff ℝ ∞ (f s)) →
    (∀ s x, x ∈ tsupport (f s) → ∀ i : Fin 3, |x i| ≤ 1/3) →
    (∀ s x, ‖iteratedFDeriv ℝ (m+8) (fun y => grazingCarrierPhase (-ξ) y * f s y) x‖ ≤
       M * (N:ℝ)^(q + ((m+8:ℕ):ℝ)/8)) →
    let h := fun s (y : Space3) => f s (D⁻¹ • (y-z))
    ∃ (v : Fin E.n → Bool → ℝ) (q p : TT),
      (∀ i j y, q.val i j y = (grazingCartesianTensor cut i j (h false) y).re) ∧
      (∀ i j y, p.val i j y = (grazingCartesianTensor cut i j (h true) y).re) ∧
      normAmp (energyData c ((q,0),(p,0)) - grazingEnergySynthesis E K v) ≤ ((N:ℝ)⁻¹)^r := by
  intro m
  obtain ⟨A₁, _, synthesize⟩ := pilotGrazingApertureSynthesis c cut hi
  obtain ⟨A₂, _, detuning⟩ := pilotGrazingCubeDetuning m
  let A := max A₁ (max A₂ M)
  have hA₁A : A₁ ≤ A := le_max_left _ _
  have hA₂A : A₂ ≤ A := (le_max_left A₂ M).trans (le_max_right A₁ _)
  have hMA : M ≤ A := (le_max_right A₂ M).trans (le_max_right A₁ _)
  have hA : 1 ≤ A := hM.trans hMA
  filter_upwards [pilotGrazingApertureRate hδ hκ₀ hB q r hA] with N hRate
  intro x w lo α U Cgram Agram ε z κ input W C L d cap err K rawBand band E bank hK
    D Kraw ξ hξ hClose f hf hs hDeriv
  let S := pilotGrazingReciprocalSites D Kraw radius κ
  let gap := radius*Kraw*D^2/2
  let B := A * (N:ℝ)^(q + ((m+8:ℕ):ℝ)/8)
  have hB₀ : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hDeriv' (s : Bool) (y : Space3) :
      ‖iteratedFDeriv ℝ (m+8) (fun x => grazingCarrierPhase (-ξ) x * f s x) y‖ ≤ B :=
    (hDeriv s y).trans (mul_le_mul_of_nonneg_right hMA (by positivity))
  obtain ⟨hGap, hRate⟩ := hRate input
  obtain ⟨hSep, hFinal⟩ := hRate ξ hξ hClose
  let μ := A * (1+‖ξ‖)^8 * B / gap^m
  have hμ : 0 ≤ μ := by
    dsimp only [μ]
    have hGap₀ : 0 ≤ gap := zero_le_one.trans hGap
    positivity
  let wgt (s : Bool) (n : Fin 3 → ℤ) :=
    (1+‖grazingReciprocalSite (2*Real.pi) n‖)^4 * ‖pilotGrazingCubeCoefficient (f s) n‖
  have hTail (s : Bool) :
      Summable (wgt s) ∧ (∑' n : {n // n ∉ S}, wgt s n.val) ≤ μ := by
    obtain ⟨hSum, hTail⟩ := detuning (hf s) (hs s) ξ hB₀ (hDeriv' s)
    refine ⟨hSum, (hTail S hGap hSep).trans ?_⟩
    dsimp only [μ]
    have hGap₀ : 0 ≤ gap := zero_le_one.trans hGap
    gcongr
  obtain ⟨v, q₀, p₀, hq, hp, hEnergy⟩ := synthesize input bank hK f hf hs hμ hTail
  refine ⟨v, q₀, p₀, hq, hp, hEnergy.trans (le_trans ?_ hFinal)⟩
  gcongr

end QG.Scalar.Measurements.Stations
