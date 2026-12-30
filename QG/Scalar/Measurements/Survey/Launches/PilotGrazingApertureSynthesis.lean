import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalSynthesis
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingApertureEnergy
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCubeTruncate
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

/-! Truncation in the normalized endpoint cube yields an installed approximation in physical energy. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric QG.ScalarModel QG.Boson QG.Canonical QG.Scalar.Geometry
open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff Topology

set_option autoImplicit false

open private physical_launch_tensor physical_real_label from
  QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

private theorem apertureRealLabel (cut : ContDiffBump (0 : Space3)) {H : Set Space3}
    (hc : IsCompact H) {h : Space3 → ℂ} (hs : ContDiff ℝ ∞ h)
    (hZero : ∀ y ∉ H, h y = 0) (hAnn : ∀ y ∈ H, cut.rOut < ‖y‖) :
    ∃ q : TT, ∀ i j y, q.val i j y = (grazingCartesianTensor cut i j h y).re := by
  let F (i j : Axis) (y : Space3) := (1:ℂ) * grazingCartesianTensor cut i j h y
  obtain ⟨hF, hF₀, hS, hT, hD⟩ := physical_launch_tensor cut hs hc.isClosed hZero hAnn 1
  let q := physical_real_label F hF (fun i j => HasCompactSupport.intro hc (hF₀ i j))
    hS hT hD Complex.reCLM
  refine ⟨q, fun i j y => ?_⟩
  change ((1:ℂ) * grazingCartesianTensor cut i j h y).re = _
  rw [one_mul]

/-- Use the original compact aperture for the physical pair and the
truncated series for its approximation in the two-slot installed span. -/
theorem pilotGrazingApertureSynthesis (c : Constants) (cut : ContDiffBump (0 : Space3)) (hi : ℝ) :
    ∃ A ≥ (1:ℝ), ∀ {x : Realized c} {w : Field x} {N : ℕ}
      {δ κ₀ radius lo α U Cgram Agram ε : ℝ} {z κ : Space3}
      (input : PilotGrazingReciprocalInput cut N δ κ₀ radius lo hi α U Cgram Agram ε z κ)
      {W : PilotGrazingInstalledCosts} {C L d cap err K : ℝ} {rawBand band : Annulus} {E : BumpFrame w},
    PilotGrazingInstalledBank W N C L K d cap ε err z κ rawBand band input.tensor E →
    0 < K → ∀ f : Bool → Space3 → ℂ, (∀ s, ContDiff ℝ ∞ (f s)) →
    (∀ s x, x ∈ tsupport (f s) → ∀ i : Fin 3, |x i| ≤ 1/3) →
    let D := δ*ε^4
    let S := pilotGrazingReciprocalSites D (κ₀*(ε^9)⁻¹) radius κ
    let h := fun s (y : Space3) => f s (D⁻¹ • (y-z))
    let wgt := fun s n => (1+‖grazingReciprocalSite (2*Real.pi) n‖)^4 * ‖pilotGrazingCubeCoefficient (f s) n‖
    ∀ {μ : ℝ}, 0 ≤ μ → (∀ s, Summable (wgt s) ∧ (∑' n : {n // n ∉ S}, wgt s n.val) ≤ μ) →
    ∃ (v : Fin E.n → Bool → ℝ) (q p : TT),
      (∀ i j y, q.val i j y = (grazingCartesianTensor cut i j (h false) y).re) ∧
      (∀ i j y, p.val i j y = (grazingCartesianTensor cut i j (h true) y).re) ∧
      normAmp (energyData c ((q,0),(p,0)) - grazingEnergySynthesis E K v) ≤ A*(D⁻¹)^4 * μ := by
  obtain ⟨B, hB, truncate⟩ := pilotGrazingCubeTruncate
  obtain ⟨J, hJ, estimate⟩ := pilotGrazingApertureEnergy c cut (hi+3)
  refine ⟨J*B, one_le_mul_of_one_le_of_one_le hJ hB, ?_⟩
  intro x w N δ κ₀ radius lo α U Cgram Agram ε z κ input W C L d cap err K rawBand band E
    bank hK f hf hs D S h wgt μ hμ hTail
  have hD : 0 < D := input.d_pos
  have hD₁ : D ≤ 1 := input.d_le
  let a (s : Bool) (n : Fin 3 → ℤ) := pilotGrazingCubeCoefficient (f s) n *
    grazingCarrierPhase (-(grazingReciprocalSite (2*Real.pi/D) n)) z
  let g (s : Bool) (y : Space3) := ((pilotGrazingCubeTest (D⁻¹ • (y-z)) : ℝ) : ℂ) *
    ∑ n ∈ S, a s n * grazingCarrierPhase (grazingReciprocalSite (2*Real.pi/D) n) y
  have hTrunc (s : Bool) := truncate (hf s) (hs s) S hD hD₁ z (hTail s).1
  have hHSmooth (s : Bool) : ContDiff ℝ ∞ (h s) := (hTrunc s).1
  have hGSmooth (s : Bool) : ContDiff ℝ ∞ (g s) := (hTrunc s).2.1
  have hz : ‖z‖ ≤ hi+1 := mem_closedBall_zero_iff.mp input.centre
  have hOff (s : Bool) (y : Space3) (hy : hi+3 < ‖y‖) : h s y = g s y := by
    have hDist : ‖y‖ ≤ ‖y-z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-z) z
    exact (hTrunc s).2.2.1 y (by linarith)
  let H := grazingDilatedSupport pilotGrazingCubeSupport z D
  have hCompact : IsCompact H := grazingDilatedSupport_compact pilotGrazingCubeSupport_compact z D
  have hZero (s : Bool) (y : Space3) (hy : y ∉ H) : h s y = 0 := by
    by_contra hNonzero
    let u := D⁻¹ • (y-z)
    have hMem : u ∈ tsupport (f s) := subset_tsupport _ hNonzero
    have hCube : u ∈ pilotGrazingCubeSupport := fun i => (hs s u hMem i).trans (by norm_num)
    apply hy
    refine ⟨u,hCube,?_⟩
    change z + D • (D⁻¹ • (y-z)) = y
    rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul, add_sub_cancel]
  obtain ⟨q, hq⟩ := apertureRealLabel cut hCompact (hHSmooth false) (hZero false) input.annular
  obtain ⟨p, hp⟩ := apertureRealLabel cut hCompact (hHSmooth true) (hZero true) input.annular
  obtain ⟨v, q', p', hExact, hq', hp'⟩ := bank.reciprocalSynthesis input hK a
  let η := B*(D⁻¹)^4*μ
  have hη : 0 ≤ η := by
    dsimp only [η]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hB) (pow_nonneg (inv_nonneg.mpr hD.le) _)) hμ
  have hJet (s : Bool) (m : ℕ) (hm : m ≤ 4) (y : Space3) :
      ‖iteratedFDeriv ℝ m (h s - g s) y‖ ≤ η :=
    ((hTrunc s).2.2.2 m hm y).trans (mul_le_mul_of_nonneg_left (hTail s).2
      (mul_nonneg (zero_le_one.trans hB) (pow_nonneg (inv_nonneg.mpr hD.le) _)))
  refine ⟨v, q, p, hq, hp, ?_⟩
  rw [hExact]
  exact (estimate hη h g hHSmooth hGSmooth hOff hJet q p q' p' hq hp hq' hp').trans_eq (by
    dsimp only [η]
    ring)

end QG.Scalar.Measurements.Stations
