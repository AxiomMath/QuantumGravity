import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingHighPass
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingProjected
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRotation
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakEstimate

/-! Recover the odd tensor condition from covariance of the actual propagation. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory ScalarModel ScalarModel.Null Boson Canonical
open Barriers (modes)
open QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency)
open Geometry.DifferenceProof (mapValid normCongr)
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Order used for the squared radial defect, separation of the two
carriers, and the constant in the inverse energy comparison. -/
def pilotGrazingRepairOrder (q : ℕ) : ℕ := 16*(8*(q+16))+6+2*q+1+1

private theorem covariant_orders (q : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ ((N:ℝ)⁻¹)^pilotGrazingRepairOrder q →
    x ≤ ((N:ℝ)⁻¹)^9 ∧ C*x ≤ ((N:ℝ)⁻¹)^(16*(8*(q+16))+6+2*q+1) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), tendsto_natCast_atTop_atTop.eventually_ge_atTop C]
    with N hN hC
  intro x hx h
  have hn : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
  have hN₀ := zero_lt_one.trans_le hn
  refine ⟨h.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hn) ?_),?_⟩
  · unfold pilotGrazingRepairOrder
    omega
  · refine (mul_le_mul hC h hx (Nat.cast_nonneg N)).trans_eq ?_
    rw [pilotGrazingRepairOrder, pow_succ, mul_left_comm, mul_inv_cancel₀ hN₀.ne', mul_one]

/-- A projected two-sign approximation in energy suffices on every
grazing arm. Only the propagated solution has to come from an odd
input and a rotation-equivariant map. -/
theorem pilotGrazingCovariant (c : Constants) (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    (q : ℕ) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let K := κ i * frequency N i
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ H : Bool → Axis → Axis → 𝓢(Space3, ℂ), (∀ s a b, H s a b ∈ U) →
    let m := fun s => pilotGrazingSpectrum N q K y p (H s)
    let u := m false + realMate (m true)
    (∀ s k, Screen k (m s k)) → (∀ k, ‖k‖ < 1 → u k = 0) → Amplitude (toEnergy c u) →
    ∀ {T : Amp → Amp}, StationRotationMap T → ∀ {g : Amp}, Amplitude g →
    (∀ j : ModeIndex, j.type ≠ .odd → ∀ z : ℝ → ℂ, MemLp z 2 volume →
      pairAmp (BH.mode modes j z) g = 0) →
    ∀ v : Amp, Amplitude v → T g =ᵐ[volume] toAmp c v →
    normAmp (v - toEnergy c u) ≤ ((N:ℝ)⁻¹)^pilotGrazingRepairOrder q →
      PilotGrazingLocalized c (q+2) V N K y p v := by
  obtain ⟨P,hP,cut⟩ := pilotGrazingHighPass c
  obtain ⟨V,hV,project⟩ := pilotGrazingProjected c κ hκ q hU hR hα
  refine ⟨V,hV,?_⟩
  filter_upwards [project, ordinary_carriers κ hκ,
    covariant_orders q (Real.sqrt c.hbar)⁻¹,
    pilotGrazingWeakEstimate hU R q (16*(8*(q+16))+6)] with N install carriers rate separate
  intro i hi K y p hy hp hp' cross H hH m u screen high hu T hT g hg odd v hv evol err
  have valid := mapValid hT.1 hg
  have hPT := hP.comp hT
  have hCut := Geometry.boundedReal_congr hP.1 valid (amplitude_congr evol valid) evol
  obtain ⟨he,ha⟩ := rate _ (Real.sqrt_nonneg _) err
  have hnear : normAmp (P (T g) - u) ≤ ((N:ℝ)⁻¹)^(16*(8*(q+16))+6+2*q+1) := by
    rw [normCongr (hCut.sub (EventuallyEq.rfl (f := u)))]
    exact (cut v u hv hu high).trans ha
  have defect := separate (carriers i hi).1 y p hy hp H hH screen
    (P (T g)) (mapValid hPT.1 hg) (hPT.grazingWeakOdd hg odd) hnear
  exact install i hi y p hy hp hp' cross H hH screen defect v hv he

end QG.Scalar.Measurements.Stations
