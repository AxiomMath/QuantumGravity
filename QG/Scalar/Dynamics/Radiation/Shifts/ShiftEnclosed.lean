import QG.Scalar.Dynamics.Radiation.Shifts.ShiftBlock
import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow
import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftControl
import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftEligible

/-! The enclosing multipliers give the large-dyad crossing and keep the
placement fixed on the propagating approximation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace ShiftRows

variable {c : Constants} {R : ShiftRows c}

/-- The low-side tests and the original hard patches are common to all
changes. The scale in the exterior condition is the entering ordinary dyad. -/
def Enclosed (R : ShiftRows c) : Prop :=
  (∃ K ≥ (20 : ℝ), ∃ w : ℝ → ℝ, subpower atTop id w 0 ∧
    R.low = ShiftLowTest c K w R.patch) ∧
  ∀ᶠ d : ℝ in atTop, ∀ i : ResponseRetainedRow, (2 : ℝ)^i.2.2 = d →
    ShiftExterior c (impulseHardThreshold R.C d) (responseRetainedPatchAt R.patch i)

theorem Enclosed.cross (hR : R.Enclosed) (U : ℝ → ℝ → Unitary completedHilbert completedHilbert)
    (hU : ShiftShellMotion c U) : R.Cross U := by
  obtain ⟨⟨K,hK,w,hw,hLow⟩,hPatch⟩ := hR
  obtain ⟨H,hNormal,hMark⟩ := hU
  intro δ N hδ hN
  obtain ⟨θ,ρ,hθ,hθ',hρ,hρθ,hερ,hLarge⟩ := shift_eligible hδ
  have hSmall : θ < 1/10000 := by linarith
  obtain ⟨D,hD,B,_,d₁,hd₁,hShell⟩ := sharp_shift_shell_retained_marked c hNormal hMark
    R.hC hδ hθ hθ' hρ hρθ (show 0 ≤ N+1 by linarith)
  obtain ⟨d₂,_,hControl⟩ := R.control (H := H) hD hρ hρθ hθ hSmall hερ
  obtain ⟨d₃,_,hMiss⟩ := shiftLowTest_miss c (H := H) hK hw R.hC hD hρ.le hρθ hθ hSmall
  obtain ⟨d₄,_,hFar⟩ := shiftLowTest_miss c (H := H) hK hw R.hC hD le_rfl
    (show 0 < θ/10 by positivity) hθ hSmall
  have hCuts : ∀ᶠ d : ℝ in atTop, d₁ ≤ d ∧ d₂ ≤ d ∧ d₃ ≤ d ∧ d₄ ≤ d ∧ B ≤ d ∧
      ∀ i : ResponseRetainedRow, (2 : ℝ)^i.2.2 = d →
        ShiftExterior c (impulseHardThreshold R.C d) (responseRetainedPatchAt R.patch i) := by
    filter_upwards [eventually_ge_atTop d₁,eventually_ge_atTop d₂,eventually_ge_atTop d₃,
      eventually_ge_atTop d₄,eventually_ge_atTop B,hPatch] with d h₁ h₂ h₃ h₄ hB hp
    exact ⟨h₁,h₂,h₃,h₄,hB,hp⟩
  obtain ⟨d₀,hCuts⟩ := eventually_atTop.mp hCuts
  filter_upwards [hLarge d₀,hControl] with L hLarge hControl
  intro t A T ht hA hT v i hi hPrice d hd
  obtain ⟨hL,hd₀,hLd,hClock⟩ := hLarge ht hT hd
  obtain ⟨h₁,h₂,h₃,h₄,hB,hP⟩ := hCuts d hd₀
  obtain ⟨z,_,hErr,hz,hTT⟩ := hShell R.R₀ R.patch R.top R.order v i h₁ hL ht hLd
    hClock (responseRetainedPatchAt R.patch i) (hP i rfl) (fun _ _ hp => hp)
  have hA₁ : 1 ≤ A := (le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans hL) (sq_nonneg t))).trans hA
  have hz' : ShiftShellColumn c D R.C d (if d ≤ L^8 then ρ else 0) θ z :=
    fun n => (hz n).mono fun _ hk σ hσ => (hk σ hσ).imp_right And.left
  obtain ⟨hCap,hRows⟩ := hControl hT hA₁ v z i h₂ hi hPrice hz' hTT
  refine ⟨z,hCap,⟨?_,hRows⟩,hErr.trans (mul_le_mul_of_nonneg_right
    (shift_absorb_dyad (hd₁.trans h₁) hB) (norm_nonneg _))⟩
  rw [hLow]
  by_cases h : (2:ℝ)^i.2.2 ≤ L^8
  · exact hMiss R.R₀ R.hR R.patch R.top R.order v z i h₃
      (by rw [ite_eq_left h] at hz; exact hz) hTT
  · exact hFar R.R₀ R.hR R.patch R.top R.order v z i h₄
      (by rw [ite_eq_right h] at hz; exact hz) hTT

theorem Enclosed.blocks (hR : R.Enclosed)
    (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) (hU : ShiftBlock R U) :
    R.Cross U := hU.cross hR.cross

/-- A placement inside a block fixes the tagged approximant of the
incoming motion. The outgoing motion uses the same incoming column. -/
theorem OnShell.placement (hR : R.Enclosed) {P : Unitary completedHilbert completedHilbert}
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → P v = v) :
    R.OnShell (fun _ _ => P) := by
  intro W hW U hU δ N hδ hN
  have hN' : 0 < N+1 := by positivity
  filter_upwards [hR.cross U hU δ (N+1) hδ hN',hW U hU δ (N+1) hδ hN',
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 3,eventually_ge_atTop (1 : ℝ)]
    with L hIn hOut hThree hL
  intro t A T ht hA hT v i hi hPrice d hd
  have hl := zero_le_one.trans hL
  have hd₃ : 3 ≤ d := hThree.trans ((Real.rpow_le_rpow hl
    (le_mul_of_one_le_right hl hT) hδ.le).trans ((le_mul_of_one_le_left
      (Real.rpow_nonneg (mul_nonneg hl (zero_le_one.trans hT)) _)
      (le_add_of_nonneg_right (mul_nonneg hl (sq_nonneg t)))).trans hd))
  obtain ⟨y,_,hy,he⟩ := hIn ht hA hT v i hi hPrice hd
  obtain ⟨z,hz,hz',he'⟩ := hOut ht hA hT v i hi hPrice hd
  let a := U L t (R.col v i)
  let e := d^(-(N+1))*‖R.col v i‖
  have hDiff : ‖P a-a‖ ≤ e+e := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
    refine add_le_add ?_ (by rw [norm_sub_rev]; exact he)
    calc
      _ = ‖P a-P y‖ := by rw [hFix y hy.1]
      _ = ‖a-y‖ := by rw [← map_sub,LinearIsometryEquiv.norm_map]
      _ ≤ e := he
  refine ⟨z,hz,hz',?_⟩
  change ‖W L t (P a)-z‖ ≤ _
  calc
    _ ≤ ‖W L t (P a)-W L t a‖ + ‖W L t a-z‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ e+e+e := by
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact add_le_add hDiff he'
    _ = 3*d^(-(N+1))*‖R.col v i‖ := by dsimp only [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_absorb_dyad (by linarith) hd₃) (norm_nonneg _)

end ShiftRows

end QG.Scalar.Dynamics.Radiation
