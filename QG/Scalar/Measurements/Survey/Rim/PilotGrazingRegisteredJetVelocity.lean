import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds
import QG.Scalar.Measurements.Survey.Rim.StationHessian

/-! The order-zero Hamiltonian velocity on the registered grazing prior. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical

namespace QG.Scalar.Measurements.Stations

open QG.Boson Canonical.Stations Canonical.StationSources
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
open QG.Scalar.Fields QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {F : EinsteinFlow c} {S : History → Tangent}

/-- The order-zero and order-one synthesis estimates give one carrier
power in the joint velocity. The registered Hessian and growth bounds
apply directly to every positive date of the original prior. -/
theorem pilotGrazing_registeredAxisRate (hF : QG.Scalar.Integration.PilotBounds F e S)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    ∃ B ≥ 0, ∀ {χ : Test} {H : Harmonics} {b : ℝ} {P : Prior e χ b H}
      (θ : P.box) {w : Field x} (E : BumpFrame w) {K t : ℝ}, t ∈ Icc 0 P.time → 0 ≤ K →
      ∀ v : Fin E.n → Bool → ℝ,
      normAmp (grazingEnergySynthesis E K v) ≤ M₀ * Real.sqrt K * ‖grazingQuadratureVector v‖ →
      xNorm 1 (grazingEnergySynthesis E K v) ≤ M₁ * (K * Real.sqrt K) * ‖grazingQuadratureVector v‖ →
      let G := grazingAxisRate F (P.z θ.val) E K t
      normAmp (PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
        (B * K) * ‖grazingQuadratureVector v‖ := by
  obtain ⟨r,hr,hrG,hSmall,hessianBound⟩ := hF.hessian
  obtain ⟨A,hA,hessian⟩ := hessianBound r hr.le
  have hGrowth : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  have hCap : F.growth * e.small ≤ r / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * F.growth by positivity)).mp hSmall
    linarith
  let B := Real.sqrt (c.hbar⁻¹ * ((A * M₀) * (4 * A * M₁)))
  refine ⟨B,Real.sqrt_nonneg _,?_⟩
  intro χ H b P θ w E K t ht hK v h₀ h₁
  let z := P.z θ.val
  let y := F.flow (energyData c z) t
  let u := grazingEnergySynthesis E K v
  let g := F.gradient.linearization y u
  let V := ‖grazingQuadratureVector v‖
  have hReg := stationPrior_regular θ
  obtain ⟨_,δ,hδ,hSize,_⟩ := regular_restart e hReg (i := 0) (by simp)
  simp only [Canonical.restart,List.take_zero,Canonical.follow,List.foldl_nil,
    List.getElem?_cons_zero,Option.getD_some,zero_add] at hSize
  obtain ⟨hyS,h₆⟩ := stationPrior_growth hF hReg ht (hδ.1.trans_le hδ.2) (hSize.trans hδ.2)
  have hy₆ : xNorm 6 y ≤ r / 2 := h₆.trans hCap
  have hy : inBall r y := ⟨hyS 2,
    ((lower_X (show 2 ≤ 6 by decide) (hyS 6)).2.trans hy₆).trans_lt (half_lt_self hr)⟩
  have hy₃ : xNorm 3 y ≤ r :=
    ((lower_X (show 3 ≤ 6 by decide) (hyS 6)).2.trans hy₆).trans (half_le_self hr.le)
  have h := hessian hy hyS hy₃ (grazingEnergySynthesis_smooth E K v)
  have hq : normAmp g ≤ A * (M₀ * Real.sqrt K * V) :=
    h.1.trans (mul_le_mul_of_nonneg_left h₀ hA.le)
  have hp : xNorm 1 g ≤ (4 * A) * (M₁ * (K * Real.sqrt K) * V) :=
    h.2.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hsq : normAmp (toAmp c (vectorField g)) ^ 2 ≤ ((B * K) * V) ^ 2 := by
    calc
      _ ≤ c.hbar⁻¹ * (normAmp g * xNorm 1 g) := pilotHamiltonianVelocity_sq (F.gradient.linearization_X y u)
      _ ≤ c.hbar⁻¹ * (A * (M₀ * Real.sqrt K * V) * ((4 * A) * (M₁ * (K * Real.sqrt K) * V))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hq hp (xNorm_nonneg _ _)
          (by dsimp [V]; positivity)) (inv_nonneg.mpr c.quantum.le)
      _ = (c.hbar⁻¹ * ((A * M₀) * (4 * A * M₁))) * K * (Real.sqrt K)^2 * V^2 := by ring
      _ = _ := by
        dsimp only [B]
        rw [Real.sq_sqrt hK,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr c.quantum.le) (by positivity))]
        ring
  have ha := (infraredGenerator_apply (c := c) (F.gradient.linearization_X y u)).1
  dsimp only
  rw [normCongr (grazingAxisRate_synthesis F z E K t v ⟨hy.1,hy.2.trans_le hrG⟩),
    ← ampLp_norm (amplitude_neg ha),ampLp_neg ha,norm_neg,ampLp_norm ha]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

end QG.Scalar.Measurements.Stations
