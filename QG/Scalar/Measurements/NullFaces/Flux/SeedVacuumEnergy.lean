import QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergyRim
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyRead

/-! Closed-radius derivative bounds for the original vacuum even affine read. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Duo Harmonics ModeIndex)
open QG.Canonical.Null (rawEven)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
open private vacuumEnergy_low_read from QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergyRim

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {shape : ℝ}

/-- The vacuum read has closed-radius C¹ representatives with uniform fourth-power
derivative decay. In degrees zero and one the scalar is read without a Volterra correction. -/
theorem SeedDiamondRawInputs.vacuum_physicalAffineRead_evenDerivativeBound
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    FacePolarCertified D →
    ∀ (H : Harmonics) (h v : Source) (Y : ModeIndex → ℝ → Duo) (K : ℝ), 0 ≤ K →
      (∀ j, j.type ≠ .odd → Y j 0 = 0) →
      (∀ j, j.type ≠ .odd → ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y j) r) →
      (∀ j, j.type ≠ .odd → j.degree < 2 → ∀ r ∈ Ioc 0 D.rim, Y j =ᶠ[𝓝 r] rawEven D H v j) →
      (∀ j, j.type ≠ .odd → ∀ r ∈ Icc 0 D.rim,
        ‖Y j r‖ ≤ K / ((j.degree : ℝ)+1)^4 ∧ ‖deriv (Y j) r‖ ≤ K / ((j.degree : ℝ)+1)^4) →
      ∃ C > 0, ∀ j, j.type ≠ .odd → ∃ f : ℝ → ℝ,
        f 0 = 0 ∧ EqOn f (fun r => seedPhysicalAffineRead D H h v Y j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 f r ∧ ‖deriv f r‖ ≤ C / ((j.degree : ℝ)+1)^4 := by
  intro D hD H h v Y K hK hY₀ hY hAgree hBound
  obtain ⟨A,hA,hHigh⟩ := P.highEnergy_read hχ hz hD
  let σ := ‖(Real.sqrt c.hbar)⁻¹‖
  let C := A*K + σ*K + 1
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hσ : 0 ≤ σ := norm_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro j ho
  let W := ((j.degree : ℝ)+1)^4
  have hW : 0 < W := by dsimp [W]; positivity
  by_cases hj : 2 ≤ j.degree
  · obtain ⟨f,hf₀,hfEq,hf⟩ := hHigh j hj (Y j) (K/W) (div_nonneg hK hW.le)
      (hY₀ j ho) (hY j ho) (fun r hr => (hBound j ho r hr).2)
    refine ⟨f,hf₀,?_,?_⟩
    · intro r hr
      change f r = seedPhysicalAffineRead D H h v Y j (D.affine r)
      rw [seedPhysicalAffineRead_eval D H h v Y j hr,ite_eq_right ho,ite_eq_left hj]
      exact hfEq hr
    · intro r hr
      refine ⟨(hf r hr).1, (hf r hr).2.trans ?_⟩
      rw [show A*(K/W) = A*K/W by ring]
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hσ hK]) hW.le
  · let f (r : ℝ) := Y j r 1 / Real.sqrt c.hbar
    refine ⟨f,by simp [f,hY₀ j ho],?_,?_⟩
    · intro r hr
      change f r = seedPhysicalAffineRead D H h v Y j (D.affine r)
      rw [vacuumEnergy_low_read P hχ hz H h v Y j ho (Nat.lt_of_not_ge hj) r hr]
      exact congrArg (fun y : Duo => y 1 / Real.sqrt c.hbar)
        (hAgree j ho (Nat.lt_of_not_ge hj) r hr).eq_of_nhds
    · intro r hr
      have hYr := (contDiffAt_pi.mp (hY j ho r hr 1)) 1
      refine ⟨hYr.div_const _,?_⟩
      have hDer := ((hasDerivAt_pi.mp (hY j ho r hr 1).differentiableAt_one.hasDerivAt) 1).div_const
        (Real.sqrt c.hbar)
      rw [show deriv f r = deriv (Y j) r 1 / Real.sqrt c.hbar from hDer.deriv,div_eq_mul_inv,norm_mul]
      have hMul := mul_le_mul_of_nonneg_right
        ((norm_le_pi_norm (deriv (Y j) r) 1).trans (hBound j ho r hr).2) hσ
      refine hMul.trans ?_
      rw [show (K/W)*σ = σ*K/W by ring]
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hA₀ hK]) hW.le

end QG.Scalar.Laboratory
