import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowEnergyRead

/-! Closed-radius representatives and angular decay for the literal even affine read. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex Harmonics)
open QG.Canonical.Null (Strict rawEven)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- Radial representatives of the original even affine reads retain the fourth-power derivative decay
of the smooth raw modes uniformly through the vertex and marked rim. -/
theorem SeedDiamondRawInputs.physicalAffineRead_evenDerivativeBound (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → Strict D B true →
    ∀ (H : Harmonics) (h v : Source) (Y : ModeIndex → ℝ → Duo) (K : ℝ), 0 ≤ K →
      (∀ j, j.type ≠ .odd → Y j 0 = 0) →
      (∀ j, j.type ≠ .odd → ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y j) r) →
      (∀ j, j.type ≠ .odd → j.degree < 2 → ∀ r ∈ Ioc 0 D.rim, Y j =ᶠ[𝓝 r] rawEven D H v j) →
      (∀ j, j.type ≠ .odd → ∀ r ∈ Icc 0 D.rim,
        ‖Y j r‖ ≤ K / ((j.degree : ℝ)+1)^4 ∧ ‖deriv (Y j) r‖ ≤ K / ((j.degree : ℝ)+1)^4) →
      ∃ C > 0, ∀ j, j.type ≠ .odd → ∃ f : ℝ → ℝ,
        f 0 = 0 ∧ EqOn f (fun r => seedPhysicalAffineRead D H h v Y j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 f r ∧ ‖deriv f r‖ ≤ C / ((j.degree : ℝ)+1)^4 := by
  intro D hD hStrict H h v Y K hK hY₀ hY hAgree hBound
  obtain ⟨A,hA,hHigh⟩ := P.highEnergy_read hχ hz hD
  obtain ⟨Q,hQ,hLow⟩ := P.lowEnergy_read hχ hz hStrict
  let S := ‖(Real.sqrt c.hbar)⁻¹‖
  let C := A*K + Q*(K*S) + 1
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hS : 0 ≤ S := norm_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro j hj
  let W := ((j.degree : ℝ)+1)^4
  have hW : 0 < W := by dsimp [W]; positivity
  by_cases hdeg : 2 ≤ j.degree
  · obtain ⟨f,hf₀,hfEq,hf⟩ := hHigh j hdeg (Y j) (K/W) (div_nonneg hK hW.le)
      (hY₀ j hj) (hY j hj) (fun r hr => (hBound j hj r hr).2)
    refine ⟨f,hf₀,?_,?_⟩
    · intro r hr
      change f r = seedPhysicalAffineRead D H h v Y j (D.affine r)
      rw [seedPhysicalAffineRead_eval D H h v Y j hr,ite_eq_right hj,ite_eq_left hdeg]
      exact hfEq hr
    · intro r hr
      refine ⟨(hf r hr).1, (hf r hr).2.trans ?_⟩
      rw [show A*(K/W) = A*K/W by ring]
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hQ₀ (mul_nonneg hK hS)]) hW.le
  · let Z (r : ℝ) := Y j r 1 / Real.sqrt c.hbar
    let y (r : ℝ) := rawEven D H v j r 1 / Real.sqrt c.hbar
    have hEq : EqOn y Z (Ioc 0 D.rim) := fun r hr =>
      congrArg (fun x : Duo => x 1 / Real.sqrt c.hbar)
        (hAgree j hj (Nat.lt_of_not_ge hdeg) r hr).eq_of_nhds.symm
    have hZ (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m Z r :=
      ((contDiffAt_pi.mp (hY j hj r hr m)) 1).div_const _
    have hZd (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ‖deriv Z r‖ ≤ (K/W)*S := by
      have hDer := (((hasDerivAt_pi.mp ((hY j hj r hr 1).differentiableAt_one.hasDerivAt)) 1).div_const
        (Real.sqrt c.hbar)).deriv
      rw [show deriv Z r = deriv (Y j) r 1 / Real.sqrt c.hbar from hDer,div_eq_mul_inv,norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ _).trans (hBound j hj r hr).2) hS
    obtain ⟨f,hf₀,hfEq,hf⟩ := hLow (mul_nonneg (div_nonneg hK hW.le) hS) hEq hZ hZd (j.degree = 0)
    refine ⟨f, hf₀.trans (by simp [Z,hY₀ j hj]), ?_,?_⟩
    · intro r hr
      change f r = seedPhysicalAffineRead D H h v Y j (D.affine r)
      rw [seedPhysicalAffineRead_eval D H h v Y j hr,ite_eq_right hj,ite_eq_right hdeg]
      by_cases hm : j.degree = 0
      · simpa only [ite_eq_left hm] using (hfEq hr).symm
      · simpa only [ite_eq_right hm] using (hfEq hr).symm
    · intro r hr
      refine ⟨(hf r hr).1, (hf r hr).2.trans ?_⟩
      rw [show Q*((K/W)*S) = Q*(K*S)/W by ring]
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg hA₀ hK]) hW.le

end QG.Scalar.Laboratory
