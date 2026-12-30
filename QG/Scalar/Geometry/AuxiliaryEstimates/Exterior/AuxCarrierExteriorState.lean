import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorSource
import QG.Scalar.Geometry.Spacetime.HarmonicStateNorm

/-! Exterior wave forcing expressed in the uncommuted and once-commuted ADM states. -/

noncomputable section
open Set Matrix QG.ScalarModel
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge QG.Scalar.Fields

/-- The field offsets and all of their first coordinate derivatives. -/
def carrierExteriorWaveField (Z : Development) : ReducedComponent ⊕ ReducedRate → Function4 :=
  Sum.elim (carrierField Z) (fun i => d4 (carrierField Z i.2) i.1)

/-- The nonlinear wave forcing is bounded by the first-order state of the
uncommuted and commuted system. The constant is uniform under a fixed
bound on the first derivatives in exterior coordinates. -/
theorem exists_carrierExterior_box_state_bound (c : Constants) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four}, IsOpen O →
      (∀ i j, ContDiffOn ℝ 3 (fun p => Z.1 p i j) O) → ContDiffOn ℝ 3 Z.2 O →
      (∀ p ∈ O, (Z.1 p).det ≠ 0) → (∀ p ∈ O, (Z.1 p)⁻¹ 0 0 ≠ 0) →
      (∀ p ∈ O, waveGauge Z.1 p) → (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      ∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε →
      ∀ (N : Function4) (V : Four → Axis → ℝ), N p ≠ 0 →
      ∀ {R : ℝ}, 0 ≤ R → (∀ j k, ‖d4 (carrierField Z j) k p‖ ≤ R) →
      let U := fun i => admScalarWaveState N V (carrierExteriorWaveField Z i) p
      ∀ i, ‖box Z.1 (carrierExteriorWaveField Z i) p‖ ≤
        C * R * (R + 1) * admJetFactor (N p) (V p) * ‖U‖ := by
  obtain ⟨ε,hε,C,hC,h⟩ := exists_carrierExterior_box_jet_bounds c
  refine ⟨ε,hε,C,hC,?_⟩
  intro Z O hO hg hφ hInv h00 hGauge hEq p hp hChart N V hn R hR hFirst U i
  let A := admJetFactor (N p) (V p) * ‖U‖
  have hA : 0 ≤ A := mul_nonneg (zero_le_one.trans (admJetFactor_ge_one ..)) (norm_nonneg _)
  have hJet (a : ReducedComponent ⊕ ReducedRate) (k : Index) :
      ‖d4 (carrierExteriorWaveField Z a) k p‖ ≤ A := by
    rw [Real.norm_eq_abs]
    refine (adm_wave_state_first_jet (V := V) _ hn k).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm U a) (zero_le_one.trans (admJetFactor_ge_one ..))
  let B := min R A
  have hB : 0 ≤ B := le_min hR hA
  have hBR : B ≤ R := min_le_left ..
  have hBA : B ≤ A := min_le_right ..
  obtain ⟨hValue,hComm⟩ := h hO hg hφ hInv h00 hGauge hEq p hp hChart hB hA
    (fun j k => le_min (hFirst j k) (hJet (.inl j) k))
    (fun j k l => hJet (.inr (k,j)) l)
  have hSq : B ^ 2 ≤ R * A := by
    rw [pow_two]
    exact mul_le_mul hBR hBA hB hR
  have hR₁ : 1 ≤ R + 1 := by linarith
  have he : C * R * (R + 1) * admJetFactor (N p) (V p) * ‖U‖ = C * R * (R + 1) * A := by
    dsimp [A]
    ring
  rw [he]
  cases i with
  | inl j =>
    exact (hValue j).trans <| (mul_le_mul_of_nonneg_left hSq hC).trans (by
      calc
        C * (R * A) = (C * R) * A := by ring
        _ ≤ C * R * (R + 1) * A :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hC hR) hR₁) hA)
  | inr i =>
    refine (hComm i.2 i.1).trans ?_
    calc
      C * B * (B ^ 2 + A) ≤ C * R * (R * A + A) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBR hC) (add_le_add_left hSq _) (by positivity) (by positivity)
      _ = _ := by ring

end QG.Scalar.Geometry.AuxiliaryPrice
