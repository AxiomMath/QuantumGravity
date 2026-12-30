import QG.Scalar.BlackHoles.Records.Histories.ThermalLipschitz
import QG.Scalar.BlackHoles.Records.Histories.ThermalTransmission

/-! The canonical barrier supplies the frequency-summable envelope for thermal drift. -/

noncomputable section
open scoped Classical NNReal

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Scalar.Barriers

theorem thermalSummand_lipschitz_envelope (d : Mesh) (F : Barrier) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ L : ℕ → ℝ, Summable L ∧ (∀ j, 0 ≤ L j) ∧
      ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x₀ ≤ x → x₀ ≤ y →
        |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
          (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ L j * |x - y| := by
  have hδ : 0 < d.δ := d.positive.2.1
  have hr : 0 < d.rate := d.positive.2.2.2.2.2.1
  have hmode (i : ModeIndex) := transmission_deriv_uniform F i.type i.degree
    i.high (mul_pos hx₀ hδ)
  choose C hC hbound using hmode
  let B : ℝ := ∑ i ∈ d.list, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  apply thermalSummand_lipschitz_envelope_of_transmission_deriv d F hx₀ hB
  intro i hi z hz
  have hz₀ := (mul_pos hx₀ hδ).trans_le hz
  exact (hbound i z hz).trans ((Finset.single_le_sum (fun m _ => hC m) hi).trans
    (le_mul_of_one_le_right hB (Real.one_le_exp (mul_nonneg hr.le hz₀.le))))

theorem drift_lipschitzOnWith (d : Mesh) (F : Barrier) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ K : ℝ≥0, LipschitzOnWith K (drift d F) (Set.Ici x₀) := by
  obtain ⟨_, hsum, hnonneg, hbound⟩ := thermalSummand_lipschitz_envelope d F hx₀
  exact drift_lipschitzOnWith_of_thermalSummand_envelope d F hx₀ hsum hnonneg hbound


end QG.Scalar.Records
