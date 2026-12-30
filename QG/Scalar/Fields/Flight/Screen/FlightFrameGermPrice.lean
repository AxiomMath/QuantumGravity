import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbol

/-! Replacing the principal extension leaves a controlled Schwartz
error in the raw row. The constant is independent of the carrier
centre, the Gaussian, the phase and the polynomial coefficients. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)

theorem flight_frame_germ_price (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3,
    ∀ d : ℕ → Space3 → ℂ, (∀ i ≤ n, Measurable (d i)) →
    (∀ i ≤ n, ∀ X, (1+‖X‖)^3 * ‖d i X‖ ≤ M*(l⁻¹)^(k+1)) →
      ∃ u : FourierLp, ‖u‖ ≤ C*(l⁻¹)^(k+1) ∧
        ⇑u =ᵐ[volume] fun z =>
          ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
            ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i * d i (l • (z-y)) := by
  obtain ⟨B,hB,h⟩ := pilotGrazingSeries_L2
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  have hB₀ := zero_le_one.trans hB
  refine ⟨B*((n:ℝ)+1)*M,by positivity,?_⟩
  intro l hl y p d hd hD
  have hl₀ := zero_lt_one.trans_le hl
  let X := fun z => l • (z-y)
  let ε := ((l⁻¹:ℝ):ℂ)
  let R := (l⁻¹)^(k+1)
  let f := fun z => ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
    ∑ i ∈ Finset.range (n+1), ε^i * d i (X z)
  have hε : ‖ε‖ ≤ 1 := by
    rw [show ε = ((l⁻¹:ℝ):ℂ) by rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hl
  have hX : Measurable X := by unfold X; fun_prop
  have hf : Measurable f := by
    refine Measurable.mul ?_ (Finset.measurable_sum _ fun i hi =>
      measurable_const.mul ((hd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).comp hX))
    unfold grazingCarrierPhase
    fun_prop
  have hWeighted (z : Space3) :
      (1+‖X z‖)^3 * ‖f z‖ ≤ l * Real.sqrt l * (((n:ℝ)+1)*M*R) := by
    unfold f grazingCarrierPhase
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_I_mul_ofReal,mul_one,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let w := (1+‖X z‖)^3
    calc
      _ ≤ w * ∑ i ∈ Finset.range (n+1), ‖d i (X z)‖ := by
        refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ => ?_) (by positivity)
        rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε)
      _ = ∑ i ∈ Finset.range (n+1), w*‖d i (X z)‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.range (n+1), M*R :=
        Finset.sum_le_sum fun i hi => hD i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _
      _ = _ := by simp [mul_assoc]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨h₂,hprice⟩ := h hl₀ (mul_nonneg (mul_nonneg hn hM) hR) y f
    hf.aestronglyMeasurable hWeighted
  exact ⟨h₂.toLp f,hprice.trans_eq (by simp only [R,mul_assoc]),h₂.coeFn_toLp⟩

end QG.Scalar.Fields
