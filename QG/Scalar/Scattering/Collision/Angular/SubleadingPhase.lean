import QG.Scalar.Scattering.Collision.Angular.SubleadingRegularizedLimit
import QG.Scalar.Scattering.Collision.Angular.SubleadingScalarBounds
import QG.Scalar.Scattering.Collision.Angular.SubleadingRowMean
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-! The actual forward subtraction. Both poles contribute to the one
mean fixed by the measurement, including the signed edge bands. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

theorem subleadingAngle_mem (a b : Angle) : subleadingAngle a b ∈ Icc (0:ℝ) 1 := by
  have h : |⟪a.val,b.val⟫_ℝ| ≤ 1 := by simpa using abs_real_inner_le_norm a.val b.val
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold subleadingAngle
  constructor <;> linarith

theorem subleadingAngle_comm (a b : Angle) : subleadingAngle a b = subleadingAngle b a := by
  rw [subleadingAngle, real_inner_comm, subleadingAngle]

theorem subleading_log_price (b : ℕ) :
    Tendsto (fun t : ℝ => t * (1 + |Real.log t|)^b) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => t ^ (3/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (3/4 : ℝ) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0)] using h
  have h := hpow.mul (tendsto_rpow_log_pow b)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [Real.log_div one_ne_zero ht.1.ne', Real.log_one, zero_sub,
    abs_of_nonpos (Real.log_nonpos ht.1.le ht.2), ← mul_assoc, ← Real.rpow_add ht.1,
    show (3/4 : ℝ)+(1/4) = 1 by norm_num, Real.rpow_one]

theorem subleading_phase_mean (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ)
    (a : Angle) :
    8*Real.pi*(∫ l, subleadingRow c A ξ (subleadingAngle a l) -
      subleadingRegularized ξ (subleadingAngle a l) ∂phaseTwo) =
      2 * (commonPhase c A ξ - Real.log ((1+ξ)/ξ)) := by
  let H := subleadingRow c A ξ
  let F := subleadingRegularized ξ
  let p (r : ℝ) := r*(1-r)-2
  have hH : Measurable H := by
    change Measurable ((fun z : ℝ × ℝ => subleadingRow c A z.1 z.2) ∘ fun r : ℝ => (ξ,r))
    exact (measurable_subleadingRow c A).comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F := by unfold F subleadingRegularized; fun_prop
  have hiH : IntervalIntegrable H volume (0:ℝ) 1 := by
    obtain ⟨C,_,hC⟩ := subleadingRow_bounded c A hξ
    apply (subleadingAngle_integrable_iff a hH).mp
    have hm : Measurable (subleadingAngle a) := by unfold subleadingAngle; fun_prop
    exact Integrable.of_bound (hH.comp hm).aestronglyMeasurable C
      (.of_forall fun l => by rw [Real.norm_eq_abs]; exact hC _ (subleadingAngle_mem a l))
  have hiF : IntervalIntegrable F volume (0:ℝ) 1 := subleadingRow_intervalIntegrable hξ
  have hip : IntervalIntegrable p volume (0:ℝ) 1 :=
    (show Continuous p by unfold p; fun_prop).intervalIntegrable _ _
  have hEq : (∫ r in (0:ℝ)..1, F r - p r) = 2 * Real.log ((1+ξ)/ξ) :=
    subleadingRow_pole_integral hξ
  rw [intervalIntegral.integral_sub hiF hip] at hEq
  change 8*Real.pi*(∫ l, (H-F) (subleadingAngle a l) ∂phaseTwo) =
    2 * ((∫ r in (0:ℝ)..1, H r - p r)/2 - Real.log ((1+ξ)/ξ))
  rw [subleadingAngle_integral a (hH.sub hF), intervalIntegral.integral_sub hiH hip]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub hiH hiF]
  linarith

private theorem phase_distribute {U V W Z : Angle → ℝ}
    (hU : Integrable U phaseTwo) (hV : Integrable V phaseTwo)
    (hW : Integrable W phaseTwo) (hZ : Integrable Z phaseTwo)
    {C D : ℝ} (hC : ∀ l, |U l| ≤ C) (hD : ∀ l, |V l| ≤ D)
    (p : ℝ) (q : ℝ) (ha : 8*Real.pi*(∫ l, U l-V l ∂phaseTwo) = 2*q)
    (hb : 8*Real.pi*(∫ l, W l-Z l ∂phaseTwo) = 2*q) :
    8*Real.pi*(∫ l, U l*W l ∂phaseTwo) - 8*Real.pi*(∫ l, V l*Z l ∂phaseTwo) - 4*q*p =
    8*Real.pi*((∫ l, (U l-V l)*(W l-p) ∂phaseTwo) + (∫ l, (W l-Z l)*(V l-p) ∂phaseTwo)) := by
  have hu : ∀ᵐ l ∂phaseTwo, ‖U l‖ ≤ C := .of_forall fun l => by rw [Real.norm_eq_abs]; exact hC l
  have hv : ∀ᵐ l ∂phaseTwo, ‖V l‖ ≤ D := .of_forall fun l => by rw [Real.norm_eq_abs]; exact hD l
  have h₁ := hW.bdd_mul hU.aestronglyMeasurable hu
  have h₂ := hZ.bdd_mul hV.aestronglyMeasurable hv
  have h₃ := hW.bdd_mul hV.aestronglyMeasurable hv
  have hI (l : Angle) : (U l-V l)*(W l-p) = (U l*W l-V l*W l)-(U l-V l)*p := by ring
  have hJ (l : Angle) : (W l-Z l)*(V l-p) = (V l*W l-V l*Z l)-(W l-Z l)*p := by ring
  simp_rw [hI,hJ]
  have he := integral_sub (h₁.sub h₃) ((hU.sub hV).mul_const p)
  have hf := integral_sub (h₃.sub h₂) ((hW.sub hZ).mul_const p)
  simp only [Pi.sub_apply] at he hf
  rw [he, hf, integral_sub h₁ h₃, integral_sub h₃ h₂, integral_mul_const, integral_mul_const]
  linear_combination p * ha + p * hb

/-- Replace each shifted row in turn, retaining exactly the signed
phase shift. Only the two subtracted errors remain. -/
theorem subleading_phase_distribute (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ)
    (a b : Angle) :
    let H (u l : Angle) := subleadingRow c A ξ (subleadingAngle u l)
    let F (u l : Angle) := subleadingRegularized ξ (subleadingAngle u l)
    let p := subleadingBorn (subleadingAngle a b)
    8*Real.pi*(∫ l, H a l*H b l ∂phaseTwo) - 8*Real.pi*(∫ l, F a l*F b l ∂phaseTwo) -
        4*(commonPhase c A ξ - Real.log ((1+ξ)/ξ))*p =
      8*Real.pi*((∫ l, (H a l-F a l)*(H b l-p) ∂phaseTwo) +
        (∫ l, (H b l-F b l)*(F a l-p) ∂phaseTwo)) := by
  intro H F p
  obtain ⟨C,_,hC⟩ := subleadingRow_bounded c A hξ
  have hb (u l : Angle) : |H u l| ≤ C := hC _ (subleadingAngle_mem u l)
  have hi (u : Angle) : Integrable (H u) phaseTwo := by
    have hm : Measurable (H u) := by
      change Measurable ((fun z : ℝ × ℝ => subleadingRow c A z.1 z.2) ∘
        fun l : Angle => (ξ,subleadingAngle u l))
      exact (measurable_subleadingRow c A).comp
        (show Measurable (fun l => (ξ,subleadingAngle u l)) by unfold subleadingAngle; fun_prop)
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun l => by rw [Real.norm_eq_abs]; exact hb u l)
  have hF (u : Angle) : Integrable (F u) phaseTwo := subleadingRegularized_row_integrable hξ u
  exact phase_distribute (hi a) (hF a) (hi b) (hF b) (hb a)
    (subleadingRegularized_row_bound hξ a) p _ (subleading_phase_mean c A hξ a)
    (subleading_phase_mean c A hξ b)

end QG.Scalar.Scattering
