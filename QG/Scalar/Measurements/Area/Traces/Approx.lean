import QG.Scalar.Measurements.Area.Enclosures.Column
import QG.Scalar.Fields.Reconstruction.RankTests
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Annular approximation of admitted data in both the physical amplitude
norm and the weighted norm controlling the linearized connection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private undoWeight undoWeight_annular xWeight_undoWeight from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private x_two_of_energy from QG.Scalar.Measurements.Area.Enclosures.Column

variable {c : Constants} {f : Amp}

private theorem energy_weight (c : Constants) {m : ℕ} (hf : X (m+1) f) :
    X m (toEnergy c f) ∧ xNorm m (toEnergy c f) ≤ Real.sqrt c.hbar * xNorm (m+1) f := by
  let w (k : Space3) := bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)
  have hw : Measurable w := by unfold w bracket; fun_prop
  have hb (k : Space3) : |w k| ≤ Real.sqrt c.hbar * bracket k ^ (m+1) := by
    have hr : Real.sqrt ‖k‖ ≤ bracket k :=
      Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (‖k‖ - 1/2)])
    have hp : 0 ≤ bracket k := Real.sqrt_nonneg _
    unfold w
    rw [abs_of_nonneg (by positivity),Real.sqrt_mul c.quantum.le,pow_succ,← mul_assoc,
      mul_comm (bracket k ^ m) (Real.sqrt c.hbar),← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have he : xWeight m (toEnergy c f) = weightedAmp f w := by
    funext k
    simp only [w,xWeight,toEnergy,weightedAmp,smul_smul]
  rw [X,xNorm,he]
  exact weighted_amplitude_of_X hf hw hb

theorem annular_smooth (c : Constants) (hf : Annular f) : SmoothEnergy (toEnergy c f) :=
  fun m => (energy_weight c (xWeight_annular_amp hf (m+1))).1

private theorem double_weight (u : Amp) : xWeight 4 u = xWeight 2 (xWeight 2 u) := by
  funext k
  simp only [xWeight,weightedAmp,smul_smul,← pow_add]

private theorem regular_four (hf : Amplitude f) (he : SmoothEnergy (toEnergy c f)) :
    X 4 f := by
  have h2 := x_two_of_energy hf (he 2)
  have hh : X 2 (toEnergy c (xWeight 2 f)) := by
    have eq : toEnergy c (xWeight 2 f) = xWeight 2 (toEnergy c f) := by
      funext k
      exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) (bracket k ^ 2) (f k)
    rw [eq,X,← double_weight]
    exact he 4
  rw [X,double_weight]
  exact x_two_of_energy h2 hh

theorem annular_approx (hf : Amplitude f) (he : SmoothEnergy (toEnergy c f)) :
    ∃ z : ℕ → Amp, (∀ n, Annular (z n)) ∧
      Tendsto (fun n => ampLp (z n)) atTop (𝓝 (ampLp f)) ∧
      Tendsto (fun n => xNorm 3 (toEnergy c (z n) - toEnergy c f)) atTop (𝓝 0) := by
  have h4 := regular_four hf he
  choose w hw hw' using fun n : ℕ =>
    annular_approx_amp h4 (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  let z (n : ℕ) := undoWeight (undoWeight (w n))
  have hz (n : ℕ) := undoWeight_annular (undoWeight_annular (hw n))
  have hzw (n : ℕ) : xWeight 4 (z n) = w n := by
    rw [double_weight]
    simp only [z,xWeight_undoWeight]
  have hd (n : ℕ) : X 4 (z n - f) := by
    rw [X,xWeight_sub,hzw]
    exact amplitude_sub (hw n).1 h4
  have hc : Tendsto (fun n => xNorm 4 (z n - f)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop))
    intro n
    change xNorm 4 (z n - f) ≤ ((n:ℝ)+1)⁻¹
    rw [xNorm,xWeight_sub,hzw,← ampLp_norm (amplitude_sub (hw n).1 h4),
      ampLp_sub (hw n).1 h4,norm_sub_rev,← ampLp_sub h4 (hw n).1,
      ampLp_norm (amplitude_sub h4 (hw n).1)]
    exact (hw' n).le
  refine ⟨z,hz,(ampLp_tendsto (fun i => (hz i).1) hf).mpr ?_,?_⟩
  · exact squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => (amplitude_norm_of_order (hd n)).2) hc
  have hrate := hc.const_mul (Real.sqrt c.hbar)
  rw [mul_zero] at hrate
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) ?_ hrate
  intro n
  have hsub : toEnergy c (z n) - toEnergy c f = toEnergy c (z n-f) := by
    funext k
    simp only [toEnergy,weightedAmp,Pi.sub_apply,smul_sub]
  rw [hsub]
  exact (energy_weight (m := 3) c (hd n)).2

end QG.Scalar.Measurements.Area.Sky
