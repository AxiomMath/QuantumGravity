import QG.Boson.PlaneSquare
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneFilter

/-! `sp:II:dy:brackets`. A global three-leg estimate for the flight difference. The two
different pairs of legs each preserve plane volume. One spare weight pays the third
integral. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein.ResponsePlane

open ScalarModel Boson
open private tensor tensor_mem tensor_sq from QG.Boson.PlaneSquare
open private pulseFibre_sq_integral from QG.Scalar.Dynamics.Radiation.SoftModes.LargePlaneFilter

set_option autoImplicit false
set_option maxHeartbeats 1200000

def both (f : Amp) (k : Space3) : ℝ := ‖f k‖ + ‖f (-k)‖

theorem both_nonneg (f : Amp) (k : Space3) : 0 ≤ both f k :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem both_bound {f : Amp} (hf : Amplitude f) :
    MemLp (both f) 2 volume ∧ (∫ k, both f k ^ 2) ≤ (2 * normAmp f)^2 := by
  obtain ⟨hi,hf₂⟩ := pulseFibre_sq_integral hf
  have hm : AEMeasurable f volume := .of_eval fun i => (hf.1 i).aemeasurable
  have hM := (memLp_two_iff_integrable_sq hm.norm.aestronglyMeasurable).mpr hi
  have hNeg := Measure.measurePreserving_neg (volume : Measure Space3)
  have hr := hM.comp_measurePreserving hNeg
  have h : MemLp (both f) 2 volume := hM.add hr
  have hi' : Integrable (fun k => ‖f (-k)‖ ^ 2) :=
    hNeg.integrable_comp_of_integrable hi
  have he : (∫ k, ‖f (-k)‖ ^ 2) = ∫ k, ‖f k‖ ^ 2 := by
    have he := integral_map hNeg.measurable.aemeasurable
      (hNeg.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hNeg.map_eq] at he
    exact he.symm
  refine ⟨h,?_⟩
  calc
    _ ≤ ∫ k, 2 * (‖f k‖^2 + ‖f (-k)‖^2) := by
      apply integral_mono ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h)
        ((hi.add hi').const_mul _)
      intro k
      dsimp only [both, Pi.add_apply]
      nlinarith only [sq_nonneg (‖f k‖ - ‖f (-k)‖)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi hi', he]
      nlinarith only [hf₂]

def decay (k : Space3) : ℝ := ((1 + ‖k‖)^2)⁻¹

private theorem decay_mem : MemLp decay 2 volume := by
  have hm : Measurable decay := by unfold decay; fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have he : (fun k => decay k ^ 2) = fun k : Space3 => (1 + ‖k‖)^(-4:ℝ) := by
    funext k
    rw [decay,inv_pow,← pow_mul,Real.rpow_neg (by positivity : 0 ≤ 1+‖k‖)]
    norm_num
  rw [he]
  exact integrable_one_add_norm (by norm_num [Space3, finrank_euclideanSpace])

private theorem tensor_pair {u v : Space3 → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (i j : Fin 3) (h : i ≠ j) :
    let f (p : Space3 × Space3) := u (planeTriple p i) * v (planeTriple p j)
    MemLp f 2 volume ∧ (∫ p, f p ^ 2) = (∫ k, u k ^ 2) * (∫ k, v k ^ 2) := by
  intro f
  have hT := plane_pair i j h
  have hm := tensor_mem hu hv
  refine ⟨hm.comp_measurePreserving hT,?_⟩
  simpa only [f,tensor,Pi.pow_apply,Real.norm_eq_abs,sq_abs] using
    (plane_integral_comp hT (hm.aestronglyMeasurable.norm.pow 2)).trans (tensor_sq u v)

def product (f g h : Amp) (i : Fin 3) (p : Space3 × Space3) : ℝ :=
  let k := planeTriple p
  both f (k (i+1)) * both g (k (i+2)) * (both h (k i) * decay (k (i+1)))

theorem product_bound :
    ∃ C ≥ (0:ℝ), ∀ {f g h : Amp}, Amplitude f → Amplitude g → Amplitude h →
    ∀ i : Fin 3, Integrable (product f g h i) ∧
      (∫ p, product f g h i p) ≤ C * normAmp f * normAmp g * normAmp h := by
  let D := Real.sqrt (∫ k, decay k ^ 2)
  refine ⟨8 * D, by dsimp only [D]; positivity, ?_⟩
  intro f g h hf hg hh i
  obtain ⟨hf₁,hf₂⟩ := both_bound hf
  obtain ⟨hg₁,hg₂⟩ := both_bound hg
  obtain ⟨hh₁,hh₂⟩ := both_bound hh
  obtain ⟨ha,ea⟩ := tensor_pair hf₁ hg₁ (i+1) (i+2) (by fin_cases i <;> decide)
  obtain ⟨hb,eb⟩ := tensor_pair hh₁ decay_mem i (i+1) (by fin_cases i <;> decide)
  refine ⟨ha.integrable_mul hb,?_⟩
  have hs := Scattering.integral_mul_le_sqrt_integral_sq_mul ha hb
    (fun p => mul_nonneg (both_nonneg _ _) (both_nonneg _ _))
    (fun p => mul_nonneg (both_nonneg _ _) (by unfold decay; positivity))
  rw [ea,eb] at hs
  have ht (u : Space3 → ℝ) : 0 ≤ ∫ k, u k ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hn (u : Amp) : 0 ≤ normAmp u := Real.sqrt_nonneg _
  refine hs.trans ?_
  rw [Real.sqrt_mul (ht _),Real.sqrt_mul (ht _)]
  have hRoot {a b : ℝ} (hab : a ≤ (2*b)^2) (hb : 0 ≤ b) : Real.sqrt a ≤ 2*b :=
    (Real.sqrt_le_sqrt hab).trans_eq (Real.sqrt_sq (by positivity))
  calc
    _ ≤ (2 * normAmp f * (2 * normAmp g)) * (2 * normAmp h * D) :=
      mul_le_mul (mul_le_mul (hRoot hf₂ (hn f)) (hRoot hg₂ (hn g)) (Real.sqrt_nonneg _)
        (mul_nonneg zero_le_two (hn f))) (mul_le_mul_of_nonneg_right
        (hRoot hh₂ (hn h)) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_two (hn f)) (mul_nonneg zero_le_two (hn g)))
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein.ResponsePlane
