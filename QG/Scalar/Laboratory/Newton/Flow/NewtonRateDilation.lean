import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Positive spatial dilation of the physical rates on free directions. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry (RateIndex dilatedEnergy dilatedEnergy_position dilatedEnergy_velocity)
open QG.Scalar.Geometry.Dirichlet (Auxiliary fieldRate fieldRate_ae rateValue realizeAux)
open private partialD_dilation from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private def physicalRate (c : Constants) (v : Amp) : RateIndex → Space3 → ℝ
  | .inl (k, i, j) => c.kappa • partialD (position v (tt i j)) k
  | .inr (.inl (i, j)) => c.kappa⁻¹ • velocity v (tt i j)
  | .inr (.inr (.inl _)) => velocity v sc
  | .inr (.inr (.inr (.inl i))) => partialD (position v sc) i
  | .inr (.inr (.inr (.inr (.inl _)))) => 0
  | .inr (.inr (.inr (.inr (.inr _)))) => 0

private theorem fieldRate_physical_ae (c : Constants) (i : RateIndex) {v : Amp}
    (hv : SmoothEnergy v) :
    ⇑(rateValue (fieldRate c i (coordinates 2 v, 0))) =ᵐ[volume] physicalRate c v i := by
  have hzero : realizeAux (0 : Auxiliary 2) = 0 := by
    simp [realizeAux]
    rfl
  refine (fieldRate_ae c hv 0 i).trans (EventuallyEq.of_eq (funext fun x => ?_))
  rw [hzero]
  have hzeroD (k : Axis) : partialD (fun _ => (0 : ℝ)) k x = 0 := by
    simp [partialD]
  rcases i with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩
  · change partialD (fun r => (1 + 0) * kr i j + c.kappa * position v (tt i j) r) k x = _
    have hp := (Energy.position_smooth hv (tt i j)).differentiable (by norm_num)
    simp only [partialD, fderiv_const_add, fderiv_const_mul (hp x),
      _root_.smul_apply, Pi.smul_apply, smul_eq_mul, physicalRate]
  · change velocity v (tt i j) x / c.kappa +
      partialD (fun _ => 0) i x + partialD (fun _ => 0) j x -
        2 / 3 * kr i j * (∑ k, partialD (fun _ => 0) k x) = _
    simp [hzeroD, physicalRate, smul_eq_mul, div_eq_inv_mul]
  · rfl
  · rfl
  · exact hzeroD i
  · exact hzeroD i

private theorem physicalRate_dilation (c : Constants) (i : RateIndex) {s : ℝ}
    (hs : 0 < s) (v : Amp) :
    physicalRate c v i = s • (physicalRate c (dilatedEnergy s v) i ∘ (s • ·)) := by
  have hscale (x : Space3) : s⁻¹ • (s • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hvel (a : Component) (x : Space3) :
      velocity (dilatedEnergy s v) a (s • x) = s⁻¹ * velocity v a x := by
    rw [dilatedEnergy_velocity hs, hscale]
  have hgrad (a : Component) (k : Axis) (x : Space3) :
      partialD (position (dilatedEnergy s v) a) k (s • x) =
        s⁻¹ * partialD (position v a) k x := by
    rw [funext (dilatedEnergy_position hs v a), partialD_dilation]
    simp only [hscale]
  funext x
  rcases i with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩ <;>
    simp only [physicalRate, Pi.smul_apply, Function.comp_apply, smul_eq_mul, hvel, hgrad,
      Pi.zero_apply, mul_zero] <;>
    field_simp

private theorem rate_pullback_l3 {s : ℝ} (hs : 0 < s) {g : Space3 → ℝ}
    (hg : MemLp g 3 volume) :
    MemLp (s • (g ∘ (s • ·))) 3 volume ∧
      eLpNorm (s • (g ∘ (s • ·))) 3 volume = eLpNorm g 3 volume := by
  let J := ENNReal.ofReal ((s⁻¹) ^ 3)
  have hmap : Measure.map (s • ·) (volume : Measure Space3) = J • volume := by
    rw [Measure.map_addHaar_smul volume hs.ne',
      show Module.finrank ℝ Space3 = 3 by simp [Space3],
      ← inv_pow, abs_of_nonneg (by positivity)]
  have hgMap : MemLp g 3 (Measure.map (s • ·) volume) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hm : Measurable fun x : Space3 => s • x := by fun_prop
  refine ⟨(hgMap.comp_of_map hm.aemeasurable).const_smul s, ?_⟩
  have hJ : J ^ (1 / (3 : ℝ≥0∞)).toReal = ENNReal.ofReal s⁻¹ := by
    have hthird : (1 / (3 : ℝ≥0∞)).toReal = 1 / 3 := by norm_num [ENNReal.toReal_div]
    dsimp only [J]
    rw [hthird, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_natCast_mul (inv_nonneg.mpr hs.le)]
    norm_num
  rw [eLpNorm_const_smul, ← eLpNorm_map_measure hgMap.aestronglyMeasurable hm.aemeasurable,
    hmap, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    hJ, smul_eq_mul, ← mul_assoc, Real.enorm_eq_ofReal hs.le,
    ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

end QG.Scalar.Laboratory
