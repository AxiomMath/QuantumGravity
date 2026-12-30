import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Spectral.Continuous
import Mathlib.MeasureTheory.Integral.Layercake

/-! Homogeneous graph bounds for bounded operators with controlled energy transfer. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel Recognition Scattering QG.Spectral

private theorem rareReturn_graph_of_tails {H : Hilbert} (E : Spectrum H) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) {u v w : H.E} (hw : Graph (E.mult g) u w)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s > (0 : ℝ), E.law v {e | s < ‖f e‖^2} ≤
      ENNReal.ofReal (C^2) * E.law u {e | s < ‖g e‖^2}) :
    ∃ z, Graph (E.mult f) v z ∧ ‖z‖ ≤ C * ‖w‖ := by
  let :=  E.finite u
  let :=  E.finite v
  have hin := (E.domain g hg u).mp hw.choose
  have hright : (∫⁻ e, ENNReal.ofReal (‖g e‖^2) ∂E.law u) = ENNReal.ofReal (‖w‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hin (ae_of_all _ fun _ => sq_nonneg _),
      ← graphNorm E hg hw]
  have hbound : (∫⁻ e, ENNReal.ofReal (‖f e‖^2) ∂E.law v) ≤ ENNReal.ofReal ((C * ‖w‖)^2) := by
    rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun _ => sq_nonneg _) (hf.norm.pow_const 2).aemeasurable]
    calc
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C^2) * E.law u {e | s < ‖g e‖^2} :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ h))
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun _ => sq_nonneg _)
            (hg.norm.pow_const 2).aemeasurable, hright, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  have hi : Integrable (fun e => ‖f e‖^2) (E.law v) := by
    refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [Real.enorm_of_nonneg (sq_nonneg _)] using hbound.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨z, hz⟩ := graphExists.mp ((E.domain f hf v).mpr hi)
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_⟩
  rw [graphNorm E hf hz, ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact hbound

open private boundedAdd from QG.Spectral.Continuous

private theorem rareReturn_spectral_compl {H : Hilbert} (E : Spectrum H) (d : ℝ) (v : H.E) :
    E.P (Iic d) v + E.P (Ioi d) v = v := by
  have h : ind (Iic d) + ind (Ioi d) = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ≤ d
    · simp [ind, he, not_lt_of_ge he]
    · simp [ind, he, lt_of_not_ge he]
  rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioi,
    ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Ioi), h, boundedOne]

private theorem rareReturn_tail_of_transfer {H : Hilbert} (E : Spectrum H) (T : Op H)
    {b d : ℝ} {v : H.E} (h : E.P (Iic b) (T (E.P (Iic d) v)) = T (E.P (Iic d) v)) :
    E.law (T v) (Ioi b) ≤ ENNReal.ofReal (‖T‖^2) * E.law v (Ioi d) := by
  let :=  E.finite v
  let :=  E.finite (T v)
  have hprojection (e : ℝ) : ‖E.P (Ioi e)‖ ≤ 1 := by
    rw [← boundedInd E measurableSet_Ioi]
    exact boundedNorm E (indBB measurableSet_Ioi) zero_le_one (fun l => by
      by_cases hl : l ∈ Ioi e <;> simp [ind, hl])
  have hz : E.P (Ioi b) (T (E.P (Iic d) v)) = 0 := by
    have he := rareReturn_spectral_compl E b (T (E.P (Iic d) v))
    rw [h, add_eq_left] at he
    exact he
  have hnorm : ‖E.P (Ioi b) (T v)‖ ≤ ‖T‖ * ‖E.P (Ioi d) v‖ := by
    conv_lhs => rw [← rareReturn_spectral_compl E d v, map_add, map_add, hz, zero_add]
    exact ((E.P (Ioi b)).le_of_opNorm_le (hprojection b) _).trans (by simpa only [one_mul] using T.le_opNorm _)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Ioi b)),
    ← ENNReal.ofReal_toReal (measure_ne_top _ (Ioi d)), ← measureReal_def, ← measureReal_def,
    E.mass _ _ measurableSet_Ioi, E.mass _ _ measurableSet_Ioi, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

/-- If a bounded operator sends each input sublevel into the sublevel
multiplied by a fixed ratio, it pays that ratio to the homogeneous
power on the maximal graph, on arbitrary input vectors. -/
theorem rareReturn_homogeneous_of_transfer {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (T : Op H) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hT : ∀ d > (0 : ℝ), ∀ v, E.P (Iic d) v = v → E.P (Iic (r*d)) (T v) = T v)
    {u w : H.E} (hw : Graph (E.mult (radialFockEnergySymbol 0 q)) u w) :
    ∃ z, Graph (E.mult (radialFockEnergySymbol 0 q)) (T u) z ∧
      ‖z‖ ≤ (r^q * ‖T‖) * ‖w‖ := by
  let f := radialFockEnergySymbol 0 q
  let g (e : ℝ) : ℂ := (↑(r^q) : ℂ) * f e
  have hf := radialFockEnergySymbol_measurable 0 q
  have hg : Measurable g := measurable_const.mul hf
  have hggraph : Graph (E.mult g) u ((↑(r^q) : ℂ) • w) := by
    exact QG.Spectral.graphSmul hf hw (↑(r^q) : ℂ)
  have h (s : ℝ) (hs : 0 < s) :
      E.law (T u) {e | s < ‖f e‖^2} ≤ ENNReal.ofReal (‖T‖^2) *
        E.law u {e | s < ‖g e‖^2} := by
    let b := s ^ (q * 2)⁻¹
    let d := b/r
    have hb : 0 < b := Real.rpow_pos_of_pos hs _
    have hd : 0 < d := div_pos hb hr
    have hbd : r*d = b := by dsimp [d]; field_simp
    have hpow : b ^ (q*2) = s := Real.rpow_inv_rpow hs.le (by positivity)
    have hspec (a : ℝ) (ha : 0 ≤ a) : ‖f a‖^2 = a ^ (q*2) := by
      simp only [f, radialFockEnergySymbol, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ha q), Real.rpow_mul ha, Real.rpow_two]
    have hspec' (a : ℝ) (ha : 0 ≤ a) : ‖g a‖^2 = (r*a) ^ (q*2) := by
      have he : g a = f (r*a) := by
        simp only [g, f, radialFockEnergySymbol, zero_add, Real.mul_rpow hr.le ha, Complex.ofReal_mul]
      rw [he, hspec _ (mul_nonneg hr.le ha)]
    have h₀ : E.law (T u) {e | s < ‖f e‖^2} = E.law (T u) (Ioi b) := by
      apply measure_congr
      filter_upwards [positiveAE hE (T u)] with e he
      change (s < ‖f e‖^2) = (b < e)
      rw [hspec e he, ← hpow, Real.rpow_lt_rpow_iff hb.le he (by positivity)]
    have h₁ : E.law u {e | s < ‖g e‖^2} = E.law u (Ioi d) := by
      apply measure_congr
      filter_upwards [positiveAE hE u] with e he
      change (s < ‖g e‖^2) = (d < e)
      rw [hspec' e he, ← hpow, Real.rpow_lt_rpow_iff hb.le (mul_nonneg hr.le he) (by positivity),
        ← hbd, mul_lt_mul_iff_right₀ hr]
    rw [h₀, h₁]
    apply rareReturn_tail_of_transfer
    rw [← hbd]
    apply hT d hd
    exact DFunLike.congr_fun ((E.inter _ _ measurableSet_Iic measurableSet_Iic).symm.trans (by rw [inter_self])) u
  obtain ⟨z, hz, hn⟩ := rareReturn_graph_of_tails E hf hg hggraph (norm_nonneg T) h
  refine ⟨z, hz, hn.trans_eq ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le q)]
  ring

end QG.Scalar.Fields
