import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalPointwise
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Positive, finite power and entropy rates from evanescent transmission. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped ENNReal

namespace QG.Scalar.Barriers

private theorem degree_exp_sum_lt_top {c : ℝ} (hc : 0 < c) :
    (∑' i : ModeIndex, ENNReal.ofReal (Real.exp (-c * i.degree))) < ⊤ := by
  have hq : ‖Real.exp (-c)‖ < 1 := by simpa using Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hlin := summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have hgeom := summable_geometric_of_lt_one (r := Real.exp (-c)) (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by linarith))
  have hbase : Summable (fun n : ℕ => (2 * (n : ℝ) + 1) * Real.exp (-c * n)) := by
    convert (hlin.mul_left 2).add hgeom using 1
    ext n
    rw [mul_comm (-c) (n : ℝ), Real.exp_nat_mul, pow_one]
    ring
  have hrow (s : Species) :
      (∑' n : ℕ, (↑(2 * (n + start s) + 1) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-c * (↑(n + start s) : ℝ)))) < ⊤ := by
    have he : (fun n : ℕ => n + start s).Injective := fun _ _ he => Nat.add_right_cancel he
    have hs := hbase.comp_injective he
    refine lt_of_eq_of_lt (tsum_congr fun n => ?_) hs.tsum_ofReal_lt_top
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [tsum_multiplicities (fun _ l => ENNReal.ofReal (Real.exp (-c * l))), tsum_species]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hrow .scalar, hrow .odd⟩, hrow .polar⟩

private theorem integrated_finite_of_bound {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (0 : ℝ))) {h : ModeIndex → ℝ → ℝ}
    (hb : ∀ i z, 0 < z → h i z ≤ Real.exp (-c * i.degree) * g z) :
    integrated h < ⊤ := by
  let I := ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (g z / (2 * Real.pi))
  have hI : I < ⊤ := (hg.div_const (2 * Real.pi)).lintegral_lt_top
  have hi (i : ModeIndex) :
      (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (h i z / (2 * Real.pi))) ≤
        ENNReal.ofReal (Real.exp (-c * i.degree)) * I := by
    calc
      _ ≤ ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * i.degree) * (g z / (2 * Real.pi))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun z hz => ENNReal.ofReal_le_ofReal ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hb i z hz) (by positivity)
      _ = _ := by
        simp only [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc
    integrated h ≤ ∑' i : ModeIndex, ENNReal.ofReal (Real.exp (-c * i.degree)) * I :=
      ENNReal.tsum_le_tsum hi
    _ = (∑' i : ModeIndex, ENNReal.ofReal (Real.exp (-c * i.degree))) * I := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top (degree_exp_sum_lt_top hc) hI

private theorem integrated_pos_of_monopole {h : ModeIndex → ℝ → ℝ}
    (hc : ContinuousOn (h monopole) (Ioi (0 : ℝ))) (hp : ∀ z > 0, 0 < h monopole z) :
    0 < integrated h := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (h monopole z / (2 * Real.pi)))
      (volume.restrict (Ioi (0 : ℝ))) := ((hc.div_const _).aemeasurable measurableSet_Ioi).ennreal_ofReal
  have hpos : 0 < ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (h monopole z / (2 * Real.pi)) := by
    rw [pos_iff_ne_zero]
    intro h0
    have ha := (setLIntegral_eq_zero_iff' measurableSet_Ioi hm).mp h0
    have hnone : ∀ᵐ z : ℝ ∂volume, z ∉ Ioi (0 : ℝ) := ha.mono fun z he hz =>
      (ENNReal.ofReal_pos.mpr (div_pos (hp z hz) (by positivity))).ne' (he hz)
    rw [ae_iff] at hnone
    simp only [not_not, ofPred_mem_eq, Real.volume_Ioi, ENNReal.top_ne_zero] at hnone
  unfold integrated
  exact hpos.trans_le (ENNReal.le_tsum (f := fun i =>
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (h i z / (2 * Real.pi))) monopole)

private theorem power_envelope_integrable (K : ℝ) :
    IntegrableOn (fun z : ℝ => K * (Real.exp (-z) * (1 + z) ^ 2)) (Ioi 0) := by
  have h0 : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) one_pos
  have h1 : IntegrableOn (fun z : ℝ => Real.exp (-z) * z) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have h2 : IntegrableOn (fun z : ℝ => Real.exp (-z) * z ^ 2) (Ioi 0) := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] using
      Real.GammaIntegral_convergent (s := 3) (by norm_num)
  have hsum : IntegrableOn (fun z : ℝ =>
      K * (Real.exp (-z) + 2 * (Real.exp (-z) * z) + Real.exp (-z) * z ^ 2)) (Ioi 0) :=
    ((h0.add (h1.const_mul 2)).add h2).const_mul K
  exact hsum.congr_fun (fun z _ => by dsimp; ring) measurableSet_Ioi

private theorem entropy_envelope_integrable (K : ℝ) :
    IntegrableOn (fun z : ℝ => K * (Real.exp (-z) * ((1 + z) * z ^ (-1 / 2 : ℝ)))) (Ioi 0) := by
  have hneg : IntegrableOn (fun z : ℝ => Real.exp (-z) * z ^ (-1 / 2 : ℝ)) (Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num) using 1
    norm_num
  have hpos : IntegrableOn (fun z : ℝ => Real.exp (-z) * z ^ (1 / 2 : ℝ)) (Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := 3 / 2) (by norm_num) using 1
    norm_num
  have hsum : IntegrableOn (fun z : ℝ =>
      K * (Real.exp (-z) * z ^ (-1 / 2 : ℝ) + Real.exp (-z) * z ^ (1 / 2 : ℝ))) (Ioi 0) :=
    (hneg.add hpos).const_mul K
  refine hsum.congr_fun (fun z hz => ?_) measurableSet_Ioi
  have h : z ^ (1 / 2 : ℝ) = z * z ^ (-1 / 2 : ℝ) := by
    rw [mul_comm z, ← Real.rpow_add_one (Set.mem_Ioi.mp hz).ne']
    norm_num
  dsimp only
  rw [h]
  ring

private theorem exp_sqrt (v : ℝ) : Real.sqrt (Real.exp (2 * v)) = Real.exp v := by
  rw [two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg v)]

/-- The integrated power and bosonic entropy on a barrier satisfying the
evanescent estimate are both positive and finite. -/
theorem thermal_rates (F : Barrier) (h : Evanescent F) :
    (0 < integrated (fun i z => z * occupation F i z) ∧
      integrated (fun i z => z * occupation F i z) < ⊤) ∧
    (0 < integrated (fun i z => boson (occupation F i z)) ∧
      integrated (fun i z => boson (occupation F i z)) < ⊤) := by
  obtain ⟨c, hc, K, hK, hb⟩ := occupation_bound F h
  refine ⟨⟨integrated_pos_of_monopole (continuousOn_id.mul (occupation_continuousOn F monopole))
      (fun z hz => mul_pos hz (occupation_pos F monopole hz)), ?_⟩,
    ⟨integrated_pos_of_monopole (boson_occupation_continuousOn F monopole)
      (fun z hz => boson_pos (occupation_pos F monopole hz)), ?_⟩⟩
  · refine integrated_finite_of_bound hc (power_envelope_integrable K) (fun i z hz => ?_)
    calc
      _ ≤ z * (K * (1 + z) ^ 2 * z⁻¹ * Real.exp (-c * i.degree) * Real.exp (-2 * z)) :=
        mul_le_mul_of_nonneg_left (hb i z hz) hz.le
      _ = Real.exp (-c * i.degree) * (K * (Real.exp (-2 * z) * (1 + z) ^ 2)) := by
        field_simp
      _ ≤ _ := by
        gcongr
        linarith
  · refine integrated_finite_of_bound (half_pos hc) (entropy_envelope_integrable (4 * Real.sqrt K))
      (fun i z hz => ?_)
    have hs : Real.sqrt (K * (1 + z) ^ 2 * z⁻¹ * Real.exp (-c * i.degree) * Real.exp (-2 * z)) =
        Real.sqrt K * (1 + z) * z ^ (-1 / 2 : ℝ) * Real.exp (-(c / 2) * i.degree) * Real.exp (-z) := by
      rw [Real.sqrt_mul (show 0 ≤ K * (1 + z) ^ 2 * z⁻¹ * Real.exp (-c * i.degree) by positivity),
        Real.sqrt_mul (show 0 ≤ K * (1 + z) ^ 2 * z⁻¹ by positivity),
        Real.sqrt_mul (show 0 ≤ K * (1 + z) ^ 2 by positivity),
        Real.sqrt_mul hK.le,
        Real.sqrt_sq (show 0 ≤ 1 + z by positivity),
        Real.sqrt_inv, Real.sqrt_eq_rpow z, ← Real.rpow_neg hz.le,
        show -c * (i.degree : ℝ) = 2 * (-(c / 2) * i.degree) by ring,
        show -2 * z = 2 * (-z) by ring, exp_sqrt, exp_sqrt, neg_div]
    calc
      _ ≤ 4 * Real.sqrt (occupation F i z) := boson_le_sqrt (occupation_pos F i hz)
      _ ≤ 4 * Real.sqrt (K * (1 + z) ^ 2 * z⁻¹ * Real.exp (-c * i.degree) * Real.exp (-2 * z)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb i z hz)) (by norm_num)
      _ = _ := by rw [hs]; ring

end QG.Scalar.Barriers
