import QG.Canonical.StressBalls
import QG.Scalar.Laboratory.Controls.LabContact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Uniform proper-ball prices from spatial coercivity and the measured
density bound, on Lebesgue measure in the physical chart. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory
open ScalarModel

def properBallSpeed (g : Metric3) (a v : Space3) :=
  Real.sqrt (∑ i, ∑ j, g a i j * v i * v j)

/-- Any curve used by the proper ball pays at least the stated
coercive fraction of its Euclidean displacement. -/
theorem properBall_subset_euclidean {g : Metric3} {m : ℝ} (hm : 0 < m)
    (hg : ∀ i j, Continuous (fun a => g a i j))
    (hMetric : ∀ a v, m * ‖v‖ ≤ properBallSpeed g a v) (a : Space3) (r : ℝ) :
    properBall g a r ⊆ ball a (r/m) := by
  rintro y ⟨u, hu, h₀, h₁, hLen⟩
  have hd : Continuous (deriv u) := hu.continuous_deriv_one
  have hSpeed : Continuous fun t => properBallSpeed g (u t) (deriv u t) := by
    unfold properBallSpeed
    apply Real.continuous_sqrt.comp
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hg i j).comp hu.continuous).mul ((PiLp.continuous_apply 2 _ i).comp hd) |>.mul
        ((PiLp.continuous_apply 2 _ j).comp hd)
  have hdiff : (∫ t in (0 : ℝ)..1, deriv u t) = y-a := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hu.differentiable (by simp) t)
      (hd.intervalIntegrable _ _), h₀, h₁]
  have hD : ‖y-a‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv u t‖ := by
    rw [← hdiff]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hI := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hd.norm.const_mul m).intervalIntegrable _ _) (hSpeed.intervalIntegrable _ _)
    (fun t _ => hMetric (u t) (deriv u t))
  rw [intervalIntegral.integral_const_mul] at hI
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ hm, mul_comm]
  exact (mul_le_mul_of_nonneg_left hD hm.le).trans_lt (hI.trans_lt hLen)

private theorem properBall_price_at {g : Metric3} {m H : ℝ} {T : Function3}
    (hm : 0 < m) (hH : 0 ≤ H)
    (hg : ∀ i j, Continuous (fun a => g a i j))
    (hMetric : ∀ a v, m * ‖v‖ ≤ properBallSpeed g a v)
    (hMeas : AEStronglyMeasurable (fun y => T y * Real.sqrt (g y).det) volume)
    (hField : ∀ y, ‖T y * Real.sqrt (g y).det‖ ≤ H)
    (a : Space3) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => T y * Real.sqrt (g y).det) (properBall g a r) ∧
      (∫ y in properBall g a r, T y * Real.sqrt (g y).det) ≤
        H * ((4 * Real.pi / 3) * (r/m)^3) := by
  let B := properBall g a r
  let f := fun y => T y * Real.sqrt (g y).det
  have hB : volume B ≤ volume (ball a (r/m)) :=
    measure_mono (properBall_subset_euclidean hm hg hMetric a r)
  have hR : (4 * Real.pi / 3) * (r/m)^3 ≥ 0 := by positivity
  have hVol : volume (ball a (r/m)) = ENNReal.ofReal ((4 * Real.pi / 3) * (r/m)^3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hVol] at hB
  let : IsFiniteMeasure ((volume : Measure Space3).restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB.trans_lt ENNReal.ofReal_lt_top⟩
  have hConst : Integrable (fun _ : Space3 => H) ((volume : Measure Space3).restrict B) :=
    integrable_const _
  have hBound : ∀ᵐ y ∂(volume : Measure Space3).restrict B, ‖f y‖ ≤ H :=
    Eventually.of_forall hField
  refine ⟨hConst.mono' (hMeas.mono_measure Measure.restrict_le_self) hBound, ?_⟩
  change (∫ y, f y ∂(volume : Measure Space3).restrict B) ≤ _
  calc
    _ ≤ ‖∫ y, f y ∂(volume : Measure Space3).restrict B‖ := le_abs_self _
    _ ≤ ∫ _, H ∂(volume : Measure Space3).restrict B := norm_integral_le_of_norm_le hConst hBound
    _ = H * (volume B).toReal := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq (ENNReal.toReal_ofReal hR)) hH

/-- The uniform price holds on every ball at the actual metric, with a
single constant across centres and all radii in the stated interval.
The final strict bound is a scalar inequality at the outer radius. -/
theorem weakCost_of_uniform_proper_density {g : Metric3} {T : Function3}
    {G d L M m H : ℝ} (hG : 0 ≤ G) (hd : 0 < d) (hm : 0 < m) (hH : 0 ≤ H)
    (hg : ∀ i j, Continuous (fun a => g a i j))
    (hMetric : ∀ a v, m * ‖v‖ ≤ properBallSpeed g a v)
    (hMeas : AEStronglyMeasurable (fun y => T y * Real.sqrt (g y).det) volume)
    (hField : ∀ y, ‖T y * Real.sqrt (g y).det‖ ≤ H)
    (hcap : 8 * Real.pi * G * H * L^2 / (3*m^3) ≤ M)
    (hstrict : 8 * Real.pi * G * H * L^2 / (3*m^3) < 1/10) :
    weakCost g G d L M T := by
  intro r hr a
  have hr₀ : 0 < r := (by positivity : 0 < d/4).trans_le hr.1
  have hL := hr₀.le.trans hr.2
  obtain ⟨hi, hiBound⟩ := properBall_price_at hm hH hg hMetric hMeas hField a hr₀
  refine ⟨hi, ?_⟩
  have hC := mul_le_mul_of_nonneg_left hiBound (show 0 ≤ 2*G/r by positivity)
  have hEq : 2*G/r * (H * ((4 * Real.pi / 3) * (r/m)^3)) =
      8 * Real.pi * G * H * r^2 / (3*m^3) := by field_simp; ring
  have hMono : 8 * Real.pi * G * H * r^2 / (3*m^3) ≤
      8 * Real.pi * G * H * L^2 / (3*m^3) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hr.2 _) (by positivity)) (by positivity)
  rw [hEq] at hC
  exact ⟨(hC.trans hMono).trans hcap, (hC.trans hMono).trans_lt hstrict⟩

private theorem spatial_speed_of_metric {g : Tensor} {ε : ℝ} (hε : ε ≤ 3/16)
    (hg : ∀ i j, |g i j - flat4 i j| ≤ ε) (v : Space3) :
    (1/2 : ℝ) * ‖v‖ ≤ properBallSpeed (fun _ => spatialBlock g) 0 v := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hg 0 0)
  have hw := (abs_le.mp (metricPair_close_flat h0 hg ((0 : ℝ), v))).1
  change -(4 * ε * ((0 : ℝ)^2 + ‖v‖^2)) ≤ metricPair g (0,v) (0,v) -
    (-(0 : ℝ)^2 + ‖v‖^2) at hw
  norm_num at hw
  have he : metricPair g (0,v) (0,v) =
      ∑ i, ∑ j, spatialBlock g i j * v i * v j := by
    simp [metricPair, at4, spatialBlock, Fin.sum_univ_succ]
  apply Real.le_sqrt_of_sq_le
  change ((1/2 : ℝ) * ‖v‖)^2 ≤ ∑ i, ∑ j, spatialBlock g i j * v i * v j
  rw [← he]
  have hm := mul_le_mul_of_nonneg_right hε (sq_nonneg ‖v‖)
  linarith only [hw, hm]

private theorem spatial_density_of_metric {g : Tensor} {ε : ℝ} (hε : ε ≤ 1)
    (hg : ∀ i j, |g i j - flat4 i j| ≤ ε) :
    Real.sqrt (spatialBlock g).det ≤ 7 := by
  let A := spatialBlock g
  have hFlat (i j : Axis) : |flat4 i.succ j.succ| ≤ 1 := by
    change |(1 : Mat3) i j| ≤ 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hEntry (i j : Axis) : |A i j| ≤ 2 := by
    change |g i.succ j.succ| ≤ 2
    rw [← sub_add_cancel (g i.succ j.succ) (flat4 i.succ j.succ)]
    exact (abs_add_le _ _).trans ((add_le_add ((hg _ _).trans hε) (hFlat i j)).trans (by norm_num))
  have hTriple (i j k : Fin 3) :
      -8 ≤ A 0 i * A 1 j * A 2 k ∧ A 0 i * A 1 j * A 2 k ≤ 8 := by
    apply abs_le.mp
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (hEntry 0 i) (hEntry 1 j) (abs_nonneg _) (by norm_num))
      (hEntry 2 k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hd : A.det ≤ 49 := by
    rw [Matrix.det_fin_three]
    linarith [(hTriple 0 1 2).2, (hTriple 1 2 0).2, (hTriple 2 0 1).2,
      (hTriple 2 1 0).1, (hTriple 1 0 2).1, (hTriple 0 2 1).1]
  exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num; exact hd⟩

/-- A near-flat slice has uniform proper speed and volume-density
bounds at every spatial centre. -/
theorem properBall_nearFlat_metric {g : Metric4} {t : ℝ}
    (hg : ∀ y : Space3, ∀ i j, |g (t,y) i j - flat4 i j| ≤ 3/16) :
    (∀ y v, (1/2 : ℝ) * ‖v‖ ≤ properBallSpeed (fun r => spatialBlock (g (t,r))) y v) ∧
      ∀ y, Real.sqrt (spatialBlock (g (t,y))).det ≤ 7 :=
  ⟨fun y v => spatial_speed_of_metric le_rfl (hg y) v,
    fun y => spatial_density_of_metric (by norm_num : (3/16 : ℝ) ≤ 1) (hg y)⟩

/-- The fixed dyadic cell scale supplies a strict price margin for every
outer-radius multiple once the relay mesh has subpower growth. -/
theorem eventually_strict_resolved_price {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hslow : subpower atTop physicalS (fun j => (n j : ℝ)) 0) (K : ℝ) :
    ∀ᶠ j in atTop,
      K * physicalS j ^ (-0.4 : ℝ) * (physicalS j / Lab.cell (physicalS j) (n j))^2 <
        1/10 := by
  have hS : Tendsto physicalS atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hSmall : Tendsto (fun j => max K 0 * 100 * physicalS j ^ (-0.2 : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.2)).comp hS).const_mul (max K 0 * 100)
  filter_upwards [hslow (1/10) (by norm_num), hn.eventually (eventually_ge_atTop 1),
    hSmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1/10)] with j hsub hn₀ hcost
  let S := physicalS j
  have hS₀ : 0 < S := by unfold S physicalS; positivity
  have hnReal : 0 < (n j : ℝ) := by positivity
  have hnCast : (n j : ℝ) ≤ S ^ (1/10 : ℝ) := by
    simpa [S, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n j))] using hsub
  have hCell : S / Lab.cell S (n j) = 10 * (n j : ℝ) := by
    unfold Lab.cell Lab.link
    field_simp
  have hPow : (S ^ (1/10 : ℝ)) ^ 2 * S ^ (-0.4 : ℝ) = S ^ (-0.2 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hS₀, ← Real.rpow_add hS₀]
    norm_num
  change K * S ^ (-0.4 : ℝ) * (S / Lab.cell S (n j))^2 < 1/10
  rw [hCell]
  calc
    _ ≤ max K 0 * S ^ (-0.4 : ℝ) * (10 * (n j : ℝ))^2 := by gcongr; exact le_max_left K 0
    _ ≤ max K 0 * S ^ (-0.4 : ℝ) * (10 * S ^ (1/10 : ℝ))^2 := by gcongr
    _ = _ := by
      calc
        _ = max K 0 * 100 * ((S ^ (1/10 : ℝ)) ^ 2 * S ^ (-0.4 : ℝ)) := by ring
        _ = max K 0 * 100 * S ^ (-0.2 : ℝ) := by rw [hPow]
    _ < 1/10 := hcost

/-- Convert the physical fifth-power stress bound into the required
dimensionless price on the entire dyadic radius bin. The strict
compactness price uses the same coefficient as the weak cost. -/
theorem resolved_price_of_uniform_stress {c : Constants} {g : Metric4} {T : Function3}
    {S d outer C ε t : ℝ}
    (hS : 1 ≤ S) (hd : 0 < d) (ho : 0 < outer) (hε : ε ≤ 3/5)
    (hg : ∀ i j, Continuous (fun y : Space3 => g (t,y) i j))
    (hflat : ∀ y : Space3, ∀ i j, |g (t,y) i j - flat4 i j| ≤ 3/16)
    (hT : Measurable T) (hRead : ∀ y, 0 ≤ T y ∧ d^2 * T y ≤ S ^ (-1 + ε))
    (hC : 3584 * Real.pi * outer^2 / 3 ≤ C)
    (hStrict : C*c.G*S^(-0.4 : ℝ)*(S/d)^2 < 1/10) :
    ∀ L ∈ Ico S (2*S),
      weakCost (fun r => spatialBlock (g (t,r))) c.G (d*c.length)
        (outer*L*c.length) (C*c.G*S^(-0.4 : ℝ)*(S/d)^2)
        (fun r => T r / c.length^2 + S^(-0.4 : ℝ)/(d*c.length)^2) := by
  intro L hL
  let l := c.length
  have hl : 0 < l := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hG : 0 < c.G := c.gravity
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  let f := fun r => T r / l^2 + S^(-0.4 : ℝ)/(d*l)^2
  let W := S^(-0.4 : ℝ)/(d*l)^2
  have hW : 0 ≤ W := by unfold W; positivity
  have hL₀ : 0 ≤ L := hS₀.le.trans hL.1
  have hs r : 0 ≤ f r ∧ f r ≤ 2*W := by
    have hTpow : d^2 * T r ≤ S ^ (-0.4 : ℝ) :=
      (hRead r).2.trans (Real.rpow_le_rpow_of_exponent_le hS (by linarith))
    have hT' : T r / l^2 ≤ W := by
      dsimp only [W]
      rw [mul_pow, ← div_div]
      exact div_le_div_of_nonneg_right
        ((le_div_iff₀ (sq_pos_of_pos hd)).2 (by simpa only [mul_comm (T r)] using hTpow)) (sq_nonneg _)
    exact ⟨add_nonneg (div_nonneg (hRead r).1 (sq_nonneg _)) hW,
      by change T r/l^2 + W ≤ 2*W; linarith⟩
  have hContinuous : ∀ i j, Continuous (fun y : Space3 => spatialBlock (g (t,y)) i j) :=
    fun i j => hg i.succ j.succ
  obtain ⟨hCoercive, hDensity⟩ := properBall_nearFlat_metric hflat
  have hMeas : AEStronglyMeasurable (fun y => f y * Real.sqrt (spatialBlock (g (t,y))).det) volume := by
    have hf : Measurable f := (hT.div_const _).add measurable_const
    have hDet : Continuous (fun y => (spatialBlock (g (t,y))).det) := by
      simp only [Matrix.det_fin_three]
      fun_prop
    exact (hf.mul (Real.continuous_sqrt.comp hDet).measurable).aestronglyMeasurable
  have hField r : ‖f r * Real.sqrt (spatialBlock (g (t,r))).det‖ ≤ 14*W := by
    rw [Real.norm_of_nonneg (mul_nonneg (hs r).1 (Real.sqrt_nonneg _))]
    convert mul_le_mul (hs r).2 (hDensity r) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hW)
      using 1
    ring
  have hMajor : 8 * Real.pi * c.G * (14*W) * (outer*L*l)^2 / (3*(1/2 : ℝ)^3) ≤
      C*c.G*S^(-0.4 : ℝ)*(S/d)^2 := by
    have hava : 0 ≤ 8 * Real.pi * c.G * (14*W) := by positivity
    have hmono : (outer*L*l)^2 ≤ (outer*(2*S)*l)^2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.2.le ho.le) hl.le) _
    calc
      _ ≤ 8 * Real.pi * c.G * (14*W) * (outer*(2*S)*l)^2 / (3*(1/2 : ℝ)^3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hava) (by norm_num)
      _ = (3584 * Real.pi * outer^2 / 3)*c.G*S^(-0.4 : ℝ)*(S/d)^2 := by
        dsimp only [W]
        field_simp
        ring
      _ ≤ _ := by gcongr
  exact weakCost_of_uniform_proper_density hG.le (mul_pos hd hl) (by norm_num)
    (mul_nonneg (by norm_num) hW) hContinuous hCoercive hMeas hField hMajor (hMajor.trans_lt hStrict)

end QG.Scalar.Laboratory
