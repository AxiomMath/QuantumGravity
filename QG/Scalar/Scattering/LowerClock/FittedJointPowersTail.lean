import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryPowers

/-! A joint low cut gives an occupation tail bound from the two input laws. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Spectral
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private jointEvent_compl from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private spectralLaw_apply from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryPowers

variable {c : Constants} {x : Realized c}

private theorem fittedNumber_nonnegative (x : Realized c) : x.F.number.nonnegative := by
  unfold Spectrum.nonnegative
  apply ContinuousLinearMap.ext
  intro v
  apply Boson.wave_eq_zero x.F
  intro n
  filter_upwards [x.F.count (Iio 0) measurableSet_Iio n v] with k hk
  simpa only [mem_Iio, not_lt_of_ge (Nat.cast_nonneg n), ite_false, Pi.zero_apply] using hk

/-- The same input energy band and occupation threshold control the output
occupation up to the specified polynomial allowance. -/
def FittedCountSupport (x : Realized c) (U : Unitary x.H x.H) (K : ℝ) (k : ℕ) : Prop :=
  ∀ n D, 0 ≤ D → ∀ v, finiteCount x n v → boundedEnergy x D v →
    finiteCount x (n + ⌊K * (1 + D)^k⌋₊) (U v)

private theorem jointLow_count (D : ℝ) (v : x.H.E) :
    finiteCount x ⌊D⌋₊ (x.F.energy.P (Iic D) (x.F.number.P (Iic D) v)) := by
  apply (finiteCount_iff _ _).mpr
  intro n hn
  have hn' : ¬ (n : ℝ) ∈ Iic D := fun hm => hn.not_ge (Nat.le_floor hm)
  rw [x.F.totalEnergy (Iic D) measurableSet_Iic]
  filter_upwards [x.F.count (Iic D) measurableSet_Iic n v,
    x.F.particles (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n
      (x.F.number.P (Iic D) v)] with k hN hE
  simp only [hn', ite_false] at hN
  change x.F.wave n (x.F.charge.P (Prod.fst ⁻¹' Iic D) (x.F.number.P (Iic D) v)) k = 0
  rw [hE, hN, ite_self]

private theorem projection_Iic_fixed {H : Hilbert} (A : Spectrum H) (a : ℝ) (v : H.E) :
    A.P (Iic a) (A.P (Iic a) v) = A.P (Iic a) v := by
  change (A.P (Iic a) * A.P (Iic a)) v = _
  rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

private theorem projection_Ioi_sub {H : Hilbert} (A : Spectrum H) (a : ℝ) (v : H.E) :
    A.P (Ioi a) v = v - A.P (Iic a) v := by
  rw [← compl_Iic, jointEvent_compl A measurableSet_Iic, sub_apply, one_apply_eq_self]

private theorem jointLow_complement_sq (D : ℝ) (v : x.H.E) :
    ‖v - x.F.energy.P (Iic D) (x.F.number.P (Iic D) v)‖ ^ 2 ≤
      ‖x.F.energy.P (Ioi D) v‖ ^ 2 + ‖x.F.number.P (Ioi D) v‖ ^ 2 := by
  let A := x.F.energy
  let N := x.F.number
  let a := A.P (Ioi D) v
  let b := N.P (Ioi D) v
  have hadd : v - A.P (Iic D) (N.P (Iic D) v) = a + A.P (Iic D) b := by
    dsimp only [a, b]
    rw [projection_Ioi_sub, projection_Ioi_sub, map_sub]
    abel
  have hzero : A.P (Iic D) a = 0 := by
    rw [show a = v - A.P (Iic D) v from projection_Ioi_sub A D v,
      map_sub, projection_Iic_fixed, sub_self]
  have hortho : ⟪a, A.P (Iic D) b⟫_ℂ = 0 := by
    rw [← (A.symm _ measurableSet_Iic).adjoint_eq, ContinuousLinearMap.adjoint_inner_right,
      hzero, inner_zero_left]
  change _ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2
  rw [hadd, norm_add_sq (𝕜 := ℂ), hortho]
  simp only [map_zero, mul_zero, add_zero]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
    ((fromSpectral A).toEvents.contract measurableSet_Iic b) 2) _

private theorem countTail_le_of_jointCut (U : Unitary x.H x.H) {K D y : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hK : 0 ≤ K) (hU : FittedCountSupport x U K k) (hD : 0 ≤ D)
    (hy : y = (K + 2) * (1 + D)^k) (v : x.H.E) :
    x.F.number.law (U v) (Ioi (y - 1)) ≤
      x.F.number.law v (Ioi D) + x.F.energy.law v (Ioi D) := by
  let A := x.F.energy
  let N := x.F.number
  let w := A.P (Iic D) (N.P (Iic D) v)
  let m : ℕ := ⌊D⌋₊ + ⌊K * (1 + D)^k⌋₊
  have hwE : boundedEnergy x D w := projection_Iic_fixed A D _
  have hlow : N.P (Iic (m : ℝ)) (U w) = U w := hU _ D hD w (jointLow_count D v) hwE
  have hshift : 1 + D ≤ (1 + D) ^ k := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + D)
      hk)
  have hm : (m : ℝ) ≤ y - 1 := by
    have hn := Nat.floor_le hD
    have hK' := Nat.floor_le (show 0 ≤ K * (1 + D)^k by positivity)
    simp only [m, Nat.cast_add]
    rw [hy]
    nlinarith
  have htail_zero : N.P (Ioi (y - 1)) (U w) = 0 := by
    nth_rw 1 [← hlow]
    change (N.P (Ioi (y - 1)) * N.P (Iic (m : ℝ))) (U w) = 0
    have hd : Ioi (y - 1) ∩ Iic (m : ℝ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro a ⟨ha, hb⟩
      exact ha.not_ge (hb.trans hm)
    rw [← N.inter _ _ measurableSet_Ioi measurableSet_Iic, hd]
    exact (lawZero N MeasurableSet.empty _).mp measure_empty
  have htail : N.P (Ioi (y - 1)) (U v) = N.P (Ioi (y - 1)) (U (v - w)) := by
    rw [map_sub, map_sub, htail_zero, sub_zero]
  rw [spectralLaw_apply N _ measurableSet_Ioi, spectralLaw_apply N _ measurableSet_Ioi,
    spectralLaw_apply A _ measurableSet_Ioi, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), htail]
  apply ENNReal.ofReal_le_ofReal
  rw [add_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (((fromSpectral N).toEvents.contract measurableSet_Ioi (U (v - w))).trans_eq
      (U.norm_map (v - w))) 2).trans (jointLow_complement_sq D v)

private theorem law_polyTail_eq {H : Hilbert} (A : Spectrum H) (hA : A.nonnegative)
    (v : H.E) {k : ℕ} (hk : 1 ≤ k) {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) :
    A.law v {e | y < K * (1 + e) ^ k} =
      A.law v (Ioi ((y / K) ^ ((k : ℝ)⁻¹) - 1)) := by
  have hval : 0 ≤ y / K := div_nonneg hy hK.le
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  apply measure_congr
  filter_upwards [positiveAE hA v] with e he
  change (y < K * (1 + e) ^ k) = ((y / K) ^ ((k : ℝ)⁻¹) - 1 < e)
  apply propext
  have hroot : (((y / K) ^ ((k : ℝ)⁻¹)) ^ (k : ℝ)) = y / K :=
    Real.rpow_inv_rpow hval hk'.ne'
  calc
    (y < K * (1 + e) ^ k) ↔ y / K < (1 + e) ^ k := by
      rw [div_lt_iff₀ hK, mul_comm]
    _ ↔ (((y / K) ^ ((k : ℝ)⁻¹)) ^ (k : ℝ)) < (1 + e) ^ (k : ℝ) := by
      rw [hroot, Real.rpow_natCast]
    _ ↔ (y / K) ^ ((k : ℝ)⁻¹) < 1 + e :=
      Real.rpow_lt_rpow_iff (Real.rpow_nonneg hval _) (by positivity) hk'
    _ ↔ (y / K) ^ ((k : ℝ)⁻¹) - 1 < e := by
      constructor <;> intro h <;> linarith

/-- The output occupation tail is bounded by the sum of the number and
energy input tails at the same polynomial threshold. -/
theorem shiftedCountTail_le (U : Unitary x.H x.H) {K : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hK : 0 ≤ K) (hU : FittedCountSupport x U K k) (v : x.H.E) (y : ℝ) (hy : 0 ≤ y) :
    x.F.number.law (U v) {e | y < 1 + e} ≤
      x.F.number.law v {e | y < (K + 2) * (1 + e) ^ k} +
      x.F.energy.law v {e | y < (K + 2) * (1 + e) ^ k} := by
  let N := x.F.number
  let A := x.F.energy
  let D := (y / (K + 2)) ^ ((k : ℝ)⁻¹) - 1
  have hS : 0 < K + 2 := by linarith
  have hout : {e : ℝ | y < 1 + e} = Ioi (y - 1) := by
    ext e
    change (y < 1 + e) ↔ y - 1 < e
    constructor <;> intro h <;> linarith
  rw [hout, law_polyTail_eq N (fittedNumber_nonnegative x) v hk hS hy,
    law_polyTail_eq A (fockEnergy_nonnegative x.F) v hk hS hy]
  change N.law (U v) (Ioi (y - 1)) ≤ N.law v (Ioi D) + A.law v (Ioi D)
  by_cases hD : 0 ≤ D
  · apply countTail_le_of_jointCut U hk hK hU hD _ v
    have hbase : 1 + D = (y / (K + 2)) ^ ((k : ℝ)⁻¹) := by dsimp [D]; ring
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_natCast, hbase, Real.rpow_inv_rpow (div_nonneg hy hS.le) hk'.ne',
      mul_div_cancel₀ _ hS.ne']
  · have hfull : N.law v (Ioi D) = N.law v univ := by
      apply measure_congr
      filter_upwards [positiveAE (fittedNumber_nonnegative x) v] with e he
      exact eq_true ((lt_of_not_ge hD).trans_le he)
    have hmass : N.law (U v) univ = N.law v univ := by
      simp only [spectralLaw_apply N _ MeasurableSet.univ, N.unit, one_apply_eq_self, U.norm_map]
    rw [hfull]
    exact ((measure_mono (subset_univ _)).trans_eq hmass).trans le_self_add

end QG.Scalar.Scattering
