import QG.Scalar.Scattering.LowerClock.LowerGainBins

/-! The local energy gain of the bounded generator passes to its unitary flow. -/

noncomputable section

open Filter Set NormedSpace ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Scalar.Fields

open private trialEnergyClamp trialEnergyClamp_bounded from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private freeEnergyCap_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

variable {c : Constants}

local instance {H : Hilbert} : NormedAlgebra ℝ (Op H) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Op H)

private theorem lowerGain_coarse_preserves (x : Realized c) {b d : ℝ} (hb : 0 < b)
    {v : x.H.E} (hv : boundedEnergy x d v) :
    boundedEnergy x d (coarseFreeEnergy x b v) := by
  change x.F.energy.P (Iic d) (coarseFreeEnergy x b v) = coarseFreeEnergy x b v
  rw [show x.F.energy.P (Iic d) (coarseFreeEnergy x b v) =
    coarseFreeEnergy x b (x.F.energy.P (Iic d) v) from
      DFunLike.congr_fun (freeEnergyCap_commutes x hb measurableSet_Iic).eq v,
    show x.F.energy.P (Iic d) v = v from hv]

private theorem lowerGain_coarse_pow_bound (x : Realized c) {b d : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (i : ℕ) {v : x.H.E} (hv : boundedEnergy x d v) :
    ‖(coarseFreeEnergy x b ^ i) v‖ ≤ d^i*‖v‖ := by
  have hOne (v : x.H.E) (hv : boundedEnergy x d v) : ‖coarseFreeEnergy x b v‖ ≤ d*‖v‖ :=
    wickVertexDyadic_norm_on_event x.F.energy measurableSet_Iic (trialEnergyClamp_bounded hb) hd
      (fun e he => by
        rw [Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ trialEnergyClamp b e from le_max_left _ _)]
        exact max_le hd ((min_le_left _ _).trans he)) hv
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ((ih (lowerGain_coarse_preserves x hb hv)).trans
      (mul_le_mul_of_nonneg_left (hOne v hv) (pow_nonneg hd i))).trans_eq (by rw [pow_succ, mul_assoc])

set_option maxHeartbeats 900000 in
/-- At bounded signed dates the gated unitary commutator gains five powers
of the input energy, with each subsequent coarse energy power paying one more. -/
theorem lowerGain_shiftFlow_small (x : Realized c) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass/2) (i : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → ∀ {u : x.H.E}, boundedEnergy x h u →
      ∀ {t : ℝ}, |t| ≤ 1 →
        let T := coarseFreeEnergy x (B/32)
        let U := (hardShiftGatedFlow (x := x) hB hsmall).run t
        ‖(T^i) (T (U u) - U (T u))‖ ≤ C * h^(i+5) * ‖u‖ := by
  let J := hardShiftGatedSkew (x := x) hB hsmall
  let C₀ := 960 / c.mass^4
  let L := 32*‖J‖
  let M := (2 : ℝ)^i * L
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity [planck_pos c]
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMajor := Real.summable_pow_div_factorial M
  refine ⟨C₀ * (∑' n : ℕ, M^n / (n.factorial : ℝ)),
    mul_nonneg hC₀ (tsum_nonneg fun n => div_nonneg (pow_nonneg hM n) (Nat.cast_nonneg _)), ?_⟩
  intro h hh u hu t ht T U
  have hb : 0 < B/32 := by positivity
  let X : Op x.H := t • J
  let z (n : ℕ) := T ((X^n) u) - (X^n) (T u)
  have hX : ‖X‖ ≤ ‖J‖ := by
    change ‖t • J‖ ≤ ‖J‖
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (one_mul _)
  have hXcap {d : ℝ} {v : x.H.E} (hv : boundedEnergy x d v) :
      boundedEnergy x (2*d) (X v) := by
    obtain ⟨hR, hA⟩ := rareReturn_hardShift_gated_boundedEnergy hB hsmall hv
    change x.F.energy.P (Iic (2*d)) (X v) = X v
    simp only [X, J, hardShiftGatedSkew, smul_apply, sub_apply]
    rw [map_smul_of_tower, map_sub,
      show x.F.energy.P (Iic (2*d)) (hardShiftGatedRaising hB hsmall v) =
        hardShiftGatedRaising hB hsmall v from hR,
      show x.F.energy.P (Iic (2*d)) ((hardShiftGatedRaising hB hsmall).adjoint v) =
        (hardShiftGatedRaising hB hsmall).adjoint v from hA]
  have hXcomm {d : ℝ} (hd : 0 < d) {v : x.H.E} (hv : boundedEnergy x d v) :
      ‖T (X v) - X (T v)‖ ≤ C₀ * ‖J‖ * d^5 * ‖v‖ := by
    have hj := lowerGain_shift_commutator hB hsmall hb hd hv
    change ‖T (J v) - J (T v)‖ ≤ 960 * d^5 / c.mass^4 * ‖J‖ * ‖v‖ at hj
    change ‖T (t • J v) - t • J (T v)‖ ≤ _
    rw [map_smul_of_tower, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (one_mul _)).trans
      (hj.trans_eq (by dsimp only [C₀]; ring))
  have hPowerCap {v : x.H.E} (hv : boundedEnergy x h v) (n : ℕ) :
      boundedEnergy x ((2 : ℝ)^n*h) ((X^n) v) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul, one_apply_eq_self] using hv
    | succ n ih =>
      rw [pow_succ' X n, mul_apply_eq_comp, pow_succ' (2 : ℝ) n, mul_assoc]
      exact hXcap ih
  have hPowerNorm (n : ℕ) : ‖(X^n) u‖ ≤ ‖J‖^n*‖u‖ := by
    cases n with
    | zero => simp
    | succ n =>
      exact (X^(n+1)).le_of_opNorm_le
        ((norm_pow_le' X (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) u
  have hCapPos (n : ℕ) : 0 < (2 : ℝ)^n*h := by positivity
  have hZcap (n : ℕ) : boundedEnergy x ((2 : ℝ)^n*h) (z n) := by
    have hv : boundedEnergy x h (T u) := lowerGain_coarse_preserves x hb hu
    have h₁ := lowerGain_coarse_preserves x hb (hPowerCap hu n)
    have h₂ := hPowerCap hv n
    change x.F.energy.P (Iic ((2 : ℝ)^n*h)) (T ((X^n) u) - (X^n) (T u)) = _
    rw [map_sub,
      show x.F.energy.P (Iic ((2 : ℝ)^n*h)) (T ((X^n) u)) = T ((X^n) u) from h₁,
      show x.F.energy.P (Iic ((2 : ℝ)^n*h)) ((X^n) (T u)) = (X^n) (T u) from h₂]
  have hZnorm (n : ℕ) : ‖z n‖ ≤ C₀ * L^n * h^5 * ‖u‖ := by
    induction n with
    | zero =>
      simp only [z, pow_zero, one_apply_eq_self, sub_self, norm_zero, mul_one]
      positivity
    | succ n ih =>
      have hz : z (n+1) =
          (T (X ((X^n) u)) - X (T ((X^n) u))) + X (z n) := by
        simp only [z, pow_succ' X n, mul_apply_eq_comp, map_sub]
        abel
      have hFirst : ‖T (X ((X^n) u)) - X (T ((X^n) u))‖ ≤ C₀ * ‖J‖ * L^n * h^5 * ‖u‖ := by
        refine ((hXcomm (hCapPos n) (hPowerCap hu n)).trans
          (mul_le_mul_of_nonneg_left (hPowerNorm n) (by positivity))).trans_eq ?_
        have h32 : (2 : ℝ)^5 = 32 := by norm_num
        rw [mul_pow (2^n : ℝ) h 5, pow_right_comm (2 : ℝ) n 5, h32, show L^n = _ from mul_pow _ _ _]
        ring
      have hSecond : ‖X (z n)‖ ≤ ‖J‖ * (C₀ * L^n * h^5 * ‖u‖) :=
        (X.le_of_opNorm_le hX (z n)).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      calc
        _ ≤ ‖T (X ((X^n) u)) - X (T ((X^n) u))‖ + ‖X (z n)‖ := by
          rw [hz]; exact norm_add_le _ _
        _ ≤ C₀ * ‖J‖ * L^n * h^5 * ‖u‖ + ‖J‖ * (C₀ * L^n * h^5 * ‖u‖) :=
          add_le_add hFirst hSecond
        _ = (2*‖J‖) * (C₀ * L^n * h^5 * ‖u‖) := by ring
        _ ≤ L * (C₀ * L^n * h^5 * ‖u‖) :=
          mul_le_mul_of_nonneg_right (by dsimp [L]; linarith [norm_nonneg J]) (by positivity)
        _ = _ := by rw [pow_succ L n]; ring
  let C₁ := C₀ * h^(i+5) * ‖u‖
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hWeighted (n : ℕ) : ‖(T^i) (z n)‖ ≤ C₁ * M^n := by
    refine ((lowerGain_coarse_pow_bound x hb (hCapPos n).le i (hZcap n)).trans
      (mul_le_mul_of_nonneg_left (hZnorm n) (by positivity))).trans_eq ?_
    dsimp only [C₁, M]
    rw [mul_pow (2^n : ℝ) h i, pow_right_comm (2 : ℝ) n i, mul_pow, pow_add]
    ring
  let a (n : ℕ) := (n.factorial : ℝ)⁻¹
  let f (n : ℕ) := a n • (T^i) (z n)
  have hExp (v : x.H.E) : HasSum (fun n : ℕ => a n • (X^n) v) (exp X v) := by
    simpa only [a, map_smul, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ x.H.E v).restrictScalars ℝ).hasSum
        (exp_series_hasSum_exp' (𝕂 := ℝ) X)
  have hDiff : HasSum (fun n => a n • z n) (T (exp X u) - exp X (T u)) := by
    have hs := ((T.restrictScalars ℝ).hasSum (hExp u)).sub (hExp (T u))
    refine hs.congr_fun fun n => ?_
    rw [map_smul, ← smul_sub]
    rfl
  have hSeries : HasSum f ((T^i) (T (exp X u) - exp X (T u))) := by
    refine (((T^i).restrictScalars ℝ).hasSum hDiff).congr_fun fun n => ?_
    exact (map_smul ((T^i).restrictScalars ℝ) (a n) (z n)).symm
  have hTerm (n : ℕ) : ‖f n‖ ≤ C₁ * (M^n / (n.factorial : ℝ)) := by
    have ha : 0 ≤ a n := by dsimp [a]; positivity
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (hWeighted n) ha).trans_eq (by dsimp only [a]; rw [div_eq_mul_inv]; ring)
  have hDom := hMajor.mul_left C₁
  have hSum := hDom.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm
  have hU (v : x.H.E) : U v = exp X v := hardShiftGatedFlow_apply hB hsmall t v
  rw [hU, hU, ← hSeries.tsum_eq]
  refine ((norm_tsum_le_tsum_norm hSum).trans (hSum.tsum_le_tsum hTerm hDom)).trans_eq ?_
  rw [tsum_mul_left]
  dsimp only [C₁]
  ring

end QG.Scalar.Scattering
