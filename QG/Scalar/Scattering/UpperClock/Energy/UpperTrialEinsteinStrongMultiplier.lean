import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionProduct

/-! A bounded (W^{2,infty}) multiplier acts on the physical (X_2)
Fourier graph. Fatou's inequality on the exact translation symbols
recovers the second frequency moments without a cutoff-dependent bound. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Records (rotorSpatialInverse)
open private positionDifference frequencyDifference frequencyDifference_ae radianInverse_difference
  differenceSymbol differenceSymbol_bound differenceSymbol_tendsto from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionDifference
open private positionMultiply_norm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

/-- The physical order-two weight for the radian Fourier coordinate. -/
def trialEinsteinStrongFourierRep (p : Wave) (k : Space3) : V :=
  ((1 + ‖k‖ ^ 2 : ℝ) : ℂ) • p k

private theorem frequencyDifference_twice_ae (i : Axis) (h : ℝ) (p : Wave) :
    ⇑(frequencyDifference i h (frequencyDifference i h p)) =ᵐ[volume]
      fun k => differenceSymbol i h k ^ 2 • p k := by
  filter_upwards [frequencyDifference_ae i h (frequencyDifference i h p),
    frequencyDifference_ae i h p] with k ha hb
  rw [ha, hb, smul_smul, pow_two]

private theorem coord_le_weight (k : Space3) (i : Axis) :
    |k i| ≤ 1 + ‖k‖ ^ 2 ∧ |k i| ^ 2 ≤ 1 + ‖k‖ ^ 2 := by
  have hk : |k i| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k i
  exact ⟨hk.trans (by nlinarith [sq_nonneg (‖k‖ - 1)]),
    (pow_le_pow_left₀ (abs_nonneg _) hk 2).trans (by linarith)⟩

private theorem norm_le_strongFourierRep (p : Wave) (hp : MemLp (trialEinsteinStrongFourierRep p) 2 volume) :
    ‖p‖ ≤ ‖hp.toLp _‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [hp.coeFn_toLp] with k hk
  rw [hk, trialEinsteinStrongFourierRep, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

private theorem frequencyDifferences_norm (p : Wave)
    (hp : MemLp (trialEinsteinStrongFourierRep p) 2 volume) (i : Axis) (h : ℝ) :
    ‖frequencyDifference i h p‖ ≤ ‖hp.toLp _‖ ∧
    ‖frequencyDifference i h (frequencyDifference i h p)‖ ≤ ‖hp.toLp _‖ := by
  have hWeight (d : ℂ) (k : Space3) (hd : ‖d‖ ≤ 1 + ‖k‖ ^ 2) :
      ‖d • p k‖ ≤ 1 * ‖trialEinsteinStrongFourierRep p k‖ := by
    rw [trialEinsteinStrongFourierRep, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  constructor
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [frequencyDifference_ae i h p, hp.coeFn_toLp] with k hd hk
    rw [hd, hk]
    exact hWeight _ _ ((differenceSymbol_bound i h k).trans (coord_le_weight k i).1)
  · refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [frequencyDifference_twice_ae i h p, hp.coeFn_toLp] with k hd hk
    rw [hd, hk]
    apply hWeight
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (differenceSymbol_bound i h k) 2).trans
      (coord_le_weight k i).2

private theorem frequencySecond_of_bound (i : Axis) (q : Wave) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, t ≠ 0 → ‖frequencyDifference i t (frequencyDifference i t q)‖ ≤ C) :
    ∃ h₂ : MemLp (fun k => (((k i) ^ 2 : ℝ) : ℂ) • q k) 2 volume, ‖h₂.toLp _‖ ≤ C := by
  let F (t : ℝ) (k : Space3) : V := (-(differenceSymbol i t k ^ 2)) • q k
  let G (k : Space3) : V := (((k i) ^ 2 : ℝ) : ℂ) • q k
  have hF (t : ℝ) : ⇑(-frequencyDifference i t (frequencyDifference i t q)) =ᵐ[volume] F t := by
    filter_upwards [Lp.coeFn_neg (frequencyDifference i t (frequencyDifference i t q)),
      frequencyDifference_twice_ae i t q] with k hn hd
    change _ = (-(differenceSymbol i t k ^ 2)) • q k
    rw [hn, Pi.neg_apply, hd, neg_smul]
  have hG : AEStronglyMeasurable G volume := by
    have hc : Continuous (fun k : Space3 => (((k i) ^ 2 : ℝ) : ℂ)) := by fun_prop
    exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable q)
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun t => F t k) (𝓝[≠] (0 : ℝ)) (𝓝 (G k)) := by
    refine Eventually.of_forall fun k => ?_
    have he : -(Complex.I * (k i : ℂ)) ^ 2 = (((k i) ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, neg_mul, neg_neg, one_mul, Complex.ofReal_pow]
    change Tendsto (fun t => -(differenceSymbol i t k ^ 2) • q k) _ (𝓝 (_ • q k))
    rw [← he]
    exact (((differenceSymbol_tendsto i k).pow 2).neg).smul_const (q k)
  have hE : eLpNorm G 2 volume ≤ ENNReal.ofReal C := by
    apply Lp.eLpNorm_le_of_ae_tendsto _ (fun t => (Lp.aestronglyMeasurable _).congr (hF t)) hG hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : t ≠ 0 := ht
    rw [← eLpNorm_congr_ae (hF t), ← Lp.enorm_def, ← ofReal_norm, norm_neg]
    exact ENNReal.ofReal_le_ofReal (h t ht₀)
  have hM : MemLp G 2 volume := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  refine ⟨hM, ?_⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans_eq (ENNReal.toReal_ofReal hC)

/-- On the original Cartesian (L^2) Fourier graph, multiplication by
(f) in position pays at most (13B) in the physical order-two norm.
This applies directly to the scalar density multiplier and to every
translated, scaled bump with the corresponding bound (B). -/
theorem trialEinsteinStrongPositionMultiply {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (p : Wave)
    (hp : MemLp (trialEinsteinStrongFourierRep p) 2 volume) :
    let q := (rotorSpatialInverse V).symm (trialEinsteinCenterMultiply f (rotorSpatialInverse V p))
    ∃ hq : MemLp (trialEinsteinStrongFourierRep q) 2 volume,
      ‖hq.toLp _‖ ≤ 13 * B * ‖hp.toLp _‖ := by
  dsimp only
  let U := rotorSpatialInverse V
  let q := U.symm (trialEinsteinCenterMultiply f (U p))
  let C := 4 * B * ‖hp.toLp _‖
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf.2.2 0).1
  have hSecond (i : Axis) (t : ℝ) (ht : t ≠ 0) :
      ‖frequencyDifference i t (frequencyDifference i t q)‖ ≤ C := by
    calc
      ‖frequencyDifference i t (frequencyDifference i t q)‖ =
          ‖positionDifference i t (positionDifference i t (trialEinsteinCenterMultiply f (U p)))‖ := by
        rw [← U.norm_map (frequencyDifference i t (frequencyDifference i t q))]
        change ‖rotorSpatialInverse V (frequencyDifference i t (frequencyDifference i t q))‖ = _
        rw [radianInverse_difference, radianInverse_difference]
        simp only [q, ← show U = rotorSpatialInverse V from rfl, LinearIsometryEquiv.apply_symm_apply]
      _ ≤ B * (‖frequencyDifference i t (frequencyDifference i t p)‖ +
            2 * ‖frequencyDifference i t p‖ + ‖p‖) := by
        simpa only [U, ← radianInverse_difference, LinearIsometryEquiv.norm_map] using
          (trialEinsteinCenterMultiply_second_difference hf i ht (U p))
      _ ≤ C := by
        have hD := frequencyDifferences_norm p hp i t
        have hP := norm_le_strongFourierRep p hp
        dsimp [C]
        nlinarith [mul_le_mul_of_nonneg_left hD.1 hB, mul_le_mul_of_nonneg_left hD.2 hB,
          mul_le_mul_of_nonneg_left hP hB]
  choose hM hNorm using fun i => frequencySecond_of_bound i q (C := C) (by positivity) (hSecond i)
  let S : Wave := ∑ i : Axis, (hM i).toLp _
  have hS : ⇑S =ᵐ[volume] fun k => ∑ i : Axis, (((k i) ^ 2 : ℝ) : ℂ) • q k := by
    apply (Lp.coeFn_finsetSum Finset.univ (fun i => (hM i).toLp _)).trans
    filter_upwards [ae_all_iff.mpr (fun i => (hM i).coeFn_toLp)] with k hk
    simpa only [Finset.sum_apply] using Finset.sum_congr rfl (fun i _ => hk i)
  have hRep : ⇑(q + S) =ᵐ[volume] trialEinsteinStrongFourierRep q := by
    filter_upwards [Lp.coeFn_add q S, hS] with k ha hs
    rw [ha, Pi.add_apply, hs, ← Finset.sum_smul]
    calc
      _ = (1 + ∑ i : Axis, (((k i)^2 : ℝ) : ℂ)) • q k := by rw [add_smul, one_smul]
      _ = trialEinsteinStrongFourierRep q k := by
        simp only [trialEinsteinStrongFourierRep, EuclideanSpace.real_norm_sq_eq,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
  have hQ := (Lp.memLp (q + S)).ae_eq hRep
  refine ⟨hQ, ?_⟩
  have hEq : hQ.toLp _ = q + S := Lp.ext (hQ.coeFn_toLp.trans hRep.symm)
  have hq₀ : ‖q‖ ≤ B * ‖hp.toLp _‖ := by
    have h := positionMultiply_norm hf (U p)
    rw [U.norm_map] at h
    exact (U.symm.norm_map _).trans_le
      (h.trans (mul_le_mul_of_nonneg_left (norm_le_strongFourierRep p hp) hB))
  have hSq : ‖S‖ ≤ 3 * C :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hNorm i).trans_eq (by simp))
  change ‖hQ.toLp _‖ ≤ _
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add hq₀ hSq).trans_eq (by dsimp [C]; ring))

end QG.Scalar.Scattering
