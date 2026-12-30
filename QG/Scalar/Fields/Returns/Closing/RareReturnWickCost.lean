import QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear
import QG.Scalar.Fields.Returns.Closing.RareReturnAnnularScale
import QG.Boson.FormLimit
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Vacuum Wick costs from a single annular input to the fixed shear. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson WhiteSymbol MeasureTheory Filter
open scoped Classical

private def hitsAnnulus (a b : ℝ) : Set (Shell 3) :=
  {k | ∃ i : Fin 3, a ≤ ‖k i‖ ∧ ‖k i‖ ≤ b}

private theorem measurable_hitsAnnulus (a b : ℝ) : MeasurableSet (hitsAnnulus a b) := by
  rw [show hitsAnnulus a b = ⋃ i : Fin 3, {k : Shell 3 | a ≤ ‖k i‖ ∧ ‖k i‖ ≤ b} by
    ext k; simp [hitsAnnulus]]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_le measurable_const (measurable_pi_apply i).norm).inter
      (measurableSet_le (measurable_pi_apply i).norm measurable_const)

private theorem hitsAnnulus_perm (a b : ℝ) (σ : Equiv.Perm (Fin 3)) (k : Shell 3) :
    k ∘ σ ∈ hitsAnnulus a b ↔ k ∈ hitsAnnulus a b := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨σ i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨σ.symm i, by simpa [Function.comp_apply] using hi⟩

private def ballMajorant (C r : ℝ) : Space3 → ℝ :=
  (Metric.ball 0 r).indicator (fun _ => C)

private theorem ballMajorant_mem (C r : ℝ) : MemLp (ballMajorant C r) 2 volume :=
  memLp_indicator_const _ Metric.isOpen_ball.measurableSet.nullMeasurableSet _
    (.inr measure_ball_lt_top.ne)

private theorem ballMajorant_sq (C : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ k, ballMajorant C r k ^ 2) = C^2 * ((4 * Real.pi / 3) * r^3) := by
  have he : (fun k => ballMajorant C r k ^ 2) =
      (Metric.ball (0 : Space3) r).indicator (fun _ => C^2) := by
    funext k
    by_cases hk : k ∈ Metric.ball (0 : Space3) r <;> simp [ballMajorant, hk]
  have hv : volume (Metric.ball (0 : Space3) r) =
      ENNReal.ofReal ((4 * Real.pi / 3) * r^3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [he, integral_indicator Metric.isOpen_ball.measurableSet, integral_const,
    measureReal_def, Measure.restrict_apply_univ, hv, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_comm]

private theorem ratio_bound {l u C : ℝ} (hl : 0 < l) (hC : 0 ≤ C) (k : Shell 3)
    (hk : ∀ i, l ≤ ‖k i‖ ∧ ‖k i‖ ≤ u) :
    C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) ≤ 3 * C * u / Real.sqrt (l^3) := by
  have hsum : (∑ j, ‖k j‖) ≤ 3 * u := by
    calc
      _ ≤ ∑ _ : Fin 3, u := Finset.sum_le_sum fun i _ => (hk i).2
      _ = _ := by simp
  have hprod : l^3 ≤ ∏ j, ‖k j‖ := by
    calc
      l^3 = ∏ _ : Fin 3, l := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hl.le) (fun i _ => (hk i).1)
  rw [show 3 * C * u = C * (3 * u) by ring]
  have hu : 0 ≤ u := (norm_nonneg (k 0)).trans (hk 0).2
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum hC)
    (Real.sqrt_pos_of_pos (by positivity)) (Real.sqrt_le_sqrt hprod)

private theorem frame_normAmp (u : realFrameSpace) : normAmp (frameRep u) = ‖u‖ := by
  change Real.sqrt (pairAmp (frameRep u) (frameRep u)).re = ‖u‖
  rw [realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 1200000 in
private theorem restricted_shear_contraction {c : Constants} (A : Shear c)
    {a b l u C : ℝ} (hl : 0 < l) (hu : 0 < u) (hC : 0 ≤ C)
    (hShell : ∀ k ∈ hitsAnnulus a b, A.cut.weight k ≠ 0 →
      ∀ i, l ≤ ‖k i‖ ∧ ‖k i‖ ≤ u)
    {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ i, Measurable fun k => K k i)
    (hKperm : ∀ k i (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (i ∘ σ) = K k i)
    (hKratio : ∀ k i, ‖K k i‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hKzero : ∀ k i, A.cut.weight k = 0 → K k i = 0)
    (hEval : ∀ d v w : realFrameSpace, A.A d v w =
        (∑ i : Spins 3, ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i)
          (frameRep d) (frameRep v) (frameRep w) p).re)
    (d : realFrameSpace) (hd : ∀ᵐ k ∂volume, ¬(a ≤ ‖k‖ ∧ ‖k‖ ≤ b) → frameRep d k = 0)
    (B : WhiteBasis) :
    let W := ballMajorant (3 * C * u / Real.sqrt (l^3)) (2*u)
    let D := (Fintype.card (Spins 3) : ℝ) * Real.sqrt (∫ k, W k^2)
    (∑' ij : ℕ × ℕ, A.A d (B ij.1) (B ij.2) ^ 2) ≤ D^2 * ‖d‖^2 ∧
      ∀ v w : realFrameSpace, ‖A.A d v w‖ ≤ D * ‖d‖ * ‖v‖ * ‖w‖ := by
  let W := ballMajorant (3 * C * u / Real.sqrt (l^3)) (2*u)
  let D := (Fintype.card (Spins 3) : ℝ) * Real.sqrt (∫ k, W k^2)
  let H (k : Shell 3) (i : Spins 3) := if k ∈ hitsAnnulus a b then K k i else 0
  have hH (i : Spins 3) : Measurable (fun k => H k i) :=
    Measurable.ite (measurable_hitsAnnulus a b) (hK i) measurable_const
  have hHp (k : Shell 3) (i : Spins 3) (σ : Equiv.Perm (Fin 3)) :
      H (k ∘ σ) (i ∘ σ) = H k i := by
    simp only [H, hitsAnnulus_perm, hKperm]
  have hW : MemLp W 2 volume := ballMajorant_mem _ _
  have hHW (k : Shell 3) (i : Spins 3) (j : Fin 3) : ‖H k i‖ ≤ W (k j) := by
    have hWpos : 0 ≤ W (k j) := Set.indicator_nonneg (fun _ _ => by positivity) _
    by_cases hk : k ∈ hitsAnnulus a b
    · by_cases hz : A.cut.weight k = 0
      · simpa [H, hk, hKzero k i hz] using hWpos
      have hs := hShell k hk hz
      have hj : k j ∈ Metric.ball (0 : Space3) (2*u) :=
        mem_ball_zero_iff.mpr ((hs j).2.trans_lt (by linarith))
      simpa only [H, ite_eq_left hk, W, ballMajorant, Set.indicator_of_mem hj] using
        (hKratio k i).trans (ratio_bound hl hC k hs)
    · simpa [H, hk] using hWpos
  obtain ⟨T, hT, _, _, hThs⟩ := spin_form hH hHp hW hHW
  have he (v w : realFrameSpace) : A.A d v w = T d v w := by
    rw [hEval, show T d v w = _ from hT d v w]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hd] with p hp
    let k := planeTriple p
    change K k i * frameRep d (k 0) (i 0) * frameRep v (k 1) (i 1) *
      frameRep w (k 2) (i 2) =
      H k i * frameRep d (k 0) (i 0) * frameRep v (k 1) (i 1) * frameRep w (k 2) (i 2)
    by_cases hk : k ∈ hitsAnnulus a b
    · simp [H, hk]
    have hh : frameRep d (k 0) = 0 := hp fun h => hk ⟨0, h⟩
    simp [hh]
  dsimp only
  refine ⟨?_, fun v w => ?_⟩
  · simp_rw [he]
    refine (hThs B d).2.trans_eq ?_
    have hI : 0 ≤ ∫ k, W k^2 := integral_nonneg fun _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hI]
  · let I (i : Spins 3) := ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => H k i)
      (frameRep d) (frameRep v) (frameRep w) p
    have hb (i : Spins 3) :
        ‖I i‖ ≤ Real.sqrt (∫ k, W k^2) * ‖d‖ * ‖v‖ * ‖w‖ := by
      dsimp only [I]
      rw [← frame_normAmp d, ← frame_normAmp v, ← frame_normAmp w]
      exact spinTriple_bound (i 0) (i 1) (i 2) (hH i) hW (fun k => hHW k i 1)
        (frameRep_real d).1 (frameRep_real v).1 (frameRep_real w).1
    rw [he, show T d v w = (∑ i, I i).re from hT d v w]
    calc
      _ ≤ ‖∑ i, I i‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i, ‖I i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Spins 3, Real.sqrt (∫ k, W k^2) * ‖d‖ * ‖v‖ * ‖w‖ :=
        Finset.sum_le_sum fun i _ => hb i
      _ = D * ‖d‖ * ‖v‖ * ‖w‖ := by
        simp only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem wick_moment_bound {c : Constants} (A : Shear c) (d : realFrameSpace)
    (B : WhiteBasis) {D : ℝ} (hD : 0 ≤ D)
    (hHS : (∑' ij : ℕ × ℕ, A.A d (B ij.1) (B ij.2)^2) ≤ D^2 * ‖d‖^2)
    (hOp : ∀ v w : realFrameSpace, ‖A.A d v w‖ ≤ D * ‖d‖ * ‖v‖ * ‖w‖) :
    Real.sqrt ((A.form d).moment B) ≤ D * (5 * ‖d‖ + 3 * ‖d‖^2 + ‖d‖^3) := by
  have hM : (∑' ij : ℕ × ℕ, (A.form d).matrix B ij.1 ij.2 ^ 2) ≤ 9 * (D^2 * ‖d‖^2) := by
    simp only [WickForm.matrix, Shear.form_B, mul_pow, tsum_mul_left]
    norm_num
    exact hHS
  have hL : ‖(A.form d).L‖ ≤ 3 * D * ‖d‖^2 := by
    refine ContinuousLinearMap.opNorm_le_bound (A.form d).L (by positivity : 0 ≤ 3 * D * ‖d‖^2) fun w => ?_
    rw [Shear.form_L, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (hOp d w) (by norm_num)).trans_eq (by ring)
  have hr : |(A.form d).r| ≤ D * ‖d‖^3 := by
    rw [Shear.form_r, ← Real.norm_eq_abs]
    exact (hOp d d).trans_eq (by ring)
  have hQ₀ : 0 ≤ 5 * D * ‖d‖ := by positivity
  have hL₀ : 0 ≤ 3 * D * ‖d‖^2 := by positivity
  have hr₀ : 0 ≤ D * ‖d‖^3 := by positivity
  have hCross : (5 * D * ‖d‖)^2 + (3 * D * ‖d‖^2)^2 + (D * ‖d‖^3)^2 ≤
      (D * (5 * ‖d‖ + 3 * ‖d‖^2 + ‖d‖^3))^2 := by
    nlinarith only [mul_nonneg hQ₀ hL₀, mul_nonneg hQ₀ hr₀, mul_nonneg hL₀ hr₀]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have hhL := pow_le_pow_left₀ (norm_nonneg (A.form d).L) hL 2
  have hhr := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hhr
  have hQ : 2 * (∑' ij : ℕ × ℕ, (A.form d).matrix B ij.1 ij.2 ^ 2) ≤
      (5 * D * ‖d‖)^2 := by
    nlinarith only [hM, mul_nonneg (sq_nonneg D) (sq_nonneg ‖d‖)]
  exact (add_le_add (add_le_add hQ hhL) hhr).trans hCross

set_option maxHeartbeats 1200000 in
/-- For the fixed shear and a real shift supported on a dilated annulus,
the Gaussian vacuum Wick cost has an explicit inverse dilation times
four powers of the annular logarithmic factor. -/
theorem rareReturn_annular_wick_cost {c : Constants} (A : Shear c)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (d : realFrameSpace) (B : WhiteBasis),
      (∀ᵐ k ∂volume, ¬(δ / L ≤ ‖k‖ ∧ ‖k‖ ≤ M / L) → frameRep d k = 0) →
      Real.sqrt ((A.form d).moment B) ≤
        C * (rareReturn_annularLog δ L)^4 / L * (5 * ‖d‖ + 3 * ‖d‖^2 + ‖d‖^3) := by
  obtain ⟨C, K, hC, hK, hKperm, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  let N : ℝ := Fintype.card (Spins 3)
  let T := N^2 * (3*C)^2 * (4*Real.pi/3) * 8 * (2*(1+M))^5 / (δ/2)^3
  have hN : 0 < N := by dsimp [N]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hT : 0 < T := by dsimp [T]; positivity [Real.pi_pos]
  refine ⟨Real.sqrt T, Real.sqrt_pos_of_pos hT, fun {L} hL d B hd => ?_⟩
  let H := rareReturn_annularLog δ L
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  let l := δ / (2*L*H)
  let u := 2 * (1 + M) * H / L
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hs (k : Shell 3) (hk : k ∈ hitsAnnulus (δ/L) (M/L)) (hz : A.cut.weight k ≠ 0) :
      ∀ i, l ≤ ‖k i‖ ∧ ‖k i‖ ≤ u := by
    obtain ⟨j,hj⟩ := hk
    exact rareReturn_cutoff_annular_scale A.cut hδ hM hL k hz j hj
  let W := ballMajorant (3 * C * u / Real.sqrt (l^3)) (2*u)
  let D := N * Real.sqrt (∫ k, W k^2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hHS, hOp⟩ :=
    restricted_shear_contraction A hl hu hC.le hs hK hKperm hRatio hZero hEval d hd B
  have hDsq : D^2 = T * (H^4 / L)^2 := by
    have hI : 0 ≤ ∫ k, W k^2 := integral_nonneg fun _ => sq_nonneg _
    dsimp only [D, W] at hI ⊢
    rw [mul_pow, Real.sq_sqrt hI, ballMajorant_sq _ (by positivity),
      div_pow, Real.sq_sqrt (pow_nonneg hl.le _)]
    dsimp only [l, u, T]
    field_simp [hL.ne', hδ.ne', hH.ne']
    ring
  have hDe : D = Real.sqrt T * H^4 / L := by
    have hR : 0 ≤ Real.sqrt T * H^4 / L := by positivity
    have hRsq : (Real.sqrt T * H^4 / L)^2 = T * (H^4 / L)^2 := by
      rw [mul_div_assoc, mul_pow, Real.sq_sqrt hT.le]
    exact (sq_eq_sq₀ hD hR).mp (hDsq.trans hRsq.symm)
  rw [← hDe]
  exact wick_moment_bound A d B hD hHS hOp

end QG.Scalar.Fields
