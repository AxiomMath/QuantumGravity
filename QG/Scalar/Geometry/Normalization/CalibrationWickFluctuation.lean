import QG.Scalar.Geometry.Normalization.PriorGaussianShearRay

/-! Remove the finite Gaussian trace drift before bounding the Wick columns. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Recognition Canonical.BH.Calibration

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 512

variable {p : Prior} {n : ℕ} {S : Tangent}

open private wickCovariance_trace wickPrefix_matrix_le wickPrefix_linear_le
  from QG.Scalar.Geometry.Normalization.PriorGaussianWickUniform

/-- The trace drift of the actual signed Gaussian, relative to the vacuum. -/
def wickTraceDrift (D : Difference p n S) (L : ℝ) (P : WickForm) : ℝ :=
  ∑ l, D.weight l * P.B (shift (dilate L (D.dir l))) (shift (dilate L (D.dir l)))

/-- The square cost of the Wick field after removing its trace drift. -/
def wickFluctuationBudget (P : WickForm) (b : WhiteBasis) (C : ℝ) : ℝ :=
  2 * C ^ 2 * (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) + C * ‖P.L‖ ^ 2 + P.r ^ 2

theorem calibration_wave_add (t s e : ℝ) : wave t (s + e) = wave t s * wave t e := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A covariance operator bound controls the square-summed fluctuation
of the full Wick phase, uniformly even when the trace drift is large. -/
theorem white_prior_wickAction_fluctuation {H : Hilbert} (F : Sectors H)
    (D : Difference p n S) (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (k : ℕ) (z : Fin k → ℝ), z ⬝ᵥ whiteCovariance D L b k *ᵥ z ≤
      C * ∑ i, z i ^ 2)
    (P : WickForm) (r : ℝ) :
    (∑' j, ‖wave r (-wickTraceDrift D L P) • P.action F b r (ρ.vec j) - ρ.vec j‖ ^ 2) ≤
      r ^ 2 * wickFluctuationBudget P b C := by
  let B (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := fun i j => P.matrix b i.val j.val
  let Q (k : ℕ) := whiteCovariance D L b k
  let m (k : ℕ) := (B k * Q k).trace - (B k).trace
  have hm (k : ℕ) : ∫ z, P.poly b k z ∂QG.Witness.stateLaw ρ (F.joint b k) = m k + P.r := by
    have ht : m k = _ := wickCovariance_trace D L b k P
    rw [white_prior_wickMean F D ρ hL b k hρ, ht]
  have hmt : Tendsto m atTop (𝓝 (wickTraceDrift D L P)) := by
    have ht := white_prior_wickMean_tendsto F D ρ hL b hρ P
    simp_rw [hm] at ht
    simpa only [add_sub_cancel_right, wickTraceDrift] using ht.sub_const P.r
  have hlim : Tendsto
      (fun k => ∑' j, ‖wave r (-m k) • P.step F b r k (ρ.vec j) - ρ.vec j‖ ^ 2) atTop
      (𝓝 (∑' j, ‖wave r (-wickTraceDrift D L P) • P.action F b r (ρ.vec j) - ρ.vec j‖ ^ 2)) := by
    have hw : Continuous (wave r) := by unfold wave; fun_prop
    refine tendsto_tsum_of_dominated_convergence (ρ.trace_one.summable.mul_left 4)
      (fun j => ((((hw.tendsto _).comp hmt.neg).smul
        (P.tendsto F b r (ρ.vec j))).sub_const _).norm.pow 2) ?_
    exact Eventually.of_forall fun k j => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (wave r (-m k) • P.step F b r k (ρ.vec j)) (ρ.vec j)) 2
      rw [norm_smul, waveNorm, one_mul, (P.step F b r k).norm_map] at h
      exact h.trans_eq (by ring)
  apply le_of_tendsto hlim
  filter_upwards with k
  let v := fun z => wickPoly (B k) (fun i => P.linear b i.val) (P.r - m k) z
  have hv (z : Fin k → ℝ) : v z = P.poly b k z - m k := by
    unfold v WickForm.poly wickPrefix wickPoly
    ring
  have hmeas : Measurable v := by
    rw [funext hv]
    exact (P.measurable b k).sub_const _
  have hLp : MemLp v 2 (QG.Witness.stateLaw ρ (F.joint b k)) := by
    rw [white_prior_law F D ρ hL b k hρ]
    exact gaussian_wickPoly_memLp _ _ _ _
  have hphase (y : H.E) :
      (F.joint b k).bounded (wave r ∘ v) y = wave r (-m k) • P.step F b r k y := by
    have he : wave r ∘ v = wave r (-m k) • (wave r ∘ P.poly b k) := by
      funext z
      change wave r (v z) = wave r (-m k) * wave r (P.poly b k z)
      rw [hv, sub_eq_add_neg, add_comm, calibration_wave_add]
    rw [he, bounded_smul _ (bb_comp (waveBB r) (P.measurable b k))]
    rfl
  simp_rw [← hphase]
  refine (state_wave_increment ρ (F.joint b k) hmeas hLp r).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r))
  have hB : (B k)ᵀ = B k := Matrix.ext fun i j => P.symm (b j.val) (b i.val)
  rw [white_prior_law F D ρ hL b k hρ]
  refine (gaussian_wickSquare_bound (Q k) (B k) (whiteCovariance_posSemidef D hL b k)
    hB _ (P.r - m k) C hC (hbound k)).trans ?_
  have he : P.r - m k + (B k * Q k).trace - (B k).trace = P.r := by
    unfold m
    ring
  rw [he, wickFluctuationBudget]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (wickPrefix_matrix_le P b k) (by positivity))
    (mul_le_mul_of_nonneg_left (wickPrefix_linear_le P b k) hC)) le_rfl

/-- The actual shear ray with its linear trace shift removed obeys a
square-summed bound of order two in the ray parameter. -/
theorem white_prior_shear_fluctuation {H : Hilbert} {c : Constants} (E : Shear c)
    (F : Sectors H) (D : Difference p n S) (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (k : ℕ) (z : Fin k → ℝ), z ⬝ᵥ whiteCovariance D L b k *ᵥ z ≤
      C * ∑ i, z i ^ 2)
    (d : realFrameSpace) (r : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    (∑' j, ‖wave t (-(r * wickTraceDrift D L (E.form d))) •
      (E.form (t • d)).action F b r (ρ.vec j) - ρ.vec j‖ ^ 2) ≤
      (r ^ 2 * wickFluctuationBudget (E.form d) b C) * t ^ 2 := by
  have hm : wickTraceDrift D L (E.form (t • d)) = t * wickTraceDrift D L (E.form d) := by
    unfold wickTraceDrift
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(E.moment_coeff t d _ _).1]; ring
  have hw : wave r (-wickTraceDrift D L (E.form (t • d))) =
      wave t (-(r * wickTraceDrift D L (E.form d))) := by
    rw [hm, wave, wave]
    apply congrArg (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
    ring
  rw [← hw]
  refine (white_prior_wickAction_fluctuation F D ρ hL b hρ hC hbound _ r).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  have hm' (i j : ℕ) : (E.form (t • d)).matrix b i j = t * (E.form d).matrix b i j :=
    (E.moment_coeff t d (b i) (b j)).1
  obtain ⟨hL', hr⟩ := (E.moment_coeff t d d d).2
  have htn : t ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hLnorm : ‖(E.form (t • d)).L‖ = t ^ 2 * ‖(E.form d).L‖ := by
    rw [hL', norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hpow (k : ℕ) : (t ^ 2) ^ k * t ^ 2 ≤ t ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) htn)
  have hlin : C * (t ^ 2 * ‖(E.form d).L‖) ^ 2 ≤ C * ‖(E.form d).L‖ ^ 2 * t ^ 2 := by
    rw [mul_pow, show (t ^ 2) ^ 2 = (t ^ 2) ^ 1 * t ^ 2 by ring]
    nlinarith only [mul_le_mul_of_nonneg_left (hpow 1)
      (mul_nonneg hC (sq_nonneg ‖(E.form d).L‖))]
  have hsc : (t ^ 3 * (E.form d).r) ^ 2 ≤ (E.form d).r ^ 2 * t ^ 2 := by
    rw [mul_pow, show (t ^ 3) ^ 2 = (t ^ 2) ^ 2 * t ^ 2 by ring]
    nlinarith only [mul_le_mul_of_nonneg_left (hpow 2) (sq_nonneg (E.form d).r)]
  simp only [wickFluctuationBudget, hm', mul_pow, tsum_mul_left, hLnorm, hr]
  rw [← mul_pow, ← mul_pow]
  nlinarith only [hlin, hsc]

end QG.Scalar.Geometry.PriorGaussian
