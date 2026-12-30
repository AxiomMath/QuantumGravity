import QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinAction

/-! Strong continuity of the bounded output spin action in both L² variables. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private ShapeL2 spinMul spinMul_ae spinMultiplier selectSpin memLp_selectSpin
  ae_shape_legs_ne_zero ae_norm_spinMultiplier_le from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinAction
open private L2_norm_sq_integral from QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow

private theorem tendsto_L2_zero_of_dominated {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure X}
    (g : ℕ → Lp E 2 μ) {B : X → ℝ} (hB : Integrable (fun x => B x ^ 2) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖g n x‖) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  have hi := tendsto_integral_of_dominated_convergence (fun x => B x ^ 2)
    (fun n => (Lp.aestronglyMeasurable (g n)).norm.pow 2) hB
    (fun n => (hdom n).mono fun x hx => by
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _) (by
        filter_upwards [hlim] with x hx
        simpa only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0)] using hx.pow 2)
  have hs : Tendsto (fun n => ‖g n‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [L2_norm_sq_integral]
    simpa only [Pi.pow_apply, integral_zero] using hi
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [Real.sqrt_zero] at hn
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hn.congr' (Eventually.of_forall fun n => ?_))
  exact Real.sqrt_sq (norm_nonneg _)

private theorem continuousAt_spinMul (n : ℕ) (P : futureCone) (j : Spins (2+n))
    (f : ShapeL2 n) : ContinuousAt (fun Q : futureCone => spinMul n Q j f) P := by
  apply tendsto_iff_seq_tendsto.mpr
  intro Q hQ
  let g (k : ℕ) := spinMul n (Q k) j f - spinMul n P j f
  have hCoe (k : ℕ) : ∀ᵐ x ∂ordinaryRestPhase n,
      g k x = (spinMultiplier n (Q k) j x - spinMultiplier n P j x) *
        f (selectSpin n j x) := by
    filter_upwards [Lp.coeFn_sub (spinMul n (Q k) j f) (spinMul n P j f),
      spinMul_ae n (Q k) j f, spinMul_ae n P j f] with x hx h₁ h₂
    dsimp only [g]
    rw [hx, Pi.sub_apply, h₁, h₂, sub_mul]
  have hDom (k : ℕ) : ∀ᵐ x ∂ordinaryRestPhase n,
      ‖g k x‖ ≤ 2 * ‖f (selectSpin n j x)‖ := by
    filter_upwards [hCoe k, ae_norm_spinMultiplier_le n (Q k) j,
      ae_norm_spinMultiplier_le n P j] with x hx h₁ h₂
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
  have hLim : ∀ᵐ x ∂ordinaryRestPhase n, Tendsto (fun k => ‖g k x‖) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hCoe, ae_shape_legs_ne_zero n] with x hx hlegs
    have hspin := (Complex.continuous_conj.continuousAt.comp
      (continuousAt_fixedTotalSpinCoeff P.property hlegs x.2 j)).comp
      continuous_subtype_val.continuousAt
    have ht : Tendsto (fun k => spinMultiplier n (Q k) j x) atTop
        (𝓝 (spinMultiplier n P j x)) := hspin.tendsto.comp hQ
    simp only [hx]
    simpa only [sub_self, zero_mul, norm_zero] using
      ((ht.sub (tendsto_const_nhds (x := spinMultiplier n P j x))).mul_const (f (selectSpin n j x))).norm
  have hi : Integrable (fun x => (2 * ‖f (selectSpin n j x)‖) ^ 2) (ordinaryRestPhase n) := by
    simpa only [mul_pow] using ((memLp_selectSpin n j f).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (2^2)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_L2_zero_of_dominated g hi hDom hLim))

theorem continuousAt_mixedRestSpinAction (n : ℕ) (P : futureCone) (f : ShapeL2 n) :
    ContinuousAt (fun Q : futureCone => mixedRestSpinAction n Q f) P := by
  unfold mixedRestSpinAction
  simpa only [ContinuousAt, smul_apply, sum_apply] using
    (tendsto_finsetSum Finset.univ (fun j _ => (continuousAt_spinMul n P j f).tendsto)).const_smul
      (Real.sqrt 2 : ℂ)

private theorem continuousAt_compLp_of_strong {X E F : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {P : X}
    (T : X → E →L[ℂ] F) (C : ℝ) (hC : ∀ Q, ‖T Q‖ ≤ C)
    (hT : ∀ v, ContinuousAt (fun Q => T Q v) P) (f : Lp E 2 μ) :
    ContinuousAt (fun Q => (T Q).compLp f) P := by
  apply tendsto_iff_seq_tendsto.mpr
  intro Q hQ
  let g (k : ℕ) := (T (Q k)).compLp f - (T P).compLp f
  have hCoe (k : ℕ) : ∀ᵐ x ∂μ, g k x = T (Q k) (f x) - T P (f x) := by
    filter_upwards [Lp.coeFn_sub ((T (Q k)).compLp f) ((T P).compLp f),
      (T (Q k)).coeFn_compLp f, (T P).coeFn_compLp f] with x hx h₁ h₂
    dsimp only [g]
    rw [hx, Pi.sub_apply, h₁, h₂]
  have hDom (k : ℕ) : ∀ᵐ x ∂μ, ‖g k x‖ ≤ (C+C) * ‖f x‖ := by
    filter_upwards [hCoe k] with x hx
    rw [hx, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((T (Q k)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    · exact ((T P).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun k => ‖g k x‖) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hCoe] with x hx
    simp only [hx]
    exact tendsto_iff_norm_sub_tendsto_zero.mp ((hT (f x)).tendsto.comp hQ)
  have hi : Integrable (fun x => ((C+C) * ‖f x‖)^2) μ := by
    simpa only [mul_pow] using ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul ((C+C)^2)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_L2_zero_of_dominated g hi hDom hLim))

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem continuousAt_mixedRestSpinAction_columns (n : ℕ) (P : futureCone)
    (f : Lp (ShapeL2 n) 2 angularPhase) :
    ContinuousAt (fun Q : futureCone => (mixedRestSpinAction n Q).compLp f) P :=
  continuousAt_compLp_of_strong _ _ (norm_mixedRestSpinAction_le n)
    (continuousAt_mixedRestSpinAction n P) f

end QG.Scalar.Scattering
