import QG.Scalar.Measurements.Area.Exterior.AreaExteriorRepresentative
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! A common correction on the full angular list of original area profiles. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff ENNReal

namespace QG.Scalar.Laboratory

open private moment_parts weight_smoothAt invRadial from QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentCorrection
open private radialSq summable_radialSq from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem derivative_support {f : ℝ → ℝ} (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private theorem exterior_moment_budget {a b : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : ℝ → ℝ, Continuous f → tsupport f ⊆ Icc a b →
        ‖(fun i : Fin n => -(∫ x, areaExteriorMomentWeight i x * f x))‖ ≤
          C * Real.sqrt (radialSq f) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let W (i : Fin n) := areaExteriorMomentWeight i
  let M (i : Fin n) := Real.sqrt (∫ x, ‖W i x‖ ^ 2 ∂μ)
  have hW (i : Fin n) : ContinuousOn (W i) (Icc a b) := by
    intro x hx
    exact (weight_smoothAt i (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt
  refine ⟨∑ i, M i, Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _), fun f hf hS => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).mpr fun i => ?_
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hfK : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hS
  have hF : MemLp f 2 μ := (hf.memLp_of_hasCompactSupport hfK).restrict _
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW i)
  have hMeas : Measurable (W i) := by
    change Measurable (fun x : ℝ => ((i.val + 1 : ℕ) : ℝ) * (x⁻¹)^(i.val+2))
    exact measurable_const.mul ((measurable_id.inv).pow_const _)
  have hWi : MemLp (W i) 2 μ := by
    apply MemLp.of_bound hMeas.aestronglyMeasurable A
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hA x hx
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => ‖W i x‖) (g := fun x => ‖f x‖)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
    (by simpa using hWi.norm) (by simpa using hF.norm)
  have hRestriction : ∫ x, W i x * f x ∂μ = ∫ x, W i x * f x := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (hS h))))
  have hFRestriction : ∫ x, ‖f x‖ ^ 2 ∂μ = radialSq f := by
    simpa only [Real.norm_eq_abs, sq_abs, radialSq] using
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => f x ^ 2)
        (s := Icc a b) (μ := volume) (fun x hx =>
          by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), zero_pow (by decide)])
  rw [← hRestriction, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  refine (by simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, M, hFRestriction] using hCS :
    (∫ x, ‖W i x‖ * ‖f x‖ ∂μ) ≤ M i * Real.sqrt (radialSq f)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (∫ x, ‖W j x‖ ^ 2 ∂μ)) (Finset.mem_univ i))
    (Real.sqrt_nonneg _)

/-- A correction confined to one exterior band cancels the literal
inverse-power moments on every angular entry and retains all the
canonical weighted radial seminorms. The same radial inverse is
used on every harmonic and tensor polarization. -/
theorem areaExteriorMoment_profile {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    {a b : ℝ} (ha : I.B ≤ a) (hab : a < b) (n : ℕ) :
    ∃ G : Profile, smoothList G (Ioo a b) ∧
      ∀ j : ModeIndex, ∀ i : Fin n,
        (∫ r in Ioi 0, (r⁻¹) ^ (i.val + 1) * deriv ((Y + G) j) r) = 0 := by
  have hI : 0 < I.A := sub_pos.mpr I.inside.2
  have ha0 : 0 < a := by
    have hB : 0 < I.B := by
      change 0 < I.center + I.width
      linarith [I.inside.1, I.inside.2]
    exact hB.trans_le ha
  let a' := (2*a+b)/3
  let b' := (a+2*b)/3
  have h₁ : a < a' := by dsimp [a']; linarith
  have h₂ : a' < b' := by dsimp [a',b']; linarith
  have h₃ : b' < b := by dsimp [b']; linarith
  obtain ⟨T, hT, hBound⟩ := areaExteriorMoment_boundedRightInverse (ha0.trans h₁) h₂ n
  let moment (j : ModeIndex) (i : Fin n) :=
    -(∫ x, areaExteriorMomentWeight i x * Y j x)
  let G : Profile := fun j => T (moment j)
  have hG (j : ModeIndex) : ContDiff ℝ ∞ (G j) := (hT _).1
  have hGS (j : ModeIndex) : tsupport (G j) ⊆ Ioo a' b' := (hT _).2.2.1
  have hGK (j : ModeIndex) : HasCompactSupport (G j) := (hT _).2.1
  have hGPos (j : ModeIndex) : tsupport (G j) ⊆ Ioi 0 :=
    fun _ h => (ha0.trans h₁).trans (hGS j h).1
  obtain ⟨K, hK, hKI, hYS⟩ := hY.1
  have hYPos (j : ModeIndex) : tsupport (Y j) ⊆ Ioi 0 := fun _ h => hI.trans (hKI (hYS j h)).1
  have hYK (j : ModeIndex) : HasCompactSupport (Y j) :=
    hK.of_isClosed_subset isClosed_closure (hYS j)
  have hYSmooth (j : ModeIndex) : ContDiff ℝ ∞ (Y j) := contDiff_infty.mpr (hY.2.1 j)
  obtain ⟨C, hC, hMomentBound⟩ := exterior_moment_budget (b := I.B) hI n
  have hMom (j : ModeIndex) : ‖moment j‖ ≤ C * Real.sqrt (radialSq (Y j)) :=
    hMomentBound _ (hYSmooth j).continuous ((hYS j).trans (hKI.trans Ioo_subset_Icc_self))
  refine ⟨G, ⟨⟨Icc a' b', isCompact_Icc, fun _ hx => ⟨h₁.trans_le hx.1, hx.2.trans_lt h₃⟩,
    fun j => (hGS j).trans Ioo_subset_Icc_self⟩, fun j k => (hG j).of_le (by simp), ?_⟩, ?_⟩
  · intro k m
    obtain ⟨D, hD, hD'⟩ := hBound k
    let E := volume.real (Icc a' b') * (D*C)^2
    let w (j : ModeIndex) : ℝ := ((j.degree : ℝ) + 1)^m
    have hw (j) : 0 ≤ w j := by dsimp [w]; positivity
    have hRad (j) : 0 ≤ radialSq (Y j) := integral_nonneg fun _ => sq_nonneg _
    let R (j : ModeIndex) := w j * ∫ x, (iteratedDeriv k (G j) x)^2
    have hR (j) : 0 ≤ R j := mul_nonneg (hw j) (integral_nonneg fun _ => sq_nonneg _)
    have hRJ (j) : Integrable (fun x => (iteratedDeriv k (G j) x)^2) := by
      apply ((hG j).continuous_iteratedDeriv k (by simp)).pow 2 |>.integrable_of_hasCompactSupport
      have h : HasCompactSupport (iteratedDeriv k (G j)) := (hGK j).of_isClosed_subset isClosed_closure
        (derivative_support (f := G j) k)
      simpa only [pow_two] using h.mul_right (f' := iteratedDeriv k (G j))
    have hGder (j) : tsupport (iteratedDeriv k (G j)) ⊆ Icc a' b' :=
      (derivative_support k).trans ((hGS j).trans Ioo_subset_Icc_self)
    have hPrice (j) : R j ≤ E * (w j * radialSq (Y j)) := by
      have hP (r : ℝ) : (iteratedDeriv k (G j) r)^2 ≤ (D*C)^2 * radialSq (Y j) := by
        have hb := (hD' (moment j) r).trans (mul_le_mul_of_nonneg_left (hMom j) hD)
        rw [← mul_assoc] at hb
        have hp := pow_le_pow_left₀ (norm_nonneg _) hb 2
        rwa [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hRad j)] at hp
      have hRestricted : (∫ x in Icc a' b', (iteratedDeriv k (G j) x)^2) =
          ∫ x, (iteratedDeriv k (G j) x)^2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hGder j h)), zero_pow (by decide)]
      have hInt : (∫ x in Icc a' b', (iteratedDeriv k (G j) x)^2) ≤
          ∫ _ in Icc a' b', (D*C)^2 * radialSq (Y j) :=
        setIntegral_mono_on (hRJ j).integrableOn
          (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc (fun x _ => hP x)
      rw [hRestricted, setIntegral_const, smul_eq_mul] at hInt
      dsimp only [R, E]
      convert mul_le_mul_of_nonneg_left hInt (hw j) using 1
      ring
    have hS : Summable R := Summable.of_nonneg_of_le hR hPrice
      ((summable_radialSq hY m).1.mul_left E)
    have hOf (j) : (∫⁻ x, ENNReal.ofReal (w j * (iteratedDeriv k (G j) x)^2)) =
        ENNReal.ofReal (R j) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hRJ j).const_mul (w j))
        (ae_of_all _ fun _ => mul_nonneg (hw j) (sq_nonneg _)), integral_const_mul]
    change (∑' j, ∫⁻ x, ENNReal.ofReal (w j * (iteratedDeriv k (G j) x)^2)) < ⊤
    simp_rw [hOf]
    rw [← ENNReal.ofReal_tsum_of_nonneg hR hS]
    exact ENNReal.ofReal_lt_top
  · intro j i
    change (∫ r in Ioi 0, invRadial i r * deriv (Y j + G j) r) = 0
    have hSumPos : tsupport (Y j + G j) ⊆ Ioi 0 :=
      (tsupport_add (Y j) (G j)).trans (union_subset (hYPos j) (hGPos j))
    rw [(moment_parts i (f := Y j + G j) (show ContDiff ℝ ∞ (Y j + G j) from (hYSmooth j).add (hG j))
      ((hYK j).add (hGK j)) hSumPos).2.2]
    simp_rw [Pi.add_apply, mul_add]
    rw [integral_add (moment_parts i (hYSmooth j) (hYK j) (hYPos j)).2.1
      (moment_parts i (hG j) (hGK j) (hGPos j)).2.1]
    rw [show (∫ r, areaExteriorMomentWeight i r * G j r) = moment j i from (hT _).2.2.2 i]
    exact add_neg_cancel _

end QG.Scalar.Laboratory
