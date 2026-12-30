import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnularAbsorption
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceNestedCutoff
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDyadicCutoffs
import QG.Geometry.Constraints.Morrey

/-! Interior absorption on fixed balls in the rescaled entrance coordinates. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_partialD_product from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoff
open private partialD_eventuallyEq cutoff_eqOnJets from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceNestedCutoff

set_option maxHeartbeats 1200000

/-- The local (L^4) value norm on the entire region containing the
nested cutoffs. -/
def auxiliaryBallValueL4 (a : Aux) (z : Space3) : ℝ :=
  ∑ j : AuxiliarySlot, lpNorm (auxiliarySlot a j) 4 (volume.restrict (closedBall z (1 / 4)))

private theorem lpNorm_indicator_eq_restrict {f : Function3} (_hf : Continuous f)
    {A : Set Space3} (hA : MeasurableSet A) :
    lpNorm (A.indicator f) 4 volume = lpNorm f 4 (volume.restrict A) := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]

private theorem memLp_restrict_closedBall {f : Function3} (hf : Continuous f) (z : Space3) :
    MemLp f 4 (volume.restrict (closedBall z (1 / 4))) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall z (1 / 4)).exists_bound_of_continuousOn hf.continuousOn
  have hK : volume (closedBall z (1 / 4)) < (⊤ : ℝ≥0∞) := (isCompact_closedBall z (1 / 4)).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (closedBall z (1 / 4))) := ⟨by simpa using hK⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_closedBall).mpr (.of_forall hC))

private theorem cutoff_value_L4_le_ball (a : Aux) (ha : ∀ j, Continuous (auxiliarySlot a j))
    (z : Space3) (n : ℕ) :
    auxiliaryValueL4 (cutAux (entranceBallCutoff z n) a) ≤ auxiliaryBallValueL4 a z := by
  unfold auxiliaryValueL4 auxiliaryBallValueL4
  apply Finset.sum_le_sum
  intro j _
  let f := auxiliarySlot a j
  let A := closedBall z (1 / 4)
  have hM : MemLp (A.indicator fun x => ‖f x‖) 4 volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      (memLp_restrict_closedBall ((ha j).norm) z)
  have hnorm := lpNorm_norm (μ := volume.restrict A) (ha j).aestronglyMeasurable 4
  change _ ≤ lpNorm f 4 (volume.restrict A)
  rw [← hnorm, ← lpNorm_indicator_eq_restrict ((ha j).norm) measurableSet_closedBall]
  refine lpNorm_mono_real hM fun x => ?_
  rw [auxiliarySlot_cutAux]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (entranceBallCutoff_nonneg z n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (entranceBallCutoff_le_one z n x)
  · have hχ : entranceBallCutoff z n x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hy => hx (entranceBallCutoff_support_subset z n hy))
    change ‖entranceBallCutoff z n x * auxiliarySlot a j x‖ ≤ _
    rw [indicator_of_notMem hx, hχ, zero_mul, norm_zero]

private def localBallIndicator (z : Space3) : Function3 :=
  (closedBall z (1 / 4)).indicator (fun _ => 1)

private theorem localBallIndicator_memLp (z : Space3) : MemLp (localBallIndicator z) 4 volume :=
  memLp_indicator_const 4 measurableSet_closedBall.nullMeasurableSet (1 : ℝ)
    (Or.inr (isCompact_closedBall z (1 / 4)).measure_lt_top.ne)

private theorem localBallIndicator_norm_eq (z : Space3) :
    lpNorm (localBallIndicator z) 4 volume = lpNorm (localBallIndicator 0) 4 volume := by
  simp only [localBallIndicator, ← toReal_eLpNorm]
  rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet (by norm_num) (by norm_num),
      eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet (by norm_num) (by norm_num),
      (volume : Measure Space3).addHaar_closedBall_center z]

private theorem cutoff_indicator_L4_le (z : Space3) (n : ℕ) :
    lpNorm ((tsupport (entranceBallCutoff z n)).indicator (fun _ => (1 : ℝ))) 4 volume ≤
      lpNorm (localBallIndicator 0) 4 volume := by
  rw [← localBallIndicator_norm_eq z]
  refine lpNorm_mono_real (localBallIndicator_memLp z) fun x => ?_
  by_cases hx : x ∈ tsupport (entranceBallCutoff z n)
  · rw [indicator_of_mem hx, localBallIndicator, indicator_of_mem (entranceBallCutoff_support_subset _ _ hx), norm_one]
  · rw [indicator_of_notMem hx, norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) x

private theorem cutoff_hessian_geometric_growth {a : Aux} (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    (z : Space3) : ∃ C : ℝ, ∀ n, auxiliaryHessianL4 (cutAux (entranceBallCutoff z n) a) ≤ C * 4 ^ n := by
  obtain ⟨B₁,B₂,hB₁,hB₂,hCut⟩ := exists_entranceBallCutoff_derivative_bounds
  let K := closedBall z (1 / 4)
  have hK : IsCompact K := isCompact_closedBall _ _
  choose V hV using (fun j => hK.exists_bound_of_continuousOn (ha j).continuous.continuousOn)
  have hDer (j : AuxiliarySlot) (i : Axis) :=
    partialD_smooth (m := 1) (ha j) i
  choose G hG using (fun j i => hK.exists_bound_of_continuousOn (hDer j i).continuous.continuousOn)
  choose H hH using (fun j i k => hK.exists_bound_of_continuousOn (partialD_continuous (hDer j k) i).continuousOn)
  let W (l : (AuxiliarySlot × Axis) × Axis) :=
    max 0 (H l.1.1 l.2 l.1.2) + B₁ * (max 0 (G l.1.1 l.1.2) + max 0 (G l.1.1 l.2)) +
      B₂ * max 0 (V l.1.1)
  have hW (l) : 0 ≤ W l := by dsimp [W]; positivity
  let I₄ := lpNorm (localBallIndicator z) 4 volume
  refine ⟨(∑ l, W l) * I₄, fun n => ?_⟩
  let χ := entranceBallCutoff z n
  let T (l : (AuxiliarySlot × Axis) × Axis) := partialD
    (partialD (auxiliarySlot (cutAux χ a) l.1.1) l.1.2) l.2
  have hBound (l : (AuxiliarySlot × Axis) × Axis) (x : Space3) :
      ‖T l x‖ ≤ (W l * (4 : ℝ) ^ n) * localBallIndicator z x := by
    by_cases hx : x ∈ K
    · rw [localBallIndicator, indicator_of_mem hx, mul_one]
      obtain ⟨⟨j,k⟩,i⟩ := l
      dsimp only [T, W]
      rw [auxiliarySlot_cutAux, partialD_partialD_product ((entranceBallCutoff_smooth z n).of_le (by simp)) (ha j)]
      have hχ₀ : ‖χ x‖ ≤ 1 :=
        (Real.norm_of_nonneg (entranceBallCutoff_nonneg z n x)).trans_le (entranceBallCutoff_le_one z n x)
      have hχ₁ (i : Axis) : ‖partialD χ i x‖ ≤ B₁ * (4 : ℝ) ^ n :=
        (hCut z n x i i).1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hB₁.le)
      have hχ₂ := (hCut z n x i k).2
      have h₁ := (hG j k x hx).trans (le_max_right 0 _)
      have h₂ := (hG j i x hx).trans (le_max_right 0 _)
      have h₃ := (hH j i k x hx).trans (le_max_right 0 _)
      have h₄ := (hV j x hx).trans (le_max_right 0 _)
      have hP : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      have add₃ (q₁ q₂ q₃ q₄ : ℝ) : ‖q₁+q₂+q₃+q₄‖ ≤ ‖q₁‖+‖q₂‖+‖q₃‖+‖q₄‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      refine (add₃ _ _ _ _).trans ?_
      simp only [norm_mul]
      calc
        _ ≤ 4 ^ n * max 0 (H j i k) + (B₁ * 4 ^ n) * max 0 (G j k) +
            (B₁ * 4 ^ n) * max 0 (G j i) + (B₂ * 4 ^ n) * max 0 (V j) :=
          add_le_add (add_le_add (add_le_add (mul_le_mul (hχ₀.trans hP) h₃ (norm_nonneg _) (by positivity))
            (mul_le_mul (hχ₁ i) h₁ (norm_nonneg _) (by positivity)))
            (mul_le_mul (hχ₁ k) h₂ (norm_nonneg _) (by positivity)))
            (mul_le_mul hχ₂ h₄ (norm_nonneg _) (by positivity))
        _ = _ := by ring
    · have hc : x ∉ tsupport (auxiliarySlot (cutAux χ a) l.1.1) := by
        rw [auxiliarySlot_cutAux]
        exact fun h => hx (entranceBallCutoff_support_subset z n (tsupport_mul_subset_left h))
      have hd : x ∉ tsupport (partialD (auxiliarySlot (cutAux χ a) l.1.1) l.1.2) :=
        fun h => hc (tsupport_fderiv_apply_subset ℝ (axis l.1.2) h)
      have ht : T l x = 0 := by
        dsimp only [T, partialD]
        rw [fderiv_of_notMem_tsupport ℝ hd, zero_apply]
      rw [ht, norm_zero, localBallIndicator, indicator_of_notMem hx, mul_zero]
  have hLn (l : (AuxiliarySlot × Axis) × Axis) :
      lpNorm (T l) 4 volume ≤ (W l * (4 : ℝ) ^ n) * I₄ := by
    have he := lpNorm_mono_real ((localBallIndicator_memLp z).const_smul (W l * (4 : ℝ) ^ n))
      (f := T l) (hBound l)
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (mul_nonneg (hW l) (by positivity))] at he
    exact he
  refine (Finset.sum_le_sum fun l _ => hLn l).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- A small quadratic gradient cost and a small principal perturbation
give a true interior Hessian estimate on fixed balls. The coefficient
constants depend only on the physical operator and the load constant. -/
theorem exists_entranceBall_hessian_L4_with_remainder (c : Constants) {A : ℝ} (hA : 0 ≤ A) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧
      ∀ {a : Aux}, (∀ j, ContDiff ℝ ∞ (auxiliarySlot a j)) → ∀ z : Space3,
      ∀ {M : ℝ} {W : Function3}, 0 ≤ M → M ≤ μ →
      (∀ x, 0 ≤ W x) → MemLp W 4 (volume.restrict (closedBall z (1 / 4))) →
      (∀ j x, x ∈ closedBall z (1 / 4) → ‖auxiliarySlot a j x‖ ≤ M) →
      (∀ j x, x ∈ closedBall z (1 / 4) →
        ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤ A *
          ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot a l.1) l.2 x‖) ^ 2 +
            M * (∑ l : (AuxiliarySlot × Axis) × Axis,
              ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 x‖) + W x)) →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) a) ≤ C * (auxiliaryBallValueL4 a z + lpNorm W 4 (volume.restrict (closedBall z (1 / 4)))) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hNested⟩ := exists_nestedCutoff_hessian_L4_with_remainder c
  obtain ⟨B₁,B₂,hB₁,hB₂,hCut⟩ := exists_entranceBallCutoff_derivative_bounds
  let D := 7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) + 1
  let J := 2 * C₀ * C₁ * B₁
  let μ := (1 / 32 : ℝ) / (1 + C₀ * A * D)
  let θ := (1 / 32 : ℝ) / (1 + J)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hμCost : C₀ * A * D * μ ≤ 1 / 32 := by
    dsimp [μ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hθCost : J * θ ≤ 1 / 32 := by
    dsimp [θ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  let E := (2 * C₁ * B₁) * (9 / (4 * θ)) + C₁ * B₂
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨μ, 2 * (1 + C₀ * (E + A)), hμ, by positivity, ?_⟩
  intro a ha z M W hM hMμ hW hWMem hSup hSource
  let F := lpNorm W 4 (volume.restrict (closedBall z (1 / 4)))
  have hF : 0 ≤ F := lpNorm_nonneg
  let bv := auxiliaryBallValueL4 a z
  have hbv : 0 ≤ bv := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  let R := C₀ * (E * bv + A * F)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let X (n : ℕ) := auxiliaryHessianL4 (cutAux (entranceBallCutoff z n) a)
  have hX (n : ℕ) : 0 ≤ X n := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  obtain ⟨T,hT⟩ := cutoff_hessian_geometric_growth (fun j => (ha j).of_le (by simp)) z
  have hStep (n : ℕ) : X n ≤ (1 / 16 : ℝ) * X (n + 1) + R * (4 : ℝ) ^ n := by
    let χ := entranceBallCutoff z n
    let ψ := entranceBallCutoff z (n+1)
    let ε := θ / (2 : ℝ) ^ n
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hψSup (j : AuxiliarySlot) (x : Space3) : ‖auxiliarySlot (cutAux ψ a) j x‖ ≤ M := by
      rw [auxiliarySlot_cutAux]
      by_cases hx : x ∈ tsupport ψ
      · rw [norm_mul, Real.norm_of_nonneg (entranceBallCutoff_nonneg z (n+1) x)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (entranceBallCutoff_le_one z (n+1) x)).trans
          (hSup j x (entranceBallCutoff_support_subset _ _ hx))
      · change ‖ψ x * auxiliarySlot a j x‖ ≤ M
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
        exact hM
    let Q := closedBall z (1 / 4)
    have hInd : MemLp (Q.indicator W) 4 volume :=
      (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr hWMem
    have hSmall : MemLp ((tsupport χ).indicator W) 4 volume := by
      have hEq : (tsupport χ).indicator W = (tsupport χ).indicator (Q.indicator W) := by
        funext x
        by_cases hx : x ∈ tsupport χ
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem (entranceBallCutoff_support_subset _ _ hx)]
        · simp [hx]
      rw [hEq]
      exact hInd.indicator (isClosed_tsupport χ).measurableSet.nullMeasurableSet
    have hind : lpNorm ((tsupport χ).indicator W) 4 volume ≤ F := by
      change _ ≤ lpNorm W 4 (volume.restrict Q)
      have he : lpNorm (Q.indicator W) 4 volume = lpNorm W 4 (volume.restrict Q) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
      rw [← he]
      refine lpNorm_mono_real hInd fun x => ?_
      by_cases hx : x ∈ tsupport χ
      · rw [indicator_of_mem hx, indicator_of_mem (entranceBallCutoff_support_subset _ _ hx),
          Real.norm_of_nonneg (hW _)]
      · rw [indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun y _ => hW y) x
    have h := hNested ha (entranceBallCutoff_smooth z n) (entranceBallCutoff_smooth z (n+1))
      (entranceBallCutoff_compact z n) (entranceBallCutoff_compact z (n+1))
      (fun x => (Real.norm_of_nonneg (entranceBallCutoff_nonneg z n x)).trans_le (entranceBallCutoff_le_one z n x))
      (fun x hx => entranceBallCutoff_eventually_one z n hx)
      (B₁ := B₁ * 2 ^ n) (B₂ := B₂ * 4 ^ n) (ε := ε)
      hA hM hW hSmall hM (by positivity) (by positivity) hε hψSup
      (fun i x => (hCut z n x i i).1) (fun i k x => (hCut z n x i k).2)
      (fun j x hx => hSource j x (entranceBallCutoff_support_subset _ _ hx))
    have hεpow : (2 : ℝ) ^ n * ε = θ := mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))
    have heq : C₀ * (A * (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M + M) +
        2 * C₁ * (B₁ * 2 ^ n) * ε) = C₀ * A * D * M + J * θ := by
      rw [← hεpow]
      dsimp [D, J]
      ring
    have heq₂ : (2 * C₁ * (B₁ * 2 ^ n)) * (9 / (4 * ε)) + C₁ * (B₂ * 4 ^ n) = E * 4 ^ n := by
      have h2n : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      dsimp [ε, E]
      rw [h2n]
      field_simp
    have hcoef : C₀ * (A * (7 * (Fintype.card (AuxiliarySlot × Axis) : ℝ) * M + M) +
        2 * C₁ * (B₁ * 2 ^ n) * ε) ≤ (1 / 16 : ℝ) := by
      rw [heq]
      refine (add_le_add ((mul_le_mul_of_nonneg_left hMμ (by positivity)).trans hμCost) hθCost).trans_eq ?_
      norm_num
    refine h.trans ?_
    simp only [mul_add, heq₂] at hcoef ⊢
    have hval := cutoff_value_L4_le_ball a (fun j => (ha j).continuous) z (n+1)
    have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    dsimp only [X, R]
    calc
      _ ≤ (1 / 16 : ℝ) * auxiliaryHessianL4 (cutAux ψ a) +
          C₀ * (E * 4 ^ n * bv) + C₀ * (A * F) := by
        rw [← mul_assoc C₀]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (by simpa only [mul_add] using hcoef) (hX (n+1)))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval (by positivity)) hC₀.le))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hind (by positivity)) hC₀.le)
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left h4n (show 0 ≤ C₀ * (A * F) by positivity)
        nlinarith
  have hAbs := annular_absorption_of_geometric_growth (X := X) (δ := 1 / 16) (σ := 4)
    (by norm_num) (by norm_num) (by norm_num) hR hT hStep
  refine hAbs.trans ?_
  have hCoef : R ≤ (1 + C₀ * (E + A)) * (bv + F) := by
    dsimp only [R]
    nlinarith [mul_nonneg (mul_nonneg hC₀.le hE) hF,
      mul_nonneg (mul_nonneg hC₀.le hA) hbv]
  have hb : R / (1 - (1 / 16 : ℝ) * 4) ≤ 2 * R := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  exact hb.trans ((mul_le_mul_of_nonneg_left hCoef (by norm_num)).trans_eq (by ring))

/-- A small quadratic gradient cost and a small principal perturbation
give a true interior Hessian estimate on fixed balls. The coefficient
constants depend only on the physical operator and the load constant. -/
theorem exists_entranceBall_hessian_L4 (c : Constants) {A : ℝ} (hA : 0 ≤ A) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 < C ∧
      ∀ {a : Aux}, (∀ j, ContDiff ℝ ∞ (auxiliarySlot a j)) → ∀ z : Space3,
      ∀ {M F : ℝ}, 0 ≤ M → M ≤ μ → 0 ≤ F →
      (∀ j x, x ∈ closedBall z (1 / 4) → ‖auxiliarySlot a j x‖ ≤ M) →
      (∀ j x, x ∈ closedBall z (1 / 4) →
        ‖divergence (fun i p => physicalVacuumFlux c a p i j) x‖ ≤ A *
          ((∑ l : AuxiliarySlot × Axis, ‖partialD (auxiliarySlot a l.1) l.2 x‖) ^ 2 +
            M * (∑ l : (AuxiliarySlot × Axis) × Axis,
              ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 x‖) + F)) →
      auxiliaryHessianL4 (cutAux (entranceBallCutoff z 0) a) ≤ C * (auxiliaryBallValueL4 a z + F) := by
  obtain ⟨μ,C,hμ,hC,h⟩ := exists_entranceBall_hessian_L4_with_remainder c hA
  let I₄ := lpNorm (localBallIndicator 0) 4 volume
  have hI₄ : 0 ≤ I₄ := lpNorm_nonneg
  refine ⟨μ,C * (1 + I₄),hμ,by positivity,?_⟩
  intro a ha z M F hM hMμ hF hSup hSource
  let W : Function3 := fun _ => F
  have hm := memLp_restrict_closedBall (f := W) continuous_const z
  have hBound := h ha z (W := W) hM hMμ (fun _ => hF) hm hSup hSource
  have hW : lpNorm W 4 (volume.restrict (closedBall z (1 / 4))) = F * I₄ := by
    rw [← lpNorm_indicator_eq_restrict continuous_const measurableSet_closedBall]
    have he : (closedBall z (1 / 4)).indicator W = F • localBallIndicator z := by
      funext x
      unfold localBallIndicator
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ closedBall z (1 / 4)
      · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [he, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hF, localBallIndicator_norm_eq]
  rw [hW] at hBound
  have hVal : 0 ≤ auxiliaryBallValueL4 a z := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hCoef : auxiliaryBallValueL4 a z + F * I₄ ≤ (1 + I₄) * (auxiliaryBallValueL4 a z + F) := by
    nlinarith [mul_nonneg hI₄ hVal]
  exact hBound.trans ((mul_le_mul_of_nonneg_left hCoef hC.le).trans_eq (by ring))

end QG.Scalar.Geometry.AuxiliaryPrice
