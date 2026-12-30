import QG.Scalar.Measurements.Area.Modular.AreaFrameMenuRelative
import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeLimit

/-! Mixture-to-ground exhaustion from the individual uniform ground costs. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.AreaSource
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open RelativeVariational QG.Witness
open private menuWeight_nonneg menuWeight_sum from QG.Scalar.Measurements.Area.Modular.AreaFrameMenu
open private continuousOn_operatorTest from QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeLimit
open private mem_generated_of_mem from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private frameLeft_mul from QG.Scalar.Measurements.Area.Modular.AreaFrameRelativeMonotone

/-- An integrated operator-test bound for the full physical algebra
bounds the canonical ground relative costs on its split frames. -/
theorem frameRelative_le_of_interval_tests {H : Hilbert} {M : Algebra H} (F : Corners H M)
    (ρ σ : State H) (r s : ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hs : Restriction F σ s) (C : ℝ≥0∞)
    (hTests : ∀ Z : ℝ → Op H, (∀ x, Z x ∈ M) →
      (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (operatorTest ρ σ (Z x) x)) ≤ C)
    (j : ℕ) : relative (r j) (s j) ≤ C := by
  refine relative_le_of_optimal_tests (r j) (s j) C ?_
  intro a b A B I J n
  let T := optimalTest A B I J n
  let Φ := (F.view j).left.pull
  have hTest (Z : Op (F.space j)) (x : ℝ) :
      operatorTest (r j) (s j) Z x = operatorTest ρ σ (Φ Z) x := by
    have hmul (U V : Op (F.space j)) : Φ (U * V) = Φ U * Φ V := frameLeft_mul _ _ _
    have hstar (U : Op (F.space j)) : Φ U.adjoint = (Φ U).adjoint := pullAdjoint _ _
    unfold operatorTest
    rw [hr j Z, hs j Z, hr j (Z * Z.adjoint), hs j (Z.adjoint * Z)]
    change (1 - x) * (2 * (ρ.read (Φ Z) - σ.read (Φ Z)).re -
      x * (ρ.read (Φ (Z * Z.adjoint))).re - (1 - x) * (σ.read (Φ (Z.adjoint * Z))).re) = _
    rw [hmul, hmul, hstar]
  have hMem (x : ℝ) : Φ (T x) ∈ M := by
    exact F.fill.2.2.le (mem_generated_of_mem (Set.mem_iUnion.mpr ⟨j, ⟨T x,rfl⟩⟩))
  simpa only [hTest] using hTests (fun x => Φ (T x)) hMem

private theorem ofReal_sum_le_sum_ofReal {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ENNReal.ofReal (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha h =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl h)

/-- Convexity in the state against the very same reference, including
infinite costs and zero weights. -/
theorem relative_mixture_ground_le {H : Hilbert} {ι : Type} [Fintype ι]
    (ρ σ : State H) (entry : ι → State H) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (hρ : ∀ A, ρ.read A = ∑ i, (p i : ℂ) * (entry i).read A) :
    relative ρ σ ≤ ∑ i, ENNReal.ofReal (p i) * relative (entry i) σ := by
  refine relative_le_of_optimal_tests ρ σ _ ?_
  intro a b F G I J n
  let Z := optimalTest F G I J n
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hRead (A : Op H) : (ρ.read A).re = ∑ i, p i * ((entry i).read A).re := by
    rw [hρ, Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hAff (A : Op H) (x : ℝ) :
      operatorTest ρ σ A x = ∑ i, p i * operatorTest (entry i) σ A x := by
    have hConst (v : ℝ) : (∑ i, p i * v) = v := by
      rw [← Finset.sum_mul, hpSum, one_mul]
    have hDiff : (ρ.read A).re - (σ.read A).re =
        ∑ i, p i * (((entry i).read A).re - (σ.read A).re) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hRead, hConst]
    have hScale (q : ℝ) (f : ι → ℝ) :
        q * (∑ i, p i * f i) = ∑ i, p i * (q * f i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [operatorTest, Complex.sub_re]
    conv_lhs => rw [hDiff, hRead (A * A.adjoint), ← hConst ((σ.read (A.adjoint * A)).re)]
    simp only [hScale, ← Finset.sum_sub_distrib, ← mul_sub]
  have hz : ContinuousOn Z (Ioo (0 : ℝ) 1) :=
    (optimalTest_continuousOn F G I J n).mono Ioo_subset_Icc_self
  let f (i : ι) (x : ℝ) := ENNReal.ofReal (operatorTest (entry i) σ (Z x) x)
  have hm (i : ι) : AEMeasurable (f i) μ :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_operatorTest (entry i) σ hz)).aemeasurable measurableSet_Ioo
  change (∫⁻ x, ENNReal.ofReal (operatorTest ρ σ (Z x) x) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ∑ i, ENNReal.ofReal (p i) * f i x ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (operatorTest ρ σ (Z x) x) ≤
        ∑ i, ENNReal.ofReal (p i) * f i x
      rw [hAff]
      simpa only [f, ENNReal.ofReal_mul (hp _)] using
        ofReal_sum_le_sum_ofReal Finset.univ (fun i => p i * operatorTest (entry i) σ (Z x) x)
    _ = ∑ i, ENNReal.ofReal (p i) * ∫⁻ x, f i x ∂μ := by
      rw [lintegral_finsetSum' _ (fun i _ => (hm i).const_mul _)]
      exact Finset.sum_congr rfl fun i _ => lintegral_const_mul'' _ (hm i)
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      gcongr
      exact operator_integral_le_relative (entry i) σ Z

/-- At fixed dilation the true-ground reference needs only a finite bound
for each individual letter on those same frames. The mixture inherits the
weighted bound, and all relative costs have finite limits. -/
theorem sameFrame_menu_ground_limits {K : Hilbert} {M : Algebra K} {m : ℕ}
    (F : Corners K M) (entry : Option (Fin m) → State K) (ρ : State K)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A)
    (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hz : ∀ i, Restriction F (entry i) (z i))
    (C : Option (Fin m) → ℝ≥0∞) (hC : ∀ i, C i < ⊤)
    (hEntry : ∀ i n, relative (z i n) (z none n) ≤ C i) :
    ∃ d : Option (Fin m) → ℝ≥0∞, ∃ D : ℝ≥0∞,
      d none = 0 ∧ (∀ i, d i ≤ C i ∧ Tendsto (fun n => relative (z i n) (z none n)) atTop (𝓝 (d i))) ∧
      D ≤ (∑ i, ENNReal.ofReal (menuWeight p i) * d i) ∧ D < ⊤ ∧
      Tendsto (fun n => relative (r n) (z none n)) atTop (𝓝 D) := by
  let d (i : Option (Fin m)) := ⨆ n, relative (z i n) (z none n)
  let D := ⨆ n, relative (r n) (z none n)
  have hd (i : Option (Fin m)) : d i ≤ C i := iSup_le (hEntry i)
  have hD : D ≤ ∑ i, ENNReal.ofReal (menuWeight p i) * d i := by
    refine iSup_le fun n => ?_
    have hMix := relative_mixture_ground_le (r n) (z none n) (fun i => z i n)
      (menuWeight p) (menuWeight_nonneg hp hpSum) (menuWeight_sum p) (fun A => by
        rw [hr n A, hρ]
        simp only [hz _ n A])
    refine hMix.trans (Finset.sum_le_sum fun i _ => ?_)
    gcongr
    exact le_iSup (fun n => relative (z i n) (z none n)) n
  have hBlank : d none = 0 := by
    apply le_antisymm (iSup_le fun n => ?_) bot_le
    have h := relative_le_log_of_domination (z none n) (z none n) (a := 1) le_rfl
      (fun A _ => by rw [one_mul])
    simpa using h
  refine ⟨d, D, hBlank, fun i => ⟨hd i, tendsto_atTop_iSup
      (frameRelative_monotone F (entry i) (entry none) (z i) (z none) (hz i) (hz none))⟩, hD,
    hD.trans_lt ?_, tendsto_atTop_iSup (frameRelative_monotone F ρ (entry none) r (z none) hr (hz none))⟩
  exact ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hd i).trans_lt (hC i))

/-- The standard menu consumer needs only uniform per-entry ground bounds
and the local entropy identities after the frame limits are eliminated. -/
theorem sameFrame_menu_of_entry_ground_bounds {K : Hilbert} {M : Algebra K} {m : ℕ}
    (F : Corners K M) (entry : Option (Fin m) → State K) (ρ : State K)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A)
    (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hz : ∀ i, Restriction F (entry i) (z i))
    (hEqual : ∀ i n, entropy (z i n) = entropy (z none n))
    (hEntryFinite : ∀ i n, vonNeumann (z i n) < ⊤ ∧
      crossEntropy (z i n) (z none n) < ⊤)
    (hMixFinite : ∀ n, vonNeumann (r n) < ⊤ ∧ crossEntropy (r n) (z none n) < ⊤)
    (hEntryTrace : ∀ i n, (crossEntropy (z i n) (z none n)).toReal - entropy (z none n) =
      (relative (z i n) (z none n)).toReal)
    (hMixCross : ∀ n, (crossEntropy (r n) (z none n)).toReal - entropy (z none n) =
      ∑ i, menuWeight p i * ((crossEntropy (z i n) (z none n)).toReal - entropy (z none n)))
    (hMixTrace : ∀ n, entropy (r n) - entropy (z none n) =
      (crossEntropy (r n) (z none n)).toReal - entropy (z none n) -
        (relative (r n) (z none n)).toReal)
    (hLocal : ∀ n, entropy (r n) - entropy (z none n) =
      ∑ i, if 0 < menuWeight p i then menuWeight p i * (relative (z i n) (r n)).toReal else 0)
    (C : Option (Fin m) → ℝ≥0∞) (hC : ∀ i, C i < ⊤)
    (hEntry : ∀ i n, relative (z i n) (z none n) ≤ C i) :
    ∃ s k, MenuFrames F entry ρ p s k := by
  obtain ⟨d, D, hBlank, hEntryLim, _, hD, hDLim⟩ :=
    sameFrame_menu_ground_limits F entry ρ p hp hpSum hρ r z hr hz C hC hEntry
  obtain ⟨a, hALim⟩ := sameFrame_menu_positive_limits F entry ρ p hp hpSum hρ r z hr hz
  exact ⟨_, _, sameFrame_menu_of_relative_limits F entry ρ p hp hpSum hρ r z hr hz
    hEqual hEntryFinite hMixFinite hEntryTrace hMixCross hMixTrace hLocal D d a hBlank
    (fun i => ((hEntryLim i).1.trans_lt (hC i)).ne) hD.ne (fun i => (hEntryLim i).2) hDLim
    (fun i hi => (hALim i hi).2)⟩

end QG.Scalar.Laboratory
