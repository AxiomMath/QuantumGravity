import QG.Scalar.Measurements.Area.Exterior.ScreenQuartic
import QG.Scalar.Measurements.Area.LowBlock.Bands
import QG.Scalar.Measurements.Area.LowBlock.CartesianMonomials

/-! The undilated scalar and screened tensor packet profiles. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.TensorTests
open QG.Scalar.Measurements.Area.LowBlock
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Measurements.Area.Exterior

/-- The chosen radial window and the extra tensor radial factor. -/
def legWeight (o : Option Component) (x : Space3) : ℝ :=
  match o with
  | none => firstWindow x
  | some (.inr _) => secondWindow x
  | some (.inl _) => secondWindow x * ‖x‖^4

/-- The physical unit-scale profile with the real Fourier convention. -/
def legProfile (o : Option Component) {d : ℕ} (m : CartIndex d) (x : Space3) (i : Component) : ℂ :=
  (legWeight o x : ℂ) * fourierMonomial m x * screenCoordinate (o.getD sc) x i

private theorem legWeight_continuous (o : Option Component) : Continuous (legWeight o) := by
  have h : Continuous radialWindow := (radialWindow_contDiff (n := 0)).continuous
  have h₁ : Continuous firstWindow := h.comp (continuous_norm.pow 2)
  have h₂ : Continuous secondWindow := h.comp (continuous_const.mul (continuous_norm.pow 2))
  cases o with
  | none => exact h₁
  | some a =>
    cases a with
    | inl a => exact h₂.mul (continuous_norm.pow 4)
    | inr a => exact h₂

private theorem legWeight_nonneg (o : Option Component) (x : Space3) : 0 ≤ legWeight o x := by
  cases o with
  | none => exact radialWindow_nonneg _
  | some a =>
    cases a with
    | inl a => exact mul_nonneg (radialWindow_nonneg _) (pow_nonneg (norm_nonneg _) _)
    | inr a => exact radialWindow_nonneg _

private theorem legWeight_le (o : Option Component) {x : Space3} (hx : ‖x‖ ≤ 2) :
    legWeight o x ≤ 16 := by
  cases o with
  | none => exact (radialWindow_le_one _).trans (by norm_num)
  | some a =>
    cases a with
    | inl a =>
      change radialWindow (4*‖x‖^2) * ‖x‖^4 ≤ 16
      have h := mul_le_mul (radialWindow_le_one (4*‖x‖^2))
        (pow_le_pow_left₀ (norm_nonneg _) hx 4) (pow_nonneg (norm_nonneg _) _) zero_le_one
      norm_num at h
      exact h
    | inr a => exact (radialWindow_le_one _).trans (by norm_num)

private theorem legWeight_memBand {o : Option Component} {x : Space3} (hx : legWeight o x ≠ 0) :
    bandCore 1 x := by
  cases o with
  | none => constructor <;> linarith [firstWindow_ring hx]
  | some a =>
    cases a with
    | inl a =>
      have h : secondWindow x ≠ 0 := (mul_ne_zero_iff.mp hx).1
      constructor <;> linarith [secondWindow_ring h]
    | inr a => constructor <;> linarith [secondWindow_ring hx]

theorem legProfile_memBand {o : Option Component} {d : ℕ} {m : CartIndex d} {x : Space3}
    (hx : legProfile o m x ≠ 0) : bandCore 1 x := by
  apply legWeight_memBand (o := o)
  intro h
  apply hx
  funext i
  simp [legProfile, h]

private theorem legProfile_measurable (o : Option Component) {d : ℕ} (m : CartIndex d)
    (i : Component) : Measurable (fun x => legProfile o m x i) :=
  ((Complex.continuous_ofReal.comp (legWeight_continuous o)).measurable.mul
    (fourierMonomial_continuous m).measurable).mul (measurable_screenCoordinate _ _)

private theorem legProfile_component_le (o : Option Component) {d : ℕ} (m : CartIndex d)
    {x : Space3} (hx : ‖x‖ ≤ 2) (i : Component) : ‖legProfile o m x i‖ ≤ 160 * (2 : ℝ)^(3*d) := by
  have hScreen : ‖screenCoordinate (o.getD sc) x i‖ ≤ 10 := by
    cases o with
    | none =>
      rcases i with ⟨i, j⟩ | ⟨⟩ <;> norm_num [screenCoordinate, sc]
    | some a =>
      rcases a with ⟨a, b⟩ | ⟨⟩
      · exact screenCoordinate_norm_le_ten a b x i
      · rcases i with ⟨i,j⟩ | ⟨⟩ <;> norm_num [screenCoordinate]
  rw [legProfile, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (legWeight_nonneg o x)]
  calc
    _ ≤ 16 * (2 : ℝ)^(3*d) * 10 :=
      mul_le_mul (mul_le_mul (legWeight_le o hx) (fourierMonomial_norm_le m hx)
        (norm_nonneg _) (by norm_num)) hScreen (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem legBall_memLp (C : ℝ) :
    MemLp ((Metric.closedBall (0 : Space3) 2).indicator (fun _ => C)) 2 volume :=
  memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet C
    (Or.inr measure_closedBall_lt_top.ne)

private theorem legProfile_valid (o : Option Component) {d : ℕ} (m : CartIndex d) :
    Amplitude (legProfile o m) := by
  refine ⟨fun i => ?_, ae_of_all _ fun x => ?_⟩
  · apply (legBall_memLp (160 * (2 : ℝ)^(3*d))).mono'
    · exact (legProfile_measurable o m i).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : Space3) 2
      · rw [indicator_of_mem hx]
        exact legProfile_component_le o m (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) i
      · rw [indicator_of_notMem hx]
        have hz : legProfile o m x = 0 := by
          by_contra hn
          exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using (legProfile_memBand hn).2)
        rw [hz, Pi.zero_apply, norm_zero]
  · change Screen x (((legWeight o x : ℂ) * fourierMonomial m x) • screenCoordinate (o.getD sc) x)
    exact screen_smul _ (screenCoordinate_screen _ _)

private theorem legWeight_even (o : Option Component) (x : Space3) :
    legWeight o (-x) = legWeight o x := by
  cases o with
  | none => simp [legWeight, firstWindow]
  | some a => cases a <;> simp [legWeight, secondWindow]

private theorem legProfile_realSection (o : Option Component) {d : ℕ} (m : CartIndex d) :
    RealSection (legProfile o m) := by
  refine ⟨legProfile_valid o m, ae_of_all _ fun x => ?_⟩
  funext i
  have h : conj (screenCoordinate (o.getD sc) x i) = screenCoordinate (o.getD sc) x i := by
    apply Complex.ext
    · simp
    · simp [screenCoordinate_real]
  simp [realMate, legProfile, legWeight_even, fourierMonomial_neg, screenCoordinate_even, h]

def legAtOne (o : Option Component) {d : ℕ} (m : CartIndex d) : realFrameSpace :=
  realFrameOfAmp (legProfile o m) (legProfile_realSection o m)

theorem legAtOne_frameRep (o : Option Component) {d : ℕ} (m : CartIndex d) :
    frameRep (legAtOne o m) =ᵐ[volume] legProfile o m :=
  realFrameOfAmp_rep _ _

theorem legAtOne_norm_le : ∃ C > 0, ∀ (o : Option Component) {d : ℕ} (m : CartIndex d),
    ‖legAtOne o m‖ ≤ C * (2 : ℝ)^(3*d) := by
  let B := 160 * Real.sqrt (Fintype.card Component : ℝ)
  let e := (Metric.closedBall (0 : Space3) 2).indicator (fun _ => B)
  have he : MemLp e 2 volume := legBall_memLp B
  let E : Lp ℝ 2 (volume : Measure Space3) := he.toLp e
  refine ⟨1+‖E‖, by positivity, ?_⟩
  intro o d m
  let P := legProfile o m
  have hP : MemLp (packFrame P) 2 volume := packFrame_memLp _ (legProfile_valid o m)
  have h : ‖hP.toLp (packFrame P)‖ ≤ (2 : ℝ)^(3*d) * ‖E‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hP.coeFn_toLp, he.coeFn_toLp] with x hX hE
    change ‖(hP.toLp (packFrame P)) x‖ ≤ _ * ‖(he.toLp e) x‖
    rw [hX, hE]
    by_cases hx : x ∈ Metric.closedBall (0 : Space3) 2
    · rw [show e x = B from indicator_of_mem hx _, Real.norm_of_nonneg (by positivity : 0 ≤ B)]
      rw [EuclideanSpace.norm_eq]
      have hRadius : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      calc
        _ ≤ Real.sqrt (∑ _ : Component, (160 * (2 : ℝ)^(3*d))^2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (legProfile_component_le o m hRadius i) 2)
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          simp only [B, Finset.card_univ]
          ring
    · have hz : P x = 0 := by
        by_contra hn
        exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using (legProfile_memBand hn).2)
      rw [show e x = 0 from indicator_of_notMem hx _, show packFrame P x = 0 from by simp [packFrame, hz],
        norm_zero, norm_zero, mul_zero]
  exact h.trans (by nlinarith only [show 0 ≤ (2 : ℝ)^(3*d) by positivity])

end QG.Scalar.Measurements.Area.Exterior
