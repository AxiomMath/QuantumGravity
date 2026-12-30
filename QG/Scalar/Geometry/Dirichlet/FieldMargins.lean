import QG.Scalar.Geometry.Dirichlet.AuxInput
import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Scalar.Geometry.Dirichlet.SmoothPoint
import QG.Scalar.Geometry.Dirichlet.Weighted

/-! Uniform metric margins and the stationary representative fields in the strong chart. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048

private theorem norm_slot_le (p : Auxiliary 2) (i : AuxiliarySlot) :
    ‖slot i p‖ ≤ ‖p‖ := by
  rcases i with ⟨(_ | _), (_ | j)⟩
  · exact (norm_fst_le p.1).trans (norm_fst_le p)
  · change ‖vectorComponent j p.1.2‖ ≤ ‖p‖
    have hj := (vectorComponent j).le_of_opNorm_le (vectorComponent_opNorm_le j) p.1.2
    rw [one_mul] at hj
    exact hj.trans ((norm_snd_le p.1).trans (norm_fst_le p))
  · exact (norm_fst_le p.2).trans (norm_snd_le p)
  · change ‖vectorComponent j p.2.2‖ ≤ ‖p‖
    have hj := (vectorComponent j).le_of_opNorm_le (vectorComponent_opNorm_le j) p.2.2
    rw [one_mul] at hj
    exact hj.trans ((norm_snd_le p.2).trans (norm_snd_le p))

/-- A common bound for all eight pointwise auxiliary values. -/
theorem realizeAux_pointwise (p : Auxiliary 2) (i : AuxiliarySlot) (x : Space3) :
    ‖auxiliarySlot (realizeAux p) i x‖ ≤ ‖scalarDerivativeBCF [] (by simp)‖ * ‖p‖ := by
  rw [auxiliarySlot_realizeAux]
  let A := scalarDerivativeBCF [] (by simp)
  exact ((A (slot i p)).norm_coe_le_norm x).trans
    (A.le_opNorm_of_le (norm_slot_le p i))

/-- A uniform strong radius gives lower and upper eigenvalue margins for
the spatial metric and a positive margin for the lapse. -/
theorem realizeAux_metric_lapse_bounds (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (y : Amp) (p : Auxiliary 2),
      SmoothEnergy y → xNorm 2 y + ‖p‖ < r → ∀ x,
      (spatialMetric c y (realizeAux p) x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧
        ((2 : ℝ) • (1 : Mat3) - spatialMetric c y (realizeAux p) x).PosDef ∧
        (1 / 2 : ℝ) < 1 + (realizeAux p).2.1 x := by
  obtain ⟨δ, hδ, hM⟩ := small_metric_bounds
  obtain ⟨M, hM₀, hpoint⟩ := pointwiseFields_xNorm_two
  let A := ‖scalarDerivativeBCF [] (by simp)‖
  let B := ‖c.kappa‖ * M
  let C := max 1 (A + B)
  have hA : 0 ≤ A := norm_nonneg (scalarDerivativeBCF [] (by simp))
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) hM₀.le
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min δ (1 / 2) / C, div_pos (lt_min hδ (by norm_num)) hC, fun y p hy hr x => ?_⟩
  let X := xNorm 2 y
  let P := ‖p‖
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  have hsmall : C * (X + P) < min δ (1 / 2) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hr
  have hsum : A * P + B * X ≤ C * (X + P) := calc
    _ ≤ (A + B) * (X + P) := by
      nlinarith only [mul_nonneg hA hX, mul_nonneg hB hP]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hX hP)
  have huu : ‖(realizeAux p).1.1 x‖ ≤ A * P := realizeAux_pointwise p (false, none) x
  have hnu : ‖(realizeAux p).2.1 x‖ ≤ A * P := realizeAux_pointwise p (true, none) x
  have hq (i j : Axis) : ‖position y (tt i j) x‖ ≤ M * X := by
    have hsum₀ : 0 ≤ ∑ k, ‖partialD (position y (tt i j)) k x‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    exact (le_add_of_nonneg_right
      (add_nonneg (norm_nonneg (velocity y (tt i j) x)) hsum₀)).trans
      ((add_assoc _ _ _).ge.trans (hpoint y hy (tt i j) x))
  have hsym : (spatialMetric c y (realizeAux p) x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [spatialMetric, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hy i j).1, show kr i j = kr j i by simp [kr, eq_comm]]
  have hentry (i j : Axis) :
      ‖spatialMetric c y (realizeAux p) x i j - kr i j‖ < δ := by
    have hk : ‖kr i j‖ ≤ 1 := by by_cases h : i = j <;> simp [kr, h]
    change ‖(1 + (realizeAux p).1.1 x) * kr i j + c.kappa * position y (tt i j) x - kr i j‖ < δ
    rw [show (1 + (realizeAux p).1.1 x) * kr i j + c.kappa * position y (tt i j) x - kr i j =
      (realizeAux p).1.1 x * kr i j + c.kappa * position y (tt i j) x by ring]
    calc
      _ ≤ ‖(realizeAux p).1.1 x * kr i j‖ + ‖c.kappa * position y (tt i j) x‖ := norm_add_le _ _
      _ ≤ A * P + B * X := by
        rw [norm_mul, norm_mul, show B * X = ‖c.kappa‖ * (M * X) from mul_assoc _ _ _]
        exact add_le_add ((mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
          (by simpa only [mul_one] using huu)) (mul_le_mul_of_nonneg_left (hq i j) (norm_nonneg _))
      _ ≤ C * (X + P) := hsum
      _ < δ := hsmall.trans_le (min_le_left _ _)
  obtain ⟨hlo, hhi⟩ := hM _ hsym hentry
  refine ⟨hlo, hhi, ?_⟩
  have hn : ‖(realizeAux p).2.1 x‖ < (1 / 2 : ℝ) :=
    (hnu.trans ((le_add_of_nonneg_right (mul_nonneg hB hX)).trans hsum)).trans_lt
      (hsmall.trans_le (min_le_right _ _))
  linarith only [(abs_lt.mp (show |(realizeAux p).2.1 x| < (1 / 2 : ℝ) from hn)).1]

private theorem spatialMetric_posDef_of_margin {h : Mat3}
    (hh : (h - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef) : h.PosDef := by
  have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  simpa only [sub_add_cancel] using hh.add hI

/-- The margin field of zero-source stationarity holds at every point
on one strong ball. The determinant identity places no bound on the shift. -/
theorem realizeAux_stationary_margins (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (y : Amp) (p : Auxiliary 2),
      SmoothEnergy y → xNorm 2 y + ‖p‖ < r → ∀ x,
      (spatialMetric c y (realizeAux p) x).PosDef ∧ 0 < 1 + (realizeAux p).2.1 x ∧
        (spatialBlock (liftMetric c y (realizeAux p) x + (0 : Space3 → Tensor) x)).PosDef ∧
        (liftMetric c y (realizeAux p) x + (0 : Space3 → Tensor) x).det < 0 := by
  obtain ⟨r, hr, hm⟩ := realizeAux_metric_lapse_bounds c
  refine ⟨r, hr, fun y p hy hsmall x => ?_⟩
  obtain ⟨hlo, _, hn⟩ := hm y p hy hsmall x
  have hh := spatialMetric_posDef_of_margin hlo
  have hN := (by norm_num : (0 : ℝ) < 1/2).trans hn
  exact ⟨hh, hN, zeroSource_margins hh hN⟩

/-- The strong radius and smooth auxiliary realization give the regular
point used to differentiate the compact variation planes. -/
theorem realizeAux_regularPoint (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (y : Amp) (p : Auxiliary 2),
      SmoothEnergy y → xNorm 2 y + ‖p‖ < r →
      (∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) →
      Energy.RegularPoint c y (realizeAux p) := by
  obtain ⟨r, hr, hm⟩ := realizeAux_stationary_margins c
  refine ⟨r, hr, fun y p hy hsmall hp => regularPoint_of_smooth_fields hy hp fun x => ?_⟩
  obtain ⟨hh, hn, _, _⟩ := hm y p hy hsmall x
  exact ⟨hh, hn⟩

/-- Smooth strong representatives supply the regularity field of stationarity. -/
theorem realizeAux_stationary_regular {p : Auxiliary 2}
    (hp : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f)
    (f : Function3) (hf : f ∈ auxFields (realizeAux p)) :
    (∀ n : ℕ, ContDiff ℝ n f) ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
      ∀ i, MemLp (partialD f i) 2 volume := by
  refine ⟨hp f hf, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
    rw [auxiliarySlot_realizeAux]
    exact scalarValue_tendsto (slot i p)
  · intro j
    obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
    rw [auxiliarySlot_realizeAux]
    exact (memLp_congr_ae (gradientRate_ae j (slot i p))).mp (Lp.memLp _)

/-- All eight strong representatives are in the physical Dirichlet L⁶ class. -/
theorem realizeAux_stationary_dirichlet (p : Auxiliary 2)
    (f : Function3) (hf : f ∈ auxFields (realizeAux p)) : MemLp f 6 volume := by
  obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
  rw [auxiliarySlot_realizeAux]
  exact (memLp_congr_ae (scalarDerivativeBCF_ae_L6 [] (by simp) (slot i p)).symm).mp (Lp.memLp _)

end QG.Scalar.Geometry.Dirichlet
