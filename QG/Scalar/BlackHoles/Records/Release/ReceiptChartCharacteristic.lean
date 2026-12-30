import QG.Scalar.BlackHoles.Records.Release.ReceiptProjectedWickChart
import QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding

/-! Exact finite white-coordinate laws from physical Weyl matrix elements. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace NNReal ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson QG.Oscillator
open QG.Recognition QG.Scalar.Laboratory

namespace QG.Scalar.Records

open QG.Scalar.Binding
open ReceiptCaughtWickReadings (caughtCylinder caughtCylinder_bounded ordinaryCoordinates)
open private stdRead from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics} {n : ℕ}

instance receiptSchwartzChartLaw_finite (g : SchwartzMap (Coord n) ℂ) :
    IsFiniteMeasure (receiptSchwartzChartLaw g) := by
  have hg : Integrable (fun q => ‖g q‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (g.continuous.measurable.aestronglyMeasurable)).mp (g.memLp 2 volume)
  let : IsFiniteMeasure ((volume : Measure (Coord n)).withDensity
      (fun q => (‖g q‖₊ ^ 2 : ℝ≥0))) := by
    apply isFiniteMeasure_withDensity
    have h := (hasFiniteIntegral_iff_enorm.mp hg.2).ne
    simpa [Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow,
      norm_nonneg, enorm_eq_nnnorm] using h
  unfold receiptSchwartzChartLaw
  exact Measure.isFiniteMeasure_map _ _

/-- The full signed characteristic of an unnormalized finite column. -/
def receiptChartCharacteristic (g : SchwartzMap (Coord n) ℂ) (a : Fin n → ℝ) : ℂ :=
  ∫ q, (‖g q‖ ^ 2 : ℝ) • gaussChar a (stdRead n q)

theorem receiptSchwartzChartLaw_characteristic (g : SchwartzMap (Coord n) ℂ) (a : Fin n → ℝ) :
    (∫ y, gaussChar a y ∂receiptSchwartzChartLaw g) = receiptChartCharacteristic g a := by
  let density : Coord n → NNReal := fun q => ‖g q‖₊ ^ 2
  have hDen : Measurable density := by dsimp only [density]; fun_prop
  rw [receiptSchwartzChartLaw, integral_map (stdRead n).continuous.measurable.aemeasurable
    (gaussBB a).1.aestronglyMeasurable, integral_withDensity_eq_integral_smul hDen]
  rfl

/-- A finite ordinary cylinder law is determined by the ordinary physical
position Weyls evaluated on that vector at every real frequency. -/
theorem ordinaryCylinder_law_eq_chart_of_characteristic {K : Hilbert} (S : Sectors K)
    (b : WhiteBasis) (v : K.E) (g : SchwartzMap (Coord n) ℂ)
    (h : ∀ a : Fin n → ℝ, ⟪v, S.M (Boson.assemble b a) v⟫_ℂ = receiptChartCharacteristic g a) :
    (S.joint b n).law v = receiptSchwartzChartLaw g := by
  let := (S.joint b n).finite v
  apply gaussDetermines n
  intro a
  rw [← boundedDiag (S.joint b n) (gaussBB a), S.joint_M, h a, receiptSchwartzChartLaw_characteristic]

/-- For a caught column the correct characteristic tests act through its
original left pull. No choice of equipment basis enters this marginal test. -/
theorem caughtCylinder_law_eq_chart_of_characteristic (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (g : SchwartzMap (Coord n) ℂ)
    (h : ∀ a : Fin n → ℝ,
      ev v (W.kit.split.left.pull (carry x.J (unitaryOp (S.M (Boson.assemble b a))))) =
        receiptChartCharacteristic g a) :
    (caughtCylinder W S b n).law v = receiptSchwartzChartLaw g := by
  let E := caughtCylinder W S b n
  let := E.finite v
  change E.law v = receiptSchwartzChartLaw g
  apply gaussDetermines n
  intro a
  have hTest : E.bounded (gaussChar a) =
      W.kit.split.left.pull (carry x.J (unitaryOp (S.M (Boson.assemble b a)))) := by
    rw [caughtCylinder_bounded W S b (gaussBB a)]
    congr 2
    exact ContinuousLinearMap.ext (S.joint_M b n a)
  rw [← boundedDiag E (gaussBB a), hTest]
  change ev v _ = _
  rw [h a, receiptSchwartzChartLaw_characteristic]

/-- The actual caught marginal is the sum of the finite laws determined
separately by Weyl matrix elements on its occupation fibres. -/
theorem caughtCylinder_law_eq_sum_chart_of_characteristic (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (g : (Fin l.count → ℕ) → SchwartzMap (Coord n) ℂ)
    (h : ∀ i (a : Fin n → ℝ), ⟪ordinaryCoordinates W v i,
      S.M (Boson.assemble b a) (ordinaryCoordinates W v i)⟫_ℂ = receiptChartCharacteristic (g i) a) :
    (caughtCylinder W S b n).law v = Measure.sum (fun i => receiptSchwartzChartLaw (g i)) :=
  caughtCylinder_law_eq_sum_chart_laws W S b v g fun i =>
    ordinaryCylinder_law_eq_chart_of_characteristic S b _ (g i) (h i)

/-- A separate characteristic check on each physical occupation fibre
supplies the full finite Wick multiplication graph. -/
theorem caughtProjectedWick_graph_of_fibre_characteristics (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (D : CoordinateCubic n) (hD : CubicSymmetric D)
    (t : ℝ) (C : Fin n → ℂ) (g : (Fin l.count → ℕ) → SchwartzMap (Coord n) ℂ)
    (h : ∀ i (a : Fin n → ℝ), ⟪ordinaryCoordinates W v i,
      S.M (Boson.assemble b a) (ordinaryCoordinates W v i)⟫_ℂ = receiptChartCharacteristic (g i) a)
    (hSum : Summable fun i => ‖cubicLowerRow D t C (g i)‖ ^ 2) :
    ∃ z : W.kit.H.E, Graph ((caughtCylinder W S b n).mult (receiptProjectedWickSymbol D t C)) v z ∧
      ‖z‖ ^ 2 = ∑' i, ‖cubicLowerRow D t C (g i)‖ ^ 2 :=
  caughtProjectedWick_graph_of_fibre_chart_laws W S b v D hD t C g
    (fun i => ordinaryCylinder_law_eq_chart_of_characteristic S b _ (g i) (h i)) hSum

end QG.Scalar.Records
