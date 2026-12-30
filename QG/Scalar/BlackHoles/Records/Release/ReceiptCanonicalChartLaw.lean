import QG.Scalar.BlackHoles.Records.Release.ReceiptChartCharacteristic

/-! The physical oscillator chart on the white cyclic subspace supplies
the exact finite law after embedding, with all occupation fibres retained. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace NNReal ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson QG.Oscillator
open QG.Recognition QG.Scalar.Laboratory

namespace QG.Scalar.Records

open QG.Scalar.Binding
open ReceiptCaughtWickReadings (caughtCylinder caughtCylinder_bounded ordinaryCoordinates)
open private stdRead characterMomentum characterMomentum_inner
  from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private coordinateTest coordinateTest_ae coordinateTest_total
  fockTest cylinderVacuumEmbedding cylinderVacuumEmbedding_test
  from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics} {n : ℕ}

private theorem receiptCoordinateWeyl_ae (a : Fin n → ℝ) (u : Osc n) :
    ∀ᵐ q ∂volume, weylCoord 1 0 (characterMomentum a) u q = gaussChar a (stdRead n q) * u q := by
  filter_upwards [weylCoord_apply 1 0 (characterMomentum a) u] with q hq
  simpa only [smul_zero, sub_zero, div_one, characterMomentum_inner, gaussChar,
    Complex.ofReal_neg, mul_neg, neg_mul] using hq

private theorem receiptCylinderEmbedding_weyl {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    (a : Fin n → ℝ) (u : Osc n) :
    cylinderVacuumEmbedding S b n (weylCoord 1 0 (characterMomentum a) u) =
      S.M (Boson.assemble b a) (cylinderVacuumEmbedding S b n u) := by
  let V := (cylinderVacuumEmbedding S b n).toContinuousLinearMap
  let W := (weylCoord 1 0 (characterMomentum a)).toLinearIsometry.toContinuousLinearMap
  let M := (S.M (Boson.assemble b a)).toLinearIsometry.toContinuousLinearMap
  suffices he : V.comp W = M.comp V from DFunLike.congr_fun he u
  apply onTotal (coordinateTest_total n)
  intro f
  let af := (⟨gaussChar a * f.val, bbMul (gaussBB a) f.property⟩ :
    {f : (Fin n → ℝ) → ℂ // IsBoundedBorel f})
  have hCoord : weylCoord 1 0 (characterMomentum a) (coordinateTest f) = coordinateTest af := by
    apply Lp.ext
    filter_upwards [receiptCoordinateWeyl_ae a (coordinateTest f), coordinateTest_ae f,
      coordinateTest_ae af] with q hw hf ha
    rw [hw, hf, ha]
    change gaussChar a (stdRead n q) * (f.val (stdRead n q) * _) =
      (gaussChar a (stdRead n q) * f.val (stdRead n q)) * _
    exact (mul_assoc _ _ _).symm
  change cylinderVacuumEmbedding S b n (weylCoord 1 0 (characterMomentum a) (coordinateTest f)) =
    S.M (Boson.assemble b a) (cylinderVacuumEmbedding S b n (coordinateTest f))
  rw [hCoord, cylinderVacuumEmbedding_test, cylinderVacuumEmbedding_test]
  change (S.joint b n).bounded (gaussChar a * f.val) S.vac =
    S.M (Boson.assemble b a) ((S.joint b n).bounded f.val S.vac)
  rw [← S.joint_M, boundedMul _ (gaussBB a) f.property]

/-- The canonical ordinary field inclusion of the finite Schwartz column. -/
def ordinaryReceiptSchwartzChart {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    (g : SchwartzMap (Coord n) ℂ) : K.E :=
  cylinderVacuumEmbedding S b n (coordL2 g)

/-- The same canonical oscillator chart intertwines the characteristic
Weyls on every ordinary Schwartz column, independent of normalization. -/
theorem ordinaryReceiptSchwartzChart_weyl_read {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    (g : SchwartzMap (Coord n) ℂ) (a : Fin n → ℝ) :
    ⟪ordinaryReceiptSchwartzChart S b g,
      S.M (Boson.assemble b a) (ordinaryReceiptSchwartzChart S b g)⟫_ℂ =
      receiptChartCharacteristic g a := by
  unfold ordinaryReceiptSchwartzChart
  rw [← receiptCylinderEmbedding_weyl, LinearIsometry.inner_map_map, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [receiptCoordinateWeyl_ae a (coordL2 g), g.coeFn_toLp 2 volume] with q hq hg
  change ⇑(coordL2 g) q = g q at hg
  simp only [hq, hg, RCLike.inner_apply, Complex.real_smul]
  change gaussChar a (stdRead n q) * g q * conj (g q) =
    (↑(‖g q‖ ^ 2) : ℂ) * gaussChar a (stdRead n q)
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

/-- The white-coordinate measure of the embedded column is its exact
Lebesgue density image. -/
theorem ordinaryReceiptSchwartzChart_law {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    (g : SchwartzMap (Coord n) ℂ) :
    (S.joint b n).law (ordinaryReceiptSchwartzChart S b g) = receiptSchwartzChartLaw g :=
  ordinaryCylinder_law_eq_chart_of_characteristic S b _ g
    (ordinaryReceiptSchwartzChart_weyl_read S b g)

/-- The original vacuum-memory entrance has the full ordinary chart law.
The memory norm is paid through the actual split and vacuum basis. -/
theorem caughtCylinder_start_law (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis)
    (g : SchwartzMap (Coord n) ℂ) :
    (caughtCylinder W S b n).law (W.start (x.J (ordinaryReceiptSchwartzChart S b g))) =
      receiptSchwartzChartLaw g := by
  apply caughtCylinder_law_eq_chart_of_characteristic W S b
  intro a
  let u := ordinaryReceiptSchwartzChart S b g
  let C := carry x.J (unitaryOp (S.M (Boson.assemble b a)))
  change ev (W.kit.split.pair (x.J u) (W.basis 0)) (W.kit.split.left.pull C) = _
  rw [ev, W.kit.split.first, W.kit.split.inner, W.unit]
  simp only [ite_true, mul_one]
  rw [carryApply, x.J.symm_apply_apply, LinearIsometryEquiv.inner_map_map]
  exact ordinaryReceiptSchwartzChart_weyl_read S b g a

/-- A caught column realized by separate canonical finite chart vectors in
its occupation fibres has the sum of those exact laws. -/
theorem caughtCylinder_law_of_canonical_fibres (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (g : (Fin l.count → ℕ) → SchwartzMap (Coord n) ℂ)
    (h : ∀ i, ordinaryCoordinates W v i = ordinaryReceiptSchwartzChart S b (g i)) :
    (caughtCylinder W S b n).law v = Measure.sum (fun i => receiptSchwartzChartLaw (g i)) :=
  caughtCylinder_law_eq_sum_chart_laws W S b v g fun i =>
    (congrArg ((S.joint b n).law) (h i)).trans (ordinaryReceiptSchwartzChart_law S b (g i))

end QG.Scalar.Records
