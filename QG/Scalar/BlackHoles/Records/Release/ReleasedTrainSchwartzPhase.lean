import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainCylinder
import QG.Scalar.Laboratory.Resets.PaddedCubic

/-! Both installed finite phases act by the exact cubic multipliers in
the canonical ordinary field chart, including on incoming Schwartz columns. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Oscillator QG.Recognition
open QG.Scalar.Laboratory QG.Canonical.TrainTransfer

namespace QG.Scalar.Records

open RetainedTrain
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private coordinateTest coordinateTest_ae coordinateTest_total
  fockTest cylinderVacuumEmbedding cylinderVacuumEmbedding_test
  from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private phaseAt from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private stdRead from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian

variable {c : Constants} {x : Realized c} {m n : ℕ} {packet : Fin m → Amp}

private theorem receiptCylinderEmbedding_cubic {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    (D : CoordinateCubic n) (t : ℝ) (u : Osc n) :
    cylinderVacuumEmbedding S b n (coordinateCubicMultiplier D t u) =
      S.cylinder b (wickCubic_measurable D) t (cylinderVacuumEmbedding S b n u) := by
  let V := (cylinderVacuumEmbedding S b n).toContinuousLinearMap
  let W := (coordinateCubicMultiplier D t).toLinearIsometry.toContinuousLinearMap
  let U := (S.cylinder b (wickCubic_measurable D) t).toLinearIsometry.toContinuousLinearMap
  suffices he : V.comp W = U.comp V from DFunLike.congr_fun he u
  apply onTotal (coordinateTest_total n)
  intro f
  let h := wave t ∘ wickCubic D
  have hh : IsBoundedBorel h := bb_comp (waveBB t) (wickCubic_measurable D)
  let hf := (⟨h * f.val, bbMul hh f.property⟩ :
    {f : (Fin n → ℝ) → ℂ // IsBoundedBorel f})
  have hCoord : coordinateCubicMultiplier D t (coordinateTest f) = coordinateTest hf := by
    apply Lp.ext
    filter_upwards [coordinateCubicMultiplier_apply_ae D t (coordinateTest f),
      coordinateTest_ae f, coordinateTest_ae hf] with q hq hqf hqprod
    rw [hq, hqf, hqprod]
    change h (stdRead n q) * (f.val (stdRead n q) * _) =
      (h (stdRead n q) * f.val (stdRead n q)) * _
    exact (mul_assoc _ _ _).symm
  change cylinderVacuumEmbedding S b n (coordinateCubicMultiplier D t (coordinateTest f)) =
    S.cylinder b (wickCubic_measurable D) t (cylinderVacuumEmbedding S b n (coordinateTest f))
  rw [hCoord, cylinderVacuumEmbedding_test, cylinderVacuumEmbedding_test, Sectors.cylinder_apply]
  change (S.joint b n).bounded (h * f.val) S.vac =
    (S.joint b n).bounded h ((S.joint b n).bounded f.val S.vac)
  exact (boundedMul _ hh f.property _).symm

/-- The ordinary finite field chart intertwines the full Wick phase on
every Schwartz vector, including the inverse sign. -/
theorem ordinaryReceiptSchwartzChart_cubicPhase {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    (D : CoordinateCubic n) (t : ℝ) (g : SchwartzMap (Coord n) ℂ) :
    S.cylinder b (wickCubic_measurable D) t (ordinaryReceiptSchwartzChart S b g) =
      ordinaryReceiptSchwartzChart S b (cubicPhaseSchwartz D t g) := by
  unfold ordinaryReceiptSchwartzChart
  rw [← receiptCylinderEmbedding_cubic]
  congr 1
  exact (cubicPhaseSchwartz_toLp D t g).symm

/-- The actual finite train phase acts on the installed field chart at the
signed parameter appearing in the original train circuit. -/
theorem retainedTrainPhase_schwartz (Γ : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (g : SchwartzMap (Coord n) ℂ) :
    let D : CoordinateCubic n := fun i j k => trainCubicCoeff Γ packet b i.val j.val k.val
    trainPhaseCylinder x Γ packet S b n (x.J (ordinaryReceiptSchwartzChart S b g)) =
      x.J (ordinaryReceiptSchwartzChart S b (cubicPhaseSchwartz D (-1 / c.hbar) g)) := by
  intro D
  simp only [trainPhaseCylinder, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [ordinaryReceiptSchwartzChart_cubicPhase]

/-- The actual input to the passive exchange is the canonical embedding
of the inverse-phase Schwartz vector at the same parameters. -/
theorem retainedTrainPhase_inverse_schwartz (Γ : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (g : SchwartzMap (Coord n) ℂ) :
    let D : CoordinateCubic n := fun i j k => trainCubicCoeff Γ packet b i.val j.val k.val
    (trainPhaseCylinder x Γ packet S b n).symm (x.J (ordinaryReceiptSchwartzChart S b g)) =
      x.J (ordinaryReceiptSchwartzChart S b (cubicPhaseSchwartz D (1 / c.hbar) g)) := by
  intro D
  simp only [trainPhaseCylinder, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply, Sectors.cylinder_symm,
    neg_div, neg_neg, ordinaryReceiptSchwartzChart_cubicPhase]
  rfl

end QG.Scalar.Records
