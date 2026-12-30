import QG.Scalar.BlackHoles.Records.Release.ReceiptCanonicalChartLaw
import QG.Scalar.BlackHoles.Records.Release.TrainJointPhase

/-! The finite quadrature law on the retained train's actual split, with
its original equipment occupation basis. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Oscillator QG.Recognition
open QG.Scalar.Laboratory QG.Canonical.TrainTransfer

namespace QG.Scalar.Records

open QG.Scalar.Binding RetainedTrain
open ReceiptFreeCharge (coordinates)
open SpectralBlockSum (blockSpectrum blockSpectrum_bounded blockSpectrum_law)
open private left_coordinates from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private mapFibreEquiv from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtWickReadings

variable {c : Constants} {x : Realized c} {m n : ℕ} {packet : Fin m → Amp}

private def retainedTrainMemoryBasis (reset : Reset x packet) :
    HilbertBasis (Fin m → ℕ) ℂ reset.memory.E :=
  HilbertBasis.mk (orthonormal_iff_ite.mpr reset.unit)
    (by rw [Submodule.dense_iff_topologicalClosure_eq_top.mp reset.total])

/-- Ordinary field coordinates in every original occupation of the
retained train, including the whole field spectator in each slot. -/
def retainedTrainOrdinaryCoordinates (reset : Reset x packet) :
    reset.carrier.E ≃ₗᵢ[ℂ] lp (fun _ : Fin m → ℕ => x.H.E) 2 :=
  (coordinates reset.split (retainedTrainMemoryBasis reset)).trans (mapFibreEquiv x.J.symm)

/-- The finite real position law on the actual release reset. -/
def retainedTrainCylinder (reset : Reset x packet) (S : Sectors x.H)
    (b : WhiteBasis) (n : ℕ) : Spectral reset.carrier (Fin n → ℝ) :=
  blockSpectrum (retainedTrainOrdinaryCoordinates reset) (fun _ => S.joint b n)

/-- Bounded white-cylinder tests are the field tests on the actual reset
split. The retained train memory is untouched by the test. -/
theorem retainedTrainCylinder_bounded (reset : Reset x packet) (S : Sectors x.H)
    (b : WhiteBasis) {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f) :
    (retainedTrainCylinder reset S b n).bounded f =
      reset.split.left.pull (carry x.J ((S.joint b n).bounded f)) := by
  ext v
  apply (retainedTrainOrdinaryCoordinates reset).injective
  apply lp.ext
  funext i
  rw [retainedTrainCylinder, blockSpectrum_bounded _ _ hf]
  let W := retainedTrainMemoryBasis reset
  change (S.joint b n).bounded f (x.J.symm (coordinates reset.split W v i)) =
    x.J.symm (coordinates reset.split W
      (reset.split.left.pull (carry x.J ((S.joint b n).bounded f)) v) i)
  rw [left_coordinates reset.split W, carryApply, x.J.symm_apply_apply]

/-- The incoming column paired with the original ready memory has the
exact canonical oscillator law of its ordinary field chart. -/
theorem retainedTrainCylinder_ready_law (reset : Reset x packet) (S : Sectors x.H)
    (b : WhiteBasis) (g : SchwartzMap (Coord n) ℂ) :
    (retainedTrainCylinder reset S b n).law
      (reset.split.pair (x.J (ordinaryReceiptSchwartzChart S b g)) (reset.basis 0)) =
      receiptSchwartzChartLaw g := by
  let E := retainedTrainCylinder reset S b n
  let u := ordinaryReceiptSchwartzChart S b g
  let v := reset.split.pair (x.J u) (reset.basis 0)
  let := E.finite v
  change E.law v = receiptSchwartzChartLaw g
  apply gaussDetermines n
  intro a
  rw [← boundedDiag E (gaussBB a), receiptSchwartzChartLaw_characteristic]
  change ⟪v, (retainedTrainCylinder reset S b n).bounded (gaussChar a) v⟫_ℂ = _
  rw [retainedTrainCylinder_bounded reset S b (gaussBB a)]
  change ⟪reset.split.pair (x.J u) (reset.basis 0),
    reset.split.left.pull (carry x.J ((S.joint b n).bounded (gaussChar a)))
      (reset.split.pair (x.J u) (reset.basis 0))⟫_ℂ = _
  rw [reset.split.first, reset.split.inner, reset.unit, ite_eq_left rfl, mul_one, carryApply,
    x.J.symm_apply_apply, LinearIsometryEquiv.inner_map_map, S.joint_M]
  exact ordinaryReceiptSchwartzChart_weyl_read S b g a

/-- For the actual reached reset vector, a check of the ordinary Weyl
matrix elements in every original memory slot determines the full law.
The incoming and the reached charts may have different spectator
occupations and different total field amplitudes in each slot. -/
theorem retainedTrainCylinder_law_of_fibre_characteristics (reset : Reset x packet)
    (S : Sectors x.H) (b : WhiteBasis) (w : reset.carrier.E)
    (g : (Fin m → ℕ) → SchwartzMap (Coord n) ℂ)
    (h : ∀ i (a : Fin n → ℝ), ⟪retainedTrainOrdinaryCoordinates reset w i,
      S.M (Boson.assemble b a) (retainedTrainOrdinaryCoordinates reset w i)⟫_ℂ =
        receiptChartCharacteristic (g i) a) :
    (retainedTrainCylinder reset S b n).law w = Measure.sum (fun i => receiptSchwartzChartLaw (g i)) := by
  rw [retainedTrainCylinder, blockSpectrum_law]
  simp_rw [fun i => ordinaryCylinder_law_eq_chart_of_characteristic S b
    (retainedTrainOrdinaryCoordinates reset w i) (g i) (h i)]

/-- The two actual finite columns used by the released lowering rows are
the ready input and the passive exchange of the inverse-phase input. The
ready input has its canonical chart law. The reached comparison requires
the displayed matrix elements of the exact post-exchange field fibres. -/
theorem retainedTrain_twoCylinder_laws (reset : Reset x packet) (Γ : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (gIn : SchwartzMap (Coord n) ℂ)
    (gReached : (Fin m → ℕ) → SchwartzMap (Coord n) ℂ) :
    let u := x.J (ordinaryReceiptSchwartzChart S b gIn)
    let phase := trainPhaseCylinder x Γ packet S b n
    let reached := reset.exchange (reset.split.pair (phase.symm u) (reset.basis 0))
    (∀ i (a : Fin n → ℝ), ⟪retainedTrainOrdinaryCoordinates reset reached i,
      S.M (Boson.assemble b a) (retainedTrainOrdinaryCoordinates reset reached i)⟫_ℂ =
        receiptChartCharacteristic (gReached i) a) →
    (retainedTrainCylinder reset S b n).law (reset.split.pair u (reset.basis 0)) =
      receiptSchwartzChartLaw gIn ∧
    (retainedTrainCylinder reset S b n).law reached =
      Measure.sum (fun i => receiptSchwartzChartLaw (gReached i)) := by
  intro u phase reached hReached
  exact ⟨retainedTrainCylinder_ready_law reset S b gIn,
    retainedTrainCylinder_law_of_fibre_characteristics reset S b reached gReached hReached⟩

end QG.Scalar.Records
