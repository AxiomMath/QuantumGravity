import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureOffsetScreen
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyShape

/-! The original master and shaped Cauchy vectors lie in one larger
real chiral interval on the original Cartesian carrier. -/

noncomputable section

open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private chiralCompactFourier_eq_transform1 from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
open private tsupport_clm_subset from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyShape

private theorem offsetCauchy_mem {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    {a b h : ℝ} (hab : a < b) (hA : I.A = -1+h) (hB : I.B = 2*b+1+h)
    (v : dialScreen) (q : ModeIndex → ℝ → ℝ)
    (hSmooth : ∀ j, ContDiff ℝ ∞ (q j))
    (hSupport : ∀ j, tsupport (q j) ⊆ Icc (b-a) (b+a))
    (hRead : ∀ j : ModeIndex, areaEnclosureScreenCoordinates b v j =ᵐ[areaRadialMeasure] fun p =>
      (Real.sqrt (2*p.val/c.hbar) : ℂ) * transform1 (q j) p.val) :
    (areaEnclosureChiralScreenEquiv B (b+h)).symm v ∈ areaAngularLogitReal ModeIndex c := by
  have hCompact (j : ModeIndex) : HasCompactSupport (q j) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hSupport j)
  have hOpen (j : ModeIndex) : tsupport (q j) ⊆ Ioo (-1) (2*b+1) := by
    intro s hs
    have h := hSupport j hs
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  apply areaEnclosureOffsets_in_realLogit B b h hA hB v q hSmooth hCompact hOpen
  intro j
  have hi := (hSmooth j).continuous.integrable_of_hasCompactSupport (μ := volume) (hCompact j)
  have hs : support (q j) ⊆ Icc (-1) (2*b+1) :=
    subset_tsupport _ |>.trans ((hOpen j).trans Ioo_subset_Icc_self)
  exact (hRead j).mono fun p hp => by
    rw [hp]
    dsimp only
    rw [chiralCompactFourier_eq_transform1 hi hs p.val]

/-- Both literal Cauchy labels enter one enlarged interval. Translation
to a positive `Band` changes the tip date by the same amount, leaving
the original physical vectors and their momentum cutoff unchanged. -/
theorem areaEnclosureCauchy_both_in_realLogit {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    {a b h : ℝ} (hab : a < b) (hA : I.A = -1+h) (hB : I.B = 2*b+1+h)
    (z : Label) (hQ : SliceSupport z.1 (closedBall 0 a))
    (hP : SliceSupport z.2 (closedBall 0 a)) :
    let E := areaEnclosureChiralScreenEquiv B (b+h)
    E.symm (areaEnclosureCauchyPoint c.quantum z) ∈ areaAngularLogitReal ModeIndex c ∧
      E.symm (areaEnclosureShapePoint hab c.quantum z hQ hP) ∈ areaAngularLogitReal ModeIndex c := by
  dsimp only
  constructor
  · exact offsetCauchy_mem B hab hA hB _ (areaEnclosureModeCauchyProfile b z)
      (fun j => (areaEnclosureModeCauchyProfile_law hab z hQ hP j).1)
      (fun j => (areaEnclosureModeCauchyProfile_law hab z hQ hP j).2.1)
      (areaEnclosureScreenCoordinates_cauchy hab c.quantum z hQ hP)
  · let q := areaEnclosureShapeModeFamily b z
    have hReg := areaEnclosureShapeModeFamily_regular hab z hQ hP
    have he (j : ModeIndex) :
        (fun s => q s j) = transformShape (areaEnclosureModeCauchyProfile b z) j :=
      funext fun s => areaEnclosureShapeModeFamily_apply hab z hQ hP s j
    apply offsetCauchy_mem B hab hA hB (areaEnclosureShapePoint hab c.quantum z hQ hP)
      (transformShape (areaEnclosureModeCauchyProfile b z))
    · intro j
      rw [← he j]
      exact (lp.evalCLM ℝ (fun _ : ModeIndex => ℝ) 2 j).contDiff.comp hReg.1
    · intro j
      rw [← he j]
      exact (tsupport_clm_subset (lp.evalCLM ℝ (fun _ : ModeIndex => ℝ) 2 j) q).trans hReg.2
    · intro j
      unfold areaEnclosureShapePoint
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact areaEnclosureShapeCoordinates_apply_ae hab c.quantum z hQ hP j

end QG.Scalar.Laboratory
