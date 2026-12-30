import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSigned
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTravel

/-! Conjugate reflection of the stopped release and the travelling shell cut. -/

noncomputable section

open ContinuousLinearMap MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct
open QG.Canonical.ReleasedColumn (JointIndex ReleaseIndex)
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.OccupiedReflection

open OccupiedStopped (StoppedRows CoefficientsMeasurable lineInput lineInput_ae)
open OccupiedFourier (signedTransform signedTransform_full)
open private fibre from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped
open private frequency_neg from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

section Stopped

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (I : QG.Canonical.BH.Inputs B) (rows : StoppedRows I) (j : ℕ)
  (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
  (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)

private theorem coefficients_mate (v : (B.clock.H j).E) (e : ReleaseIndex) :
    OccupiedStopped.coefficients I rows j hj hr false v e =
      x.θ.boundary.symmetry.mate
        (OccupiedStopped.coefficients I rows j hj hr true (QG.Canonical.ClockEntry.blockMate B.clock j v) e) := by
  let y := fibre I rows j hr e ((I.released.completed j hj).positive false v e)
  let t := OccupiedTrim.w B.clock.s j e.2.1
  let M := RowMate.mateOp x.θ.boundary.symmetry
  change t • M y = M (t • y)
  simp only [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal]

/-- The common stop and real trim take the negative input to the mate
of the positive input evaluated at the actual block reversal. -/
theorem lineInput_mate (v : (B.clock.H j).E) :
    lineInput I rows j hj hr false (hm false) v
      =ᵐ[(I.released.placement (r j)).labelMeasure.prod (volume : Measure (ℝ × Space3))]
      fun e : ReleaseIndex => x.θ.boundary.symmetry.mate
        (lineInput I rows j hj hr true (hm true) (QG.Canonical.ClockEntry.blockMate B.clock j v) e) := by
  filter_upwards [lineInput_ae I rows j hj hr false (hm false) v,
    lineInput_ae I rows j hj hr true (hm true) (QG.Canonical.ClockEntry.blockMate B.clock j v)]
    with e h₁ h₂
  rw [h₁, h₂]
  exact coefficients_mate I rows j hj hr v e

/-- The two installed signed transforms differ by the boundary mate,
block reversal and reflection of the independent centre momentum. -/
theorem signedTransform_mate (v : (B.clock.H j).E) :
    signedTransform I j rows hj hr hm false v
      =ᵐ[(I.released.placement (r j)).labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))]
      fun e : JointIndex => x.θ.boundary.symmetry.mate
        (signedTransform I j rows hj hr hm true (QG.Canonical.ClockEntry.blockMate B.clock j v)
          (e.1, e.2.1, e.2.2.1, -e.2.2.2)) := by
  simp only [signedTransform_full]
  exact I.released.fourierMate (r j) _ _ (lineInput_mate I rows j hj hr hm v)

end Stopped

section Travel

variable {c : Constants} (x : Realized c)

private theorem enlarged_mate (a : Cell) (d : ℝ) (P : Space3) (n : ℕ) (k : Shell n) :
    a.enlarged d P n (-k) c ↔ a.mate.enlarged d (-P) n k c := by
  have hk : Body.momentum c (-k) = -Body.momentum c k := by
    simp only [Body.momentum, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
  have hP : ‖P + -Body.momentum c k‖ = ‖-P + Body.momentum c k‖ := by
    rw [← norm_neg (P + -Body.momentum c k), neg_add, neg_neg]
  simp only [Cell.enlarged, Cell.mate, Cell.scale, Cell.scaleIndex, Cell.mid, edge, hk, hP,
    Body.energy, Pi.neg_apply, frequency_neg, norm_neg]

/-- On the realized Fock space, the travelling cut intertwines the actual
mate with the opposite sign cell at the opposite centre momentum. -/
theorem cut_mate (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    x.θ.boundary.symmetry.mate (OccupiedTravel.cut x a d P v) =
      OccupiedTravel.cut x a.mate d (-P) (x.θ.boundary.symmetry.mate v) := by
  let M := x.θ.boundary.symmetry
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro n
  have hleft := (vacancyFock_wave_mate x.F M (OccupiedTravel.cut x a d P v) n).trans
    (QG.Boson.mateSector_congr (OccupiedTravel.wave x a d P n v))
  filter_upwards [hleft, OccupiedTravel.wave x a.mate d (-P) n (M.mate v),
    vacancyFock_wave_mate x.F M v n] with k h₁ h₂ h₃
  change x.F.wave n (M.mate (OccupiedTravel.cut x a d P v)) k =
    x.F.wave n (OccupiedTravel.cut x a.mate d (-P) (M.mate v)) k
  rw [h₁, h₂, h₃]
  funext σ
  have hcut := enlarged_mate (c := c) a d P n k
  by_cases hk : a.enlarged d P n (-k) c
  · simp [QG.Boson.mateSector, hk, hcut.mp hk]
  · simp [QG.Boson.mateSector, hk, mt hcut.mpr hk]

end Travel

end QG.Scalar.Binding.OccupiedReflection
