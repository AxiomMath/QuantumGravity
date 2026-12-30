import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysisCovariance
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFirstCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReflection

/-! The positive joint momentum law determines the law on both clock signs. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (JointIndex Placement)

namespace QG.Scalar.Binding.OccupiedFieldMomentum

open MovingOldAnalysis (blockRead)
open OccupiedActions (momentumPreimage momentumPreimage_measurable)
open OccupiedCovariance (blockRead_mate)
open OccupiedFourier (JointMeasure signedTransform)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open private joint_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
open private shifted_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

local notation "physicalMate" => x.θ.boundary.symmetry.mate

private def reverseMomentum (U : Set Space3) : Set Space3 := (fun q : Space3 => -q) ⁻¹' U

private theorem preimage_reverse (c : Constants) (U : Set Space3) :
    reverseMomentum (momentumPreimage c U) = momentumPreimage c (reverseMomentum U) := by
  ext q
  change (c.hbar / c.length) • (-q) ∈ U ↔ -((c.hbar / c.length) • q) ∈ U
  rw [smul_neg]

private theorem translated_reverse (c : Constants) (P : Space3) (U : Set Space3) :
    reverseMomentum ((-P + ·) ⁻¹' momentumPreimage c (reverseMomentum U)) =
      (P + ·) ⁻¹' momentumPreimage c U := by
  ext q
  change -((c.hbar / c.length) • (-P + -q)) ∈ U ↔ (c.hbar / c.length) • (P + q) ∈ U
  rw [← neg_add, smul_neg, neg_neg]

private theorem charge_mate {U : Set Space3} (hU : MeasurableSet U) (v : x.H.E) :
    physicalMate (x.F.charge.P (Prod.snd ⁻¹' U) v) =
      x.F.charge.P (Prod.snd ⁻¹' reverseMomentum U) (physicalMate v) := by
  have hm := BindingSourceMate.momentumCut x (momentumPreimage_measurable (c := c) hU) v
  change physicalMate (RowMomentum.cut x (momentumPreimage c U) v) =
    RowMomentum.cut x (reverseMomentum (momentumPreimage c U)) (physicalMate v) at hm
  have hcut (V : Set Space3) :
      RowMomentum.cut x (momentumPreimage c V) = x.F.charge.P (Prod.snd ⁻¹' V) :=
    BindingFirstCopies.momentum_cut_eq x V
  rw [preimage_reverse, hcut, hcut] at hm
  exact hm

private theorem right_cut_mate (S : Split x.H x.H x.H)
    (pairMate : ∀ u t, physicalMate (S.pair u t) = S.pair (physicalMate u) (physicalMate t))
    {V : Set Space3} (hV : MeasurableSet V) (v : x.H.E) :
    physicalMate (S.right.pull (RowMomentum.cut x V) v) =
      S.right.pull (RowMomentum.cut x (reverseMomentum V)) (physicalMate v) := by
  let M := RowMate.mateOp x.θ.boundary.symmetry
  let A := S.right.pull (RowMomentum.cut x V)
  let A' := S.right.pull (RowMomentum.cut x (reverseMomentum V))
  have h : M.comp A = A'.comp M := by
    apply ContinuousLinearMap.ext_on S.full
    rintro _ ⟨u, t, rfl⟩
    change physicalMate (A (S.pair u t)) = A' (physicalMate (S.pair u t))
    simp only [A, A', S.second, pairMate, BindingSourceMate.momentumCut x hV t, reverseMomentum]
  exact DFunLike.congr_fun h v

private def reflect (p : JointIndex) : JointIndex := (p.1, p.2.1, p.2.2.1, -p.2.2.2)

variable (I : QG.Canonical.BH.Inputs B) (rows : StoppedRows I) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)

local notation "labels" => Placement.labelMeasure (I.released.placement (r j))
local notation "residual" => Placement.residual (I.released.placement (r j))
local notation "jointField" => (fun side v => signedTransform I j rows hj hr hm side (blockRead B.clock j v))

private theorem field_mate (v : x.H.E) : ∀ᵐ p : JointIndex ∂JointMeasure I j,
    jointField false v p = physicalMate (jointField true (physicalMate v) (reflect p)) := by
  have h := OccupiedReflection.signedTransform_mate I rows j hj hr hm (blockRead B.clock j v)
  rw [← blockRead_mate B j hj v] at h
  exact h

/-- Reflect the ambient charge and the full sum of centre and travelling
momentum to pass from the positive joint field to either signed field. -/
theorem fieldMomentum
    (pairMate : ∀ u t, physicalMate ((residual).pair u t) = (residual).pair (physicalMate u) (physicalMate t))
    (hPositive : ∀ (U : Set Space3), MeasurableSet U → ∀ v : x.H.E,
      ∀ᵐ p : JointIndex ∂JointMeasure I j,
        jointField true (x.F.charge.P (Prod.snd ⁻¹' U) v) p =
          (residual).right.pull (RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' momentumPreimage c U))
            (jointField true v p))
    (side : Bool) (U : Set Space3) (hU : MeasurableSet U) (v : x.H.E) :
    ∀ᵐ p : JointIndex ∂JointMeasure I j,
      jointField side (x.F.charge.P (Prod.snd ⁻¹' U) v) p =
        (residual).right.pull (RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' momentumPreimage c U))
          (jointField side v p) := by
  cases side
  · have hR : MeasurePreserving reflect (JointMeasure I j) (JointMeasure I j) :=
      joint_preserving (MeasurePreserving.id labels) (LinearIsometryEquiv.neg ℝ (E := Space3))
    have hU' : MeasurableSet (reverseMomentum U) := measurable_neg hU
    filter_upwards [field_mate I rows j hj hr hm (x.F.charge.P (Prod.snd ⁻¹' U) v),
      hR.quasiMeasurePreserving.ae (hPositive (reverseMomentum U) hU' (physicalMate v)),
      field_mate I rows j hj hr hm v] with p hleft hpos hright
    let E := (-p.2.2.2 + ·) ⁻¹' momentumPreimage c (reverseMomentum U)
    let A := (residual).right.pull (RowMomentum.cut x E)
    let A' := (residual).right.pull (RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' momentumPreimage c U))
    let y := jointField true (physicalMate v) (reflect p)
    have hE : MeasurableSet E := shifted_measurable _ (momentumPreimage_measurable (c := c) hU')
    have hcut : physicalMate (A y) = A' (physicalMate y) := by
      have h := right_cut_mate residual pairMate hE y
      rw [show reverseMomentum E = (p.2.2.2 + ·) ⁻¹' momentumPreimage c U from
        translated_reverse c p.2.2.2 U] at h
      exact h
    calc
      _ = physicalMate (jointField true (physicalMate (x.F.charge.P (Prod.snd ⁻¹' U) v)) (reflect p)) := hleft
      _ = physicalMate (jointField true (x.F.charge.P (Prod.snd ⁻¹' reverseMomentum U) (physicalMate v)) (reflect p)) :=
        congrArg (fun t => physicalMate (jointField true t (reflect p))) (charge_mate hU v)
      _ = physicalMate (A y) := congrArg physicalMate hpos
      _ = A' (physicalMate y) := hcut
      _ = _ := congrArg A' hright.symm
  · exact hPositive U hU v

end QG.Scalar.Binding.OccupiedFieldMomentum
