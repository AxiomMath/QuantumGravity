import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReflection
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedExtract
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphMate

/-! Conjugate reflection in the screened Bochner sections of the old release. -/

noncomputable section

open ContinuousLinearMap MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex Placement)
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.OccupiedSectionMate

open OccupiedExtract (MeasureAxis)
open OccupiedFourier (JointMeasure signedTransform)
open OccupiedSection (sectionMap section_ae)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open MovingGraphMate (baseNeg baseNeg_preserving)
open private ae_sections from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSection

/-- The right pull across a physical pair split preserves the travelling
mate law, with the reflected centre momentum and the opposite sign cell. -/
theorem right_cut_mate {c : Constants} (x : Realized c) (S : Split x.H x.H x.H)
    (pair_mate : ∀ u t, x.θ.boundary.symmetry.mate (S.pair u t) =
      S.pair (x.θ.boundary.symmetry.mate u) (x.θ.boundary.symmetry.mate t))
    (a : Cell) (d : ℝ) (P : Space3) (v : x.H.E) :
    x.θ.boundary.symmetry.mate (S.right.pull (OccupiedTravel.cut x a d P) v) =
      S.right.pull (OccupiedTravel.cut x a.mate d (-P)) (x.θ.boundary.symmetry.mate v) := by
  let M := RowMate.mateOp x.θ.boundary.symmetry
  let A := S.right.pull (OccupiedTravel.cut x a d P)
  let A' := S.right.pull (OccupiedTravel.cut x a.mate d (-P))
  have h : M.comp A = A'.comp M := by
    apply ContinuousLinearMap.ext_on S.full
    rintro _ ⟨u, t, rfl⟩
    change x.θ.boundary.symmetry.mate (A (S.pair u t)) =
      A' (x.θ.boundary.symmetry.mate (S.pair u t))
    simp only [A, A', S.second, pair_mate, OccupiedReflection.cut_mate]
  exact DFunLike.congr_fun h v

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ)

local notation "residual" => (Placement.residual (I.released.placement (r j)))

/-- The two extracted sections at opposite centre momenta have the same
cell mask and conjugate phases under the actual boundary mate. -/
theorem sectionMap_mate [SFinite (I.released.placement (r j)).labelMeasure]
    (pair_mate : ∀ u t, x.θ.boundary.symmetry.mate ((residual).pair u t) =
      (residual).pair (x.θ.boundary.symmetry.mate u) (x.θ.boundary.symmetry.mate t))
    (rows : StoppedRows I) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)
    (a : Cell) (ha : a.dyad = j) (b : ℝ)
    (u : (B.clock.H j).E) :
    ∀ᵐ z : ℝ × Space3 ∂(volume : Measure (ℝ × Space3)),
      ∀ᵐ e ∂MeasureAxis I j,
        sectionMap I j a.mate b
          (signedTransform I j rows hj hr hm false (QG.Canonical.ClockEntry.blockMate B.clock j u))
          (baseNeg z) e =
        x.θ.boundary.symmetry.mate
          (sectionMap I j a b (signedTransform I j rows hj hr hm true u) z e) := by
  let M := RowMate.mateOp x.θ.boundary.symmetry
  let uPos := signedTransform I j rows hj hr hm true u
  let uNeg := signedTransform I j rows hj hr hm false (QG.Canonical.ClockEntry.blockMate B.clock j u)
  have hFourier : ∀ᵐ p : JointIndex ∂JointMeasure I j,
      uNeg p = M (uPos (p.1, p.2.1, p.2.2.1, -p.2.2.2)) := by
    have h := OccupiedReflection.signedTransform_mate I rows j hj hr hm
      (QG.Canonical.ClockEntry.blockMate B.clock j u)
    rw [(B.clockEntry.reversal j hj).involutive u] at h
    exact h
  have hNeg := baseNeg_preserving.quasiMeasurePreserving.ae (section_ae I j a.mate b ha uNeg)
  have hReflect := baseNeg_preserving.quasiMeasurePreserving.ae (ae_sections I j hFourier)
  filter_upwards [section_ae I j a b ha uPos, hNeg, hReflect] with z hPos hNeg hReflect
  let A := (residual).right.pull (OccupiedTravel.cut x a z.1 z.2)
  let A' := (residual).right.pull (OccupiedTravel.cut x a.mate z.1 (-z.2))
  filter_upwards [hPos, hNeg, hReflect] with e hp hn hf
  change a.phase b z.1 • sectionMap I j a b uPos z e =
    (if e.1.1.1 = j ∧ a.good z.1 e.2 then A (uPos (e.1, z.1, e.2, z.2)) else 0) at hp
  change a.mate.phase b z.1 • sectionMap I j a.mate b uNeg (baseNeg z) e =
    (if e.1.1.1 = j ∧ a.good z.1 e.2 then A' (uNeg (e.1, z.1, e.2, -z.2)) else 0) at hn
  change uNeg (e.1, z.1, e.2, -z.2) = M (uPos (e.1, z.1, e.2, -(-z.2))) at hf
  rw [neg_neg] at hf
  apply smul_right_injective x.H.E (show a.mate.phase b z.1 ≠ 0 from Complex.exp_ne_zero _)
  change a.mate.phase b z.1 • sectionMap I j a.mate b uNeg (baseNeg z) e =
    a.mate.phase b z.1 • M (sectionMap I j a b uPos z e)
  have hPhase (v : x.H.E) : a.mate.phase b z.1 • M v = M (a.phase b z.1 • v) := by
    rw [a.phase_mate, map_smulₛₗ]
  rw [hn, hPhase, hp]
  by_cases he : e.1.1.1 = j ∧ a.good z.1 e.2
  · simp only [ite_eq_left he, hf]
    exact (right_cut_mate x residual pair_mate a z.1 z.2 _).symm
  · simp only [ite_eq_right he, map_zero]

end QG.Scalar.Binding.OccupiedSectionMate
