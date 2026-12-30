import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedDepths

/-! Assemble the original positive travelling read and its mate on the
full signed late block. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Scalar.Binding QG.Canonical QG.Canonical.BindingRanges
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalAdmittedRead

open QG.Canonical.BH.IdleLaw (Live Table Feed)
open RadialEmissionBank (PhysicalSources FactorInputs)
open PhysicalAdmittedDepths (space mixedLevels admittedEnclosure)
open PhysicalClockResolution (mate_negative)
open private signed_apart signed_apart' mateConjugate from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
open private mate_norm from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  {T : Table B} {feed : ∀ s : Live B, Feed p (T.atKey s)} {IZ : Iso x.H x.H}
  (copies : ∀ s : Live B, EmissionSpace.Copies p (T.atKey s).initial
    (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ)

private abbrev mate := RowMate.mateOp x.θ.boundary.symmetry

/-- The original positive operator and its literal convergent slot read,
with the read confined in each dyad's actual depth-zero span. -/
structure PositiveRead where
  operator : ℕ → Op x.H
  contract : ∀ j v, signedLateProjection B true j v = v → ‖operator j v‖ ≤ ‖v‖
  read : ∀ j v, ∃ output : Live B → x.H.E,
    HasSum output (operator j (signedLateProjection B true j v)) ∧
      ∀ s, output s ∈ space copies 0 j

variable {copies} (P : PositiveRead copies)

def positive (j : ℕ) : Op x.H := P.operator j * signedLateProjection B true j

private theorem positive_mem (j : ℕ) (v : x.H.E) : positive P j v ∈ space copies 0 j := by
  obtain ⟨output, hs, hm⟩ := P.read j v
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
    (Filter.Eventually.of_forall fun t => (space copies 0 j).sum_mem fun s _ => hm s)

/-- Add the reversed conjugate of the positive travelling read on the
negative half of the original late block. -/
def signed (j : ℕ) : Op x.H := positive P j + mateConjugate (positive P j)

theorem signed_apply (j : ℕ) (v : x.H.E) :
    signed P j v = positive P j v + mate (positive P j (mate v)) := rfl

private theorem positive_right (j : ℕ) (v : x.H.E) :
    positive P j (lateProjection B.clock j v) = positive P j v := by
  have h : signedLateProjection B true j * lateProjection B.clock j = signedLateProjection B true j := by
    rw [lateProjection_halfSum B j, mul_add, (signedLateProjection_project B true j).2,
      signed_apart' (B := B) (j := j), add_zero]
  exact congrArg (P.operator j) (DFunLike.congr_fun h v)

theorem signed_supported (j : ℕ) : signed P j * lateProjection B.clock j = signed P j := by
  apply ContinuousLinearMap.ext
  intro v
  change signed P j (lateProjection B.clock j v) = signed P j v
  have commute : lateProjection B.clock j (mate v) = mate (lateProjection B.clock j v) :=
    PhysicalClockResolution.late_commutes_mate B j v
  rw [signed_apply, signed_apply, positive_right, ← commute, positive_right]

theorem signed_on_positive (j : ℕ) (v : x.H.E) (hv : signedLateProjection B true j v = v) :
    signed P j v = P.operator j v := by
  have hneg : signedLateProjection B false j v = 0 := by
    rw [← hv]
    exact DFunLike.congr_fun (signed_apart (B := B) (j := j)) v
  rw [signed_apply]
  change P.operator j (signedLateProjection B true j v) +
    mate (P.operator j (signedLateProjection B true j (mate v))) = _
  have cut : signedLateProjection B true j (mate v) = mate (signedLateProjection B false j v) :=
    (mate_negative B j v).symm
  rw [hv, cut, hneg, map_zero, map_zero, map_zero, add_zero]

theorem signed_mate (j : ℕ) (v : x.H.E) : signed P j (mate v) = mate (signed P j v) := by
  rw [signed_apply, signed_apply, map_add,
    show mate (mate v) = v from x.θ.boundary.symmetry.involutive v,
    show mate (mate (positive P j (mate v))) = positive P j (mate v) from
      x.θ.boundary.symmetry.involutive _, add_comm]

/-- The reflected output must be orthogonal to the original positive
output, as supplied by the signed physical placement. -/
def OutputApart : Prop := ∀ j u v, ⟪positive P j u, mate (positive P j v)⟫_ℂ = 0

theorem signed_norm_le (apart : OutputApart P) (j : ℕ) (v : x.H.E) :
    ‖signed P j v‖ ≤ ‖lateProjection B.clock j v‖ := by
  let a := signedLateProjection B true j v
  let b := signedLateProjection B false j v
  have right : signedLateProjection B true j (mate v) = mate b := (mate_negative B j v).symm
  have ha : ‖positive P j v‖ ≤ ‖a‖ := P.contract j a
    (DFunLike.congr_fun (signedLateProjection_project B true j).2 v)
  have norm_mate (u : x.H.E) : ‖mate u‖ = ‖u‖ := mate_norm u
  have hb : ‖mate (positive P j (mate v))‖ ≤ ‖b‖ := by
    rw [norm_mate]
    change ‖P.operator j (signedLateProjection B true j (mate v))‖ ≤ ‖b‖
    refine (P.contract j _ (DFunLike.congr_fun (signedLateProjection_project B true j).2 (mate v))).trans ?_
    exact ((congrArg norm right).trans (norm_mate b)).le
  have hab : ⟪a, b⟫_ℂ = 0 := by
    change ⟪signedLateProjection B true j v, b⟫_ℂ = 0
    rw [← (signedLateProjection B true j).adjoint_inner_right,
      (signedLateProjection_project B true j).1.adjoint_eq]
    change ⟪v, (signedLateProjection B true j * signedLateProjection B false j) v⟫_ℂ = 0
    rw [signed_apart' (B := B) (j := j), zero_apply, inner_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have ho : ‖positive P j v + mate (positive P j (mate v))‖ ^ 2 =
      ‖positive P j v‖ ^ 2 + ‖mate (positive P j (mate v))‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (apart j v (mate v))
  have hi : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b hab
  have full : lateProjection B.clock j v = a + b := DFunLike.congr_fun (lateProjection_halfSum B j) v
  rw [signed_apply, ho, full, hi]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (pow_le_pow_left₀ (norm_nonneg _) hb 2)

theorem signed_contract (apart : OutputApart P) (j : ℕ) : ‖signed P j‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have project : IsStarProjection (lateProjection B.clock j) :=
    ⟨(lateProjection_project B.clock j).2, (lateProjection_project B.clock j).1⟩
  exact (signed_norm_le P apart j v).trans (by
    simpa only [one_mul] using (lateProjection B.clock j).le_of_opNorm_le project.norm_le v)

theorem signed_mem (mateClosed : ∀ j, MapsTo mate (space copies 0 j : Set x.H.E) (space copies 0 j))
    (j : ℕ) (v : x.H.E) : signed P j v ∈ space copies 0 j := by
  rw [signed_apply]
  exact (space copies 0 j).add_mem (positive_mem P j v) (mateClosed j (positive_mem P j (mate v)))

/-- The signed read now supplies the exact `AdmittedRead` used by the
defect and clock column constructors. -/
def admittedRead {S : PhysicalSources x} {E : FactorInputs S}
    {apart : PhysicalAdmittedDepths.Apart copies} {transport : PhysicalAdmittedDepths.Transport copies}
    (source : E.source = mixedLevels copies S apart transport) (outputApart : OutputApart P) :
    PhysicalSecondColumns.AdmittedRead (lateProjection B.clock)
      (admittedEnclosure copies S apart transport source) where
  column := signed P
  supported := signed_supported P
  contraction := signed_contract P outputApart
  read := by
    apply signed_mem P
    intro j v hv
    apply (PhysicalAdmittedDepths.level_fixed_iff copies 0 j (mate v)).mp
    have h := (E.sourceActions.mate 0 (j, true) v).1
    rw [source] at h
    change PhysicalAdmittedDepths.level copies 0 j (mate v) =
      mate (PhysicalAdmittedDepths.level copies 0 j v) at h
    rw [h, (PhysicalAdmittedDepths.level_fixed_iff copies 0 j v).mpr hv]

end QG.Scalar.Microscopic.PhysicalAdmittedRead
