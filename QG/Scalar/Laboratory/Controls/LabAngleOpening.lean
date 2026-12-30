import QG.Scalar.Laboratory.Controls.LabFlaggedOpening
import QG.Scalar.Laboratory.Controls.LabPilotAlgebra

/-! The actual physical and ordinary opening rows share the original
smooth angle and the same four input rails. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition

open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators
open private boundedAdd from QG.Spectral.Continuous

variable {H K : Hilbert}

/-- The accepted and rejected symbols exhaust the original meter. -/
theorem labOpeningAngle_complete (M : Spectral H Values) (n : ℕ) (S : ℝ)
    (tag : ℤ) (t : ℝ) :
    let P := M.bounded (labOpeningAngleSin n S tag t)
    let Q := M.bounded (labOpeningAngleCos n S tag t)
    P.adjoint * P + Q.adjoint * Q = 1 := by
  let f := labOpeningAngleSin n S tag t
  let g := labOpeningAngleCos n S tag t
  have hf := labOpeningAngle_trig_boundedBorel n S tag t Real.sin Real.continuous_sin Real.abs_sin_le_one
  have hg := labOpeningAngle_trig_boundedBorel n S tag t Real.cos Real.continuous_cos Real.abs_cos_le_one
  change IsBoundedBorel f at hf
  change IsBoundedBorel g at hg
  have hf' : star f = f := by
    funext y
    exact Complex.conj_ofReal (Real.sin (labOpeningAngle n S tag t y))
  have hg' : star g = g := by
    funext y
    exact Complex.conj_ofReal (Real.cos (labOpeningAngle n S tag t y))
  change (M.bounded f).adjoint * M.bounded f + (M.bounded g).adjoint * M.bounded g = _
  have heF := boundedAdj M hf
  have heG := boundedAdj M hg
  rw [heF, heG, hf', hg']
  apply ContinuousLinearMap.ext
  intro v
  change M.bounded f (M.bounded f v) + M.bounded g (M.bounded g v) = v
  rw [boundedMul M hf hf, boundedMul M hg hg]
  have hone : f * f + g * g = 1 := by
    funext y
    simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply, f, g, labOpeningAngleSin, labOpeningAngleCos]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq (labOpeningAngle n S tag t y)] :
      Real.sin (labOpeningAngle n S tag t y) * Real.sin (labOpeningAngle n S tag t y) +
      Real.cos (labOpeningAngle n S tag t y) * Real.cos (labOpeningAngle n S tag t y) = 1)
  rw [← boundedAdd M (bbMul hf hf) (bbMul hg hg),
    hone, boundedOne]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {L : Pilot ι}

/-- The completed physical operation on the same stock for all input
letters and both outcome types at the selected date. -/
def labAngleOpening (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (hSpare : Disjoint (range L) (range (Function.uncurry I)))
    (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) : Opening A :=
  let h := labOpeningAngle_symbols_mem_pilotAxes W n S tag t
  labFlaggedOpening J I hI (range L) hSpare σ _ _ h.1 h.2
    (labOpeningAngle_complete W.joint n S tag t)

/-- The ordinary comparison uses its own supplied marginal laws and
the same angle decision as the actual physical opening. -/
def labAngleCompared (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (hSpare : Disjoint (range L) (range (Function.uncurry I)))
    (σ : State x.H) {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ)
    (M : Spectral x.H Values)
    (hM : ∀ i U, MeasurableSet U →
      M.P {y | y i ∈ U} = (w.freeΦ (A.q (L i))).P U) :
    Compared D (labAngleOpening J W I hI hSpare σ n S tag t) W n S tag t where
  α := labOpeningAngle n S tag t
  decides := labOpeningAngle_decides W hn S tag t _ rfl rfl
  meter := M
  axes := hM
  write := labPressedWriter D.toColumns I hI
  doubles := labPressedWriter_apply D.toColumns I hI

omit [Fintype ι] in
/-- Vary the stock and opening date while retaining both original
meters, the rails, and the same ordinary columns. -/
theorem labAngleCompared_row_continuous (J : Split x.H (Register Flag) K)
    (W : Dials A L) (I : Rails ι) (hI : live I)
    (hSpare : Disjoint (range L) (range (Function.uncurry I)))
    (σ : ℝ → State x.H) {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ)
    (M : Spectral x.H Values) (hM : ∀ i U, MeasurableSet U →
      M.P {y | y i ∈ U} = (w.freeΦ (A.q (L i))).P U)
    (l : ScalarModel.Lab.Letter) (f : Flag) :
    Continuous (fun t => (labAngleCompared (D := D) J W I hI hSpare
      (σ t) hn S tag t M hM).row l f) := by
  have hEq (t : ℝ) :
      (labAngleCompared (D := D) J W I hI hSpare (σ t) hn S tag t M hM).row l f =
        labOpeningAngleRow M (labPressedWriter D.toColumns I hI) n S tag t l f :=
    (labOpeningAngleRow_eq_compared _ rfl l f).symm
  simp_rw [hEq]
  exact labOpeningAngleRow_continuous M _ hn S tag l f


omit [Fintype ι] in
theorem labAngleOpening_branch (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (hSpare : Disjoint (range L) (range (Function.uncurry I)))
    (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ)
    (l : ScalarModel.Lab.Letter) (f : Flag) :
    branch (labAngleOpening J W I hI hSpare σ n S tag t) l f =
      labOpeningAngleRow W.joint (labPressedWriter A.toColumns I hI) n S tag t l f := by
  cases f <;> rfl

omit [Fintype ι] in
/-- The native retained rows vary in operator norm with the date on
the same physical meter and parity writer. -/
theorem labAngleOpening_branch_continuous (J : Split x.H (Register Flag) K)
    (W : Dials A L) (I : Rails ι) (hI : live I)
    (hSpare : Disjoint (range L) (range (Function.uncurry I))) (σ : ℝ → State x.H)
    {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (l : ScalarModel.Lab.Letter) (f : Flag) :
    Continuous (fun t => branch (labAngleOpening J W I hI hSpare (σ t) n S tag t) l f) := by
  simp_rw [labAngleOpening_branch]
  exact labOpeningAngleRow_continuous W.joint _ hn S tag l f

end QG.Scalar.Laboratory
