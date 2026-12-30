import QG.Scalar.Laboratory.Dials.LabCircleOpening
import QG.Scalar.Laboratory.Dials.LabCircleReachedBranch
import QG.Scalar.Laboratory.Controls.LabComparedDial
import QG.Scalar.Laboratory.Controls.LabOpeningColumnNorm

/-! The actual Compared opening on a dated translated lab packet. -/

noncomputable section

open Set ContinuousLinearMap

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step Frequency Pilot Dials Opening Compared Letter Flag)

open private occupiedClock_injective from QG.Scalar.Laboratory.Dials.DialOrdinaryColumns

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {dates : List (ℝ × ℝ)}
  {L : Pilot ι} {W : Dials A L} {o : Opening A} {n r m : ℕ} {tag : ℤ} {t : ℝ}

omit [Fintype ι] in
/-- Every retained row of the original comparator is a contraction. -/
theorem labCompared_row_norm_le (E : Compared D o W n S tag t) (l : ScalarModel.Lab.Letter) (f : Flag) :
    ‖E.row l f‖ ≤ 1 := by
  apply (opNorm_le_iff zero_le_one).mpr
  intro v
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← labCompared_opening_norm_sq E l v]
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖E.row l i v‖) (Finset.mem_univ f)

/-- Compare the actual retained row on the incoming compressed clock
packet with the pulse lifted from the actual reached branch. Both
defects are against the stock of the same bank and on the original
opening date. No invariance of the finite stock under the row is needed. -/
theorem labCompared_liftPacket_opening_le {C : Circle D S ε y g dates}
    (P : Trajectory C) (hS : 0 < S) (ht : t ∈ Icc (-S) (4*S))
    (E : Compared D o W n S tag t) (l : ScalarModel.Lab.Letter) (f : Flag)
    {v : ℝ → x.H.E} (hv : Continuous v)
    (a : Shear c) (X : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary X b)
    (F : Canonical.Spares.Frame D m) (B : DialBank x r) (s : Preset)
    (hB : Canonical.Spares.disjointClock F B) (hw : 0 < C.weight r)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (hColumn : ∀ k z, B.V s k z =
      labUncompressedColumn (T.V 0) (fun k => T.V (occupiedClock (s,k) false)) k (B.Q z)) :
    let R := E.row l f
    let v' := fun θ => (P.U θ t).symm (R (P.U θ t (v θ)))
    let h := labCircleProfileLp P hS hv ⟨t, ht⟩
    let h' := labCircleProfileLp P hS (labCircle_reachedBranch_continuous P t R hv) ⟨t, ht⟩
    ‖R (liftPacket B C s t (fun θ => P.U θ t (v θ))) -
      liftPacket B C s t (fun θ => P.U θ t (v' θ))‖ ≤
      (4 / C.weight r) * (‖h - B.Q.compLp h‖ + ‖h' - B.Q.compLp h'‖) := by
  let R := E.row l f
  let V (k : Frequency r) := T.V (occupiedClock (s,k) false)
  have hV : OrthogonalFamily ℂ (fun _ => T.rem.E) V := by
    intro i k hik
    apply T.orthogonal
    exact fun h => hik (congrArg Prod.snd (occupiedClock_injective false h))
  have hR (k : Frequency r) : Commute R (labUncompressedColumn (T.V 0) V k) :=
    ((dialCompared_row_commutes E a X b hx F B hB T hL l f).2 0 (occupiedClock (s,k) false)).symm
  have hOpen (θ : ℝ) : P.U θ t ((P.U θ t).symm (R (P.U θ t (v θ)))) =
      R (P.U θ t (v θ)) := (P.U θ t).apply_symm_apply _
  have he := labCircleLiftPacket_opening_le P hS ⟨t,ht⟩ hv
    (labCircle_reachedBranch_continuous P t R hv) R hOpen B s hw (T.V 0) V hV hR hColumn
  dsimp only at he ⊢
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  exact mul_le_of_le_one_left (norm_nonneg _) (labCompared_row_norm_le E l f)

end QG.Scalar.Laboratory
