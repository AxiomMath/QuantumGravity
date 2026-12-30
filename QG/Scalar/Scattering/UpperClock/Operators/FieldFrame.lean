import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFramePhase
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFrameCell
import QG.Scalar.Scattering.Transport.FieldCellPartition
import QG.Scalar.Scattering.Transport.FieldReserveData
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellReserve
import QG.Scalar.Scattering.UpperClock.Operators.UpperClockAssembly

/-! The finite rank frame acts on the free cell of each modulated
input. The source and its annular image decay separately. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay UpperClock
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private numberAt_zero_of_other_occupation from QG.Scalar.Scattering.UpperClock.Operators.UpperCellReserve

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
  {k : ℕ} {ϑ : LogMass.Cutoff}

theorem fieldFrame_limit (A : CellFrame.FibreFrame c M)
    (Q : Op x.H) (hQ : CellFrame.IsProjection Q) (hp : A.projects x Q)
    (j : ℕ) (hc : Commute Q (cellProjection x M j)) (e : FieldEnergy c k)
    (v : x.H.E) (out : Bool) :
    Tendsto (fun t => Q (cellProjection x M j (e.family x v t))) (times out) (𝓝 0) := by
  let : (times out).IsCountablyGenerated := by unfold times; split <;> infer_instance
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  have ht' := ht.mono_right (times_le_cocompact out)
  refine (fieldFrameCell x A Q hQ hp j hc e v ht' (fieldFramePhase x e v ht')).congr fun r => ?_
  exact DFunLike.congr_fun hc.eq.symm (e.family x v (t r))

private theorem fieldFrame_reference (F : CellFrame.Data x M X) (e : FieldEnergy c k)
    (v : x.H.E) (t : ℝ) : F.Pb (e.family x v t) = 0 := by
  have hN : IsSelfAdjoint (CellFrame.numberAt x 2) := x.F.number.symm _ (measurableSet_singleton _)
  have h := congrArg star F.pairCount
  rw [star_mul, F.pairProjection.1.star_eq, hN.star_eq] at h
  have h₂ := numberAt_zero_of_other_occupation x (e.two.trans_lt e.split).ne
    (v := e.family x v t) (fun _ hl => e.other x v t hl)
  rw [← h, mul_apply_eq_comp, h₂, map_zero]

/-- The frame and reserve summands of the protected projection both
vanish on positive split shells with two or more blocks. -/
theorem fieldProtected (V : CellReserve.Data x M ϑ) (F : CellFrame.Data x M X)
    (j : ℕ) (e : FieldEnergy c k) (v : x.H.E) (out : Bool) :
    Tendsto (fun t => protectedSpace V F j (e.family x v t)) (times out) (𝓝 0) := by
  have hc := (F.cells j).2.1
  have ha := fieldFrame_limit F.activeFrame F.Pa F.activeProjection F.activeFibres j hc e v out
  have hr := (fieldReserveData V j e v).mono_left (times_le_cocompact out)
  have h := ha.add hr
  rw [zero_add] at h
  refine h.congr fun t => ?_
  rw [protectedSpace, add_apply, mul_apply_eq_comp, add_apply, fieldFrame_reference, add_zero]
  exact congrArg (· + _) (DFunLike.congr_fun hc.eq (e.family x v t))

/-- The identity on the low complement and the two vanishing
projections on each free cell give the actual frame exchange. -/
theorem fieldFrame_swap (F : CellFrame.Data x M X) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp F.swap) := by
  apply fieldAction_of_cells x M
  · rw [show unitaryOp F.swap * x.F.energy.P (Iio (c.mass * M.B)) =
        x.F.energy.P (Iio (c.mass * M.B)) from ContinuousLinearMap.ext (frame_swap_fixes_below F)]
    exact fieldFamilies_energy x measurableSet_Iio out
  intro j
  let P := cellProjection x M j
  apply FieldAction.families
  intro k e v
  have hP : FieldAction out (fieldFamilies x) (fieldFamilies x) P :=
    fieldFamilies_energy x (cellEvent_measurable c M j) out
  apply fieldClose_of_sub (hP _ (e.mem x v))
  have hq := fieldFrame_limit F.sourceFrame F.Qa F.sourceProjection F.sourceFibres j
    (F.cells j).1 e v out
  have ha := fieldFrame_limit F.activeFrame F.Pa F.activeProjection F.activeFibres j
    (F.cells j).2.1 e v out
  have h := ((((F.Jw.continuous.tendsto 0).comp hq).add
    ((F.Jw.adjoint.continuous.tendsto 0).comp ha)).sub hq).sub ha
  simp only [map_zero, zero_add, sub_zero] at h
  refine h.congr fun t => ?_
  change F.Jw (F.Qa (P _)) + F.Jw.adjoint (F.Pa (P _)) - F.Qa (P _) - F.Pa (P _) =
    F.swap (P (e.family x v t)) - P (e.family x v t)
  rw [F.swap_apply]
  abel

end QG.Scalar.Scattering
