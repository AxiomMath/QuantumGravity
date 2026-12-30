import QG.Scalar.Integration.Placement.RegisteredCountRows
import QG.Scalar.Integration.Emission.RegisteredAdmittedCount
import QG.Scalar.Integration.Placement.RegisteredOccupiedProtection

/-! Count exclusion for the original mixed bank, the full radial
banks and the two-column clock. The uniform count of the late
isometry is tested only on its actual range. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.ExcessCount

open ScalarModel ScalarModel.BH
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  factorUnitary factorUnitary_fixes_complement)
open QG.Scalar.Microscopic.PhysicalClockFactor (Inputs Q unitary)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open RegisteredEmission (PhysicalTuples countCost)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {m : ℕ} {K : ℝ} {v : x.H.E}

/-- On a single dyad both cutoffs are on the same vector. -/
theorem band {a B t : ℝ} {l j : ℕ} (hv : ExcessCount x m K v)
    (ha : 0 < a) (hB : 0 ≤ B) (hK : B / a ^ m ≤ K) (hl : l ≤ m)
    {u : x.H.E} (hE : x.F.energy.P (Icc (a * r j) t) u = u)
    (hN : x.F.number.P (Iic (B * r j ^ l)) u = u) :
    ⟪u, v⟫_ℂ = 0 := by
  let U : Set Four := Prod.fst ⁻¹' Icc (a * r j) t
  rw [x.F.totalEnergy _ measurableSet_Icc] at hE
  apply Fields.inner_eq_zero_of_wave_disjoint
  intro n
  filter_upwards [x.F.particles U (measurable_fst measurableSet_Icc) n u,
    x.F.count (Iic (B * r j ^ l)) measurableSet_Iic n u, hv n] with k he hn hk σ hu
  rw [show x.F.charge.P U u = u from hE] at he
  rw [hN] at hn
  have he' : freeTotal c.hbar k ∈ U := by
    by_contra h
    rw [ite_eq_right h] at he
    exact hu (congrFun he σ)
  have hn' : (n : ℝ) ∈ Iic (B * r j ^ l) := by
    by_contra h
    rw [ite_eq_right h] at hn
    exact hu (congrFun hn σ)
  exact not_ne_iff.mp fun h => (hk σ h).not_ge (price ha hB hK (r_one_le j) he'.1 hl hn')

variable {S : PhysicalSources x} {E : FactorInputs S}

theorem radial (hv : ExcessCount x m K v) (hK : 6 ≤ K) (S : PhysicalSources x)
    (side : Bool) (d j : ℕ) : (physicalLevels S side).level d j v = 0 := by
  apply apply_eq_zero_of_inner ((physicalLevels S side).projection d j).1
  exact fun w => QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _
    (physicalLevel_reads S side d j w) (hv.noVacancy hK)

theorem emission {C R : ℝ} {N : ℕ} (hv : ExcessCount x m K v)
    (hm : 4 ≤ m) (h6 : 6 ≤ K) (hK : countCost C / (c.mass / 10) ^ m ≤ K)
    (Y : AdmittedEnclosure E) (tuples : PhysicalTuples x C N Y.generators)
    (h : RegisteredEmission.AllDepths C R N) : factorUnitary E v = v := by
  refine (factorUnitary_fixes_complement E v ?_ (fun d j => hv.radial h6 S true d j)).1
  rintro d ⟨j, side⟩
  cases side
  · rw [E.defectLevel]
    exact hv.radial h6 S false d j
  · apply apply_eq_zero_of_inner (E.source.projection d (j, true)).1
    intro w
    have hE := h Y tuples d j w
    rw [show c.mass * r j / 10 = c.mass / 10 * r j by ring] at hE
    refine hv.band (div_pos mass_pos (by norm_num)) (by unfold countCost; positivity) hK hm hE ?_
    let T := x.F.number.P (Iic (countCost C * r j ^ 4)) - 1
    have hz : T (E.source.level d (j, true) w) = 0 :=
      RegisteredEmission.admitted_level_zero Y d j (fun _ hu => sub_eq_zero.mpr (tuples.count hu)) w
    exact sub_eq_zero.mp hz

theorem clock {f : Factors x} (hv : ExcessCount x m K v)
    (h6 : 6 ≤ K) (A : Inputs E f) (hQ : ∀ j, Q A j v = 0) : unitary A v = v := by
  refine (QG.Scalar.Microscopic.PhysicalClockFactor.fixes_complement A v ?_).1
  intro j
  refine ⟨hQ j, ?_⟩
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right, inner_zero_right, QG.Scalar.Microscopic.PhysicalClockFactor.image_apply,
    ← A.targetHead j w, ← adjoint_inner_right,
    ((physicalLevels S true).projection 0 j).1.adjoint_eq, hv.radial h6 S, inner_zero_right]

end QG.Scalar.Integration.ExcessCount
