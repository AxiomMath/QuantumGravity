import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalLevels
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution
import QG.Canonical.BlackHoles.EmissionCovariance

/-! Support, covariance and separation of the full physical late heads. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedLate

open MovingPhysicalLevels (Heads HeadVacancyOrthogonal)
open MovingCompatibility (NoScalarVacancyWaves inner_eq_zero_of_noScalarVacancy)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private below from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion
open private zero_wave from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedSource
open private mass_pos energyProjection_of_shell freeTotal_eq_mass_mul
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} (B : Canonical.BH.System w f J F)
  {b : Radius} {p : Body.Calibration b} {n : ℕ} {G : FixedCompression.Inputs p x n}

local notation "Q" => QG.Scalar.Microscopic.lateProjection B.clock

/-- The full right-leg late cut, pulled back through placement alone. -/
def source (j : ℕ) (u : (B.clock.H j).E) : x.H.E :=
  f.placement.symm (B.clock.put j
    ((B.clock.join j).right.pull (B.clock.line.X.P {z | 3 * Δ B.clock.s j < |z|}) u))

/-- Support in the original Fock coordinates before applying inverse binding. -/
structure PhysicalSupport (G : FixedCompression.Inputs p x n)
    (lo hi scale : ℝ) (v : x.H.E) : Prop where
  fixed : G.fixed v = 0
  noScalar : NoScalarVacancyWaves x v
  number : ∀ m < 3, x.F.wave m v =ᵐ[volume] 0
  energy : BodyPlacement.Supported x v
    (fun _ k _ => lo * scale ≤ Body.energy c k ∧ Body.energy c k ≤ hi * scale)

/-- Physical support is supplied only above the floor and on the full
two-sided late cut. The same normalized energy bounds apply to every block. -/
def SourceSupport (G : FixedCompression.Inputs p x n) (lo hi : ℝ) : Prop :=
  ∀ j ≥ B.clock.s.floor, ∀ u : (B.clock.H j).E,
    PhysicalSupport G lo hi (r j) (source B j u)

private theorem inner_zero_of_sum {ι : Type*} {a : ι → x.H.E} {u v : x.H.E}
    (ha : HasSum a u) (h : ∀ i, ⟪a i, v⟫_ℂ = 0) : ⟪u, v⟫_ℂ = 0 := by
  apply inner_eq_zero_symm.mp
  refine ((ha.mapL (innerSL ℂ v)).congr_fun fun i => ?_).unique
    (hasSum_zero : HasSum (fun _ : ι => (0 : ℂ)) 0)
  exact (inner_eq_zero_symm.mp (h i)).symm

/-- The original chain assembly acts trivially outside the fixed space
and the scalar vacancy sectors. -/
theorem binding_of_support (A : BindingChainAssembly.Inputs G)
    (hf : f.binding = BindingChainAssembly.unitary A) {v : x.H.E}
    (hFixed : G.fixed v = 0) (hScalar : NoScalarVacancyWaves x v) :
    f.binding v = v := by
  have hFirst (d m : ℕ) : A.first.level d m v = 0 := by
    cases d with
    | zero =>
      have h := DFunLike.congr_fun (below A.first G.fixed (BindingChainAssembly.first_head_sum A) m) v
      change A.first.level 0 m (G.fixed v) = A.first.level 0 m v at h
      simpa only [hFixed, map_zero] using h.symm
    | succ d =>
      apply apply_eq_zero_of_inner (A.first.projection (d + 1) m).1
      intro u
      obtain ⟨a, ha, hread⟩ := A.firstCopies m d _ ⟨u, rfl⟩
      exact inner_zero_of_sum ha fun i => inner_eq_zero_of_noScalarVacancy _ (hread i) hScalar
  have hAssigned (d : ℕ) (z : ℕ × ℕ) : A.assigned.level d z v = 0 := by
    rcases z with ⟨m, i⟩
    apply apply_eq_zero_of_inner (A.assigned.projection d (m, i)).1
    intro u
    obtain ⟨a, ha, hread⟩ := A.assignedCopies m i d _ ⟨u, rfl⟩
    exact inner_zero_of_sum ha fun k => inner_eq_zero_of_noScalarVacancy _ (hread k) hScalar
  rw [hf]
  have h := (BindingCompletion.completion (BindingChainAssembly.completionData A)).2.2 v
  change BindingChainAssembly.unitary A v =
    BindingChainAssembly.unitary A (G.fixed v) +
      A.assigned.shift (A.first.shift.toContinuousLinearMap.adjoint v) at h
  rw [hFixed, map_zero, A.first.adjoint_identityOutside v hFirst,
    A.assigned.shift_identityOutside v hAssigned, zero_add] at h
  exact h

variable (A : BindingChainAssembly.Inputs G)
  (hf : f.binding = BindingChainAssembly.unitary A)
  {lo hi : ℝ} (hSource : SourceSupport B G lo hi)

include A hf hSource in
private theorem late_support (j : ℕ) (v : x.H.E) : PhysicalSupport G lo hi (r j) (Q j v) := by
  rw [QG.Scalar.Microscopic.lateProjection_apply, LateRanges.lateBlock]
  by_cases hj : B.clock.s.floor ≤ j
  · rw [ite_eq_left hj]
    let u := (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v))
    have h := hSource j hj u
    change PhysicalSupport G lo hi (r j) (f.binding.symm (source B j u))
    rw [f.binding.symm_apply_eq.mpr (binding_of_support A hf h.fixed h.noScalar).symm]
    exact h
  · rw [ite_eq_right hj]
    refine ⟨map_zero _, ?_, fun m _ => zero_wave x m, ?_⟩
    · intro m _
      filter_upwards [zero_wave x m] with k hk
      exact congrFun hk _
    · intro m
      filter_upwards [zero_wave x m] with k hk σ hσ
      exact (hσ (congrFun hk σ)).elim

include A hf hSource in
/-- Every full late head is fixed by binding and killed by the fixed projection. -/
theorem binding_fixed (j : ℕ) (v : x.H.E) :
    f.binding (Q j v) = Q j v ∧ G.fixed (Q j v) = 0 := by
  have h := late_support B A hf hSource j v
  exact ⟨binding_of_support A hf h.fixed h.noScalar, h.fixed⟩

include A hf hSource in
/-- The full late ranges are orthogonal to all dyads and depths of the
late-defect vacancy bank. -/
theorem vacancy_orthogonal :
    HeadVacancyOrthogonal p .late (MovingVacancyGeometry.defectReference p) Q := by
  rintro i j d v u ⟨a, rfl⟩ hu
  exact inner_eq_zero_symm.mp
    (inner_eq_zero_of_noScalarVacancy _ hu (late_support B A hf hSource i a).noScalar)

/-- A uniform normalized shell band gives the ordinary Fock spectral band. -/
def headBand (hlo : 0 < lo) (hhi : lo ≤ hi) :
    MovingShiftGraph.HeadBand x (fun j v => Q j v) r where
  lower := lo
  upper := hi
  lower_pos := hlo
  lower_le_upper := hhi
  fixes j v := by
    apply energyProjection_of_shell x measurableSet_Icc
    intro m
    filter_upwards [(late_support B A hf hSource j v).energy m] with k hk σ hσ
    obtain ⟨hL, hU⟩ := hk σ hσ
    rw [freeTotal_eq_mass_mul]
    change (c.mass * lo) * r j ≤ c.mass * Body.energy c k ∧
      c.mass * Body.energy c k ≤ (c.mass * hi) * r j
    rw [mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hL mass_pos.le, mul_le_mul_of_nonneg_left hU mass_pos.le⟩

/-- Mate covariance on the whole two-sided projection follows from the
physical clock resolution, independently of the three other action laws. -/
theorem covariance
    (hMomentum : ∀ j, BindingRanges.MomentumMap (x := x) (Q j))
    (hSign : ∀ j v, Q j (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (Q j v))
    (hRotation : ∀ j (L : Lorentz), L.L (1, 0) = (1, 0) →
      ∀ v, Q j (x.F.boost L v) = x.F.boost L (Q j v))
    (j : ℕ) : EmissionCovariance.Data (x := x) (Q j) :=
  ⟨hMomentum j, hSign j, QG.Scalar.Microscopic.PhysicalClockResolution.late_commutes_mate B j, hRotation j⟩

private theorem range_invariant (P : Op x.H) {T : x.H.E → x.H.E}
    (h : Function.Commute P T) : MapsTo T (P.range : Set x.H.E) P.range := by
  rintro _ ⟨v, rfl⟩
  exact ⟨T v, h v⟩

include A hf hSource in
/-- The actual late projections give the full physical heads, with recoil
from closed-ball support on placement and all four actions on each range. -/
theorem heads
    (hMomentum : ∀ j, BindingRanges.MomentumMap (x := x) (Q j))
    (hSign : ∀ j v, Q j (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (Q j v))
    (hRotation : ∀ j (L : Lorentz), L.L (1, 0) = (1, 0) →
      ∀ v, Q j (x.F.boost L v) = x.F.boost L (Q j v))
    (hPut : ∀ j ≥ B.clock.s.floor, ∀ u : (B.clock.H j).E,
    RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) (B.clock.put j u) = B.clock.put j u) :
    Heads x Q where
  project := QG.Scalar.Microscopic.lateProjection_project B.clock
  apart := QG.Scalar.Microscopic.lateProjection_apart B.clock
  positiveNumber := by
    rintro j _ ⟨v, rfl⟩
    exact (BindingFixedSource.mem_source_iff _ _).mpr (late_support B A hf hSource j v).number
  recoil := by
    rintro j ⟨_, v, rfl⟩
    change RowMomentum.cut x (Metric.ball 0 (MovingVacancyGeometry.recoilRadius j))
      (Q j v) = Q j v
    rw [QG.Scalar.Microscopic.lateProjection_apply]
    exact MovingCompatibility.lateBlock_recoil B.clock j (hPut j) v
  momentum j U hU := by
    let V := (fun q : Space3 => (c.length / c.hbar) • q) ⁻¹' U
    have hV : MeasurableSet V := ((measurable_const (a := c.length / c.hbar)).smul measurable_id) hU
    apply range_invariant (Q j)
    intro v
    exact DFunLike.congr_fun (hMomentum j V hV).eq v
  sign j := range_invariant (Q j) (hSign j)
  mate j := range_invariant (Q j) (QG.Scalar.Microscopic.PhysicalClockResolution.late_commutes_mate B j)
  rotation j L hL := range_invariant (Q j) (hRotation j L hL)

end QG.Scalar.Binding.OccupiedLate
