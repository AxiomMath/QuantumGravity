import QG.Scalar.Integration.Registered
import QG.Spectral.Weights

/-! Volume V, Graph orders and The last two maps. The inverse energy estimate is assembled
from the original input summands and their distinct routes through the late inverse
factors. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Recognition QG.Spectral QG.Witness

variable {H : Hilbert} {A : Spectrum H}

/-- An estimate between maximal shifted power graphs on the specified
input set. Its constant is uniform over that entire set. -/
def PowerOrderOn (A : Spectrum H) (V : H.E → H.E) (D : Set H.E) (p q : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ v ∈ D, ∀ w, Graph (A.power p) v w → A.graphBound q (V v) (C * ‖w‖)

private theorem graphBound_apply {V : H.E → H.E} {D : Set H.E} {p q C M : ℝ}
    (hC : 0 ≤ C) (h : ∀ v ∈ D, ∀ w, Graph (A.power p) v w → A.graphBound q (V v) (C * ‖w‖))
    {v : H.E} (hv : v ∈ D) (hg : A.graphBound p v M) :
    A.graphBound q (V v) (C * M) := by
  obtain ⟨w, hw, hn⟩ := hg
  obtain ⟨z, hz, hb⟩ := h v hv w hw
  exact ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_left hn hC)⟩

private theorem graphBound_lower (hA : A.nonnegative) {p q M : ℝ}
    (hq : q ≤ p) {v : H.E} (hg : A.graphBound p v M) : A.graphBound q v M := by
  obtain ⟨w, hw, hn⟩ := hg
  obtain ⟨z, hz, hb⟩ := powerMono hA hq hw
  exact ⟨z, hz, hb.trans hn⟩

/-- The original input has a finite decomposition on the full power
graph. This condition also allows checked marked subspaces inside an
energy band when energy alone does not distinguish all the routes. -/
structure InitialPowerPartition (A : Spectrum H) (I : Type) [Fintype I] where
  piece : I → Op H
  complete : ∀ v, ∑ i, piece i v = v
  bounded : ∀ p, 0 ≤ p → ∃ C ≥ (0 : ℝ), ∀ i v w,
    Graph (A.power p) v w → A.graphBound p (piece i v) (C * ‖w‖)

namespace InitialPowerPartition

variable {I : Type} [Fintype I]

/-- Spectral projections of the initial energy give graph-bounded
pieces with constant one. The sum must account for the full input. -/
def spectral (A : Spectrum H) (D : I → Set ℝ) (hD : ∀ i, MeasurableSet (D i))
    (h : ∀ v, ∑ i, A.P (D i) v = v) : InitialPowerPartition A I where
  piece i := A.P (D i)
  complete := h
  bounded p _ := by
    refine ⟨1, zero_le_one, fun i v w hw => ⟨A.P (D i) w, projectionGraph (hD i) (powerMeas p) hw, ?_⟩⟩
    have hP : ‖A.P (D i)‖ ≤ 1 := by
      rw [← boundedInd A (hD i)]
      exact boundedNorm A (indBB (hD i)) zero_le_one fun e => by
        by_cases he : e ∈ D i <;> simp [ind, he]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hP (norm_nonneg _))

/-- Sum the output graphs by linearity. The same input exponent applies
to each initial summand and the resulting estimate is on all inputs. -/
theorem assemble (P : InitialPowerPartition A I) (U : Unitary H H)
    {p q : ℝ} (hp : 0 ≤ p)
    (h : ∀ i, PowerOrderOn A U (Set.range (P.piece i)) p q) :
    PowerOrderOn A U Set.univ p q := by
  obtain ⟨M, hM, hP⟩ := P.bounded p hp
  choose C hC hU using h
  refine ⟨∑ i, C i * M, Finset.sum_nonneg fun i _ => mul_nonneg (hC i) hM, ?_⟩
  intro v _ w hw
  have hi (i : I) : A.graphBound q (U (P.piece i v)) (C i * (M * ‖w‖)) :=
    graphBound_apply (hC i) (hU i) ⟨v, rfl⟩ (hP i v w hw)
  choose z hz hnorm using hi
  have hg := graphSum Finset.univ (fun _ : I => (1 : ℂ)) hz
  simp only [one_smul, ← map_sum, P.complete] at hg
  refine ⟨∑ i, z i, hg, (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (hnorm i).trans_eq (mul_assoc _ _ _).symm

end InitialPowerPartition

/-- The four classes of input for the late inverse product. -/
inductive LateInverseRoute
  | bindingRise
  | occupiedRise
  | emissionStrip
  | complement
  deriving DecidableEq

instance : Fintype LateInverseRoute where
  elems := {.bindingRise, .occupiedRise, .emissionStrip, .complement}
  complete i := by cases i <;> simp

/-- Shifted input order for an output order q in the inverse late maps. -/
abbrev lateInverseOrder (q : ℝ) : ℝ := 5 * q / 3

/-- U, R, X and Y are applied in that order. The first two raised
classes enter the fixed projections after U and X, respectively.
The ordinary strip class has the full input weight all the way to Y.
The complement also includes the unused inputs and shift copies. -/
structure LateInverseRouting (A : Spectrum H) (U R X Y : Unitary H H) where
  initial : InitialPowerPartition A LateInverseRoute
  bindingRaised : Op H
  occupiedRaised : Op H
  strip : Op H
  entersBinding : ∀ v, bindingRaised (U (initial.piece .bindingRise v)) =
    U (initial.piece .bindingRise v)
  bindingFixed : ∀ v, R (bindingRaised v) = bindingRaised v ∧
    X (bindingRaised v) = bindingRaised v ∧ Y (bindingRaised v) = bindingRaised v
  entersOccupied : ∀ v, occupiedRaised (X (R (U (initial.piece .occupiedRise v)))) =
    X (R (U (initial.piece .occupiedRise v)))
  occupiedFixed : ∀ v, Y (occupiedRaised v) = occupiedRaised v
  entersStrip : ∀ v, strip (X (R (U (initial.piece .emissionStrip v)))) =
    X (R (U (initial.piece .emissionStrip v)))
  avoidsStrip : ∀ v, strip (X (R (U (initial.piece .complement v)))) = 0
  bindingBound : ∀ q, 0 ≤ q →
    PowerOrderOn A U (Set.range (initial.piece .bindingRise)) (lateInverseOrder q) q
  occupiedPrefix : ∀ p, 0 ≤ p →
    PowerOrderOn A (U.trans R) (Set.range (initial.piece .occupiedRise)) p p
  occupiedBound : ∀ q, 0 ≤ q →
    PowerOrderOn A X (Set.range (fun v => R (U (initial.piece .occupiedRise v))))
      (lateInverseOrder q) q
  stripPrefix : ∀ p, 0 ≤ p →
    PowerOrderOn A ((U.trans R).trans X) (Set.range (initial.piece .emissionStrip)) p p
  stripBound : ∀ q, 0 ≤ q →
    PowerOrderOn A Y {v | strip v = v} (lateInverseOrder q) q
  complementPrefix : ∀ q, 0 ≤ q →
    PowerOrderOn A ((U.trans R).trans X) (Set.range (initial.piece .complement)) q q
  complementBound : ∀ q, 0 ≤ q → PowerOrderOn A Y {v | strip v = 0} q q

namespace LateInverseRouting

variable {U R X Y : Unitary H H} (D : LateInverseRouting A U R X Y)

private theorem onBinding {q : ℝ} (hq : 0 ≤ q) :
    PowerOrderOn A (((U.trans R).trans X).trans Y)
      (Set.range (D.initial.piece .bindingRise)) (lateInverseOrder q) q := by
  obtain ⟨C, hC, h⟩ := D.bindingBound q hq
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨v, rfl⟩ w hw
  let u := U (D.initial.piece .bindingRise v)
  have hu : D.bindingRaised u = u := D.entersBinding v
  obtain ⟨hr, hx, hy⟩ := D.bindingFixed u
  rw [hu] at hr hx hy
  change A.graphBound q (Y (X (R u))) (C * ‖w‖)
  rw [hr, hx, hy]
  exact h _ ⟨v, rfl⟩ w hw

private theorem onOccupied {q : ℝ} (hq : 0 ≤ q) :
    PowerOrderOn A (((U.trans R).trans X).trans Y)
      (Set.range (D.initial.piece .occupiedRise)) (lateInverseOrder q) q := by
  have hp : 0 ≤ lateInverseOrder q := by unfold lateInverseOrder; positivity
  obtain ⟨C, hC, hPrefix⟩ := D.occupiedPrefix _ hp
  obtain ⟨M, hM, hRise⟩ := D.occupiedBound q hq
  refine ⟨M * C, mul_nonneg hM hC, ?_⟩
  rintro _ ⟨v, rfl⟩ w hw
  let u := R (U (D.initial.piece .occupiedRise v))
  have hy := D.occupiedFixed (X u)
  rw [show D.occupiedRaised (X u) = X u from D.entersOccupied v] at hy
  change A.graphBound q (Y (X u)) ((M * C) * ‖w‖)
  rw [hy, mul_assoc]
  exact graphBound_apply hM hRise ⟨v, rfl⟩ (hPrefix _ ⟨v, rfl⟩ w hw)

private theorem onStrip {q : ℝ} (hq : 0 ≤ q) :
    PowerOrderOn A (((U.trans R).trans X).trans Y)
      (Set.range (D.initial.piece .emissionStrip)) (lateInverseOrder q) q := by
  have hp : 0 ≤ lateInverseOrder q := by unfold lateInverseOrder; positivity
  obtain ⟨C, hC, hPrefix⟩ := D.stripPrefix _ hp
  obtain ⟨M, hM, hLast⟩ := D.stripBound q hq
  refine ⟨M * C, mul_nonneg hM hC, ?_⟩
  rintro _ ⟨v, rfl⟩ w hw
  rw [mul_assoc]
  exact graphBound_apply hM hLast (D.entersStrip v) (hPrefix _ ⟨v, rfl⟩ w hw)

private theorem onComplement (hA : A.nonnegative) {q : ℝ} (hq : 0 ≤ q) :
    PowerOrderOn A (((U.trans R).trans X).trans Y)
      (Set.range (D.initial.piece .complement)) (lateInverseOrder q) q := by
  have hqp : q ≤ lateInverseOrder q := by unfold lateInverseOrder; linarith
  obtain ⟨C, hC, hPrefix⟩ := D.complementPrefix q hq
  obtain ⟨M, hM, hLast⟩ := D.complementBound q hq
  refine ⟨M * C, mul_nonneg hM hC, ?_⟩
  rintro _ ⟨v, rfl⟩ w hw
  rw [mul_assoc]
  exact graphBound_apply hM hLast (D.avoidsStrip v)
    (graphBound_apply hC hPrefix ⟨v, rfl⟩ (powerMono hA hqp hw))

include D in
/-- In the full late inverse, only one increasing transfer acts on any
given initial piece. The other factors on its route preserve the
needed order or fix the raised piece pointwise. -/
theorem power (hA : A.nonnegative) {q : ℝ} (hq : 0 ≤ q) :
    PowerOrderOn A (((U.trans R).trans X).trans Y) Set.univ (lateInverseOrder q) q := by
  have hp : 0 ≤ lateInverseOrder q := by unfold lateInverseOrder; positivity
  apply InitialPowerPartition.assemble D.initial _ hp
  intro i
  cases i
  · exact D.onBinding hq
  · exact D.onOccupied hq
  · exact D.onStrip hq
  · exact D.onComplement hA hq

end LateInverseRouting

/-- All inverse factors shared by the final and stopped cuts before their
late inverse maps. The spectral map carries physical states into the
free-energy coordinates. -/
abbrev principalInverse {c : Constants} {b : ElementaryBoundary c} (F : FactorFamily b) : Unitary b.H b.H :=
  ((F.spectral.map.symm.trans F.particle.map.symm).trans F.regular.map.symm).trans F.placement.map.symm

private theorem powerOrder_trans {U V : Unitary H H} {p q r : ℝ}
    (hU : PowerOrderOn A U Set.univ p q) (hV : PowerOrderOn A V Set.univ q r) :
    PowerOrderOn A (U.trans V) Set.univ p r := by
  obtain ⟨C, hC, hu⟩ := hU
  obtain ⟨M, hM, hv⟩ := hV
  refine ⟨M * C, mul_nonneg hM hC, fun v _ w hw => ?_⟩
  rw [mul_assoc]
  exact graphBound_apply hM hv (Set.mem_univ _) (hu v (Set.mem_univ _) w hw)

private theorem physicalInverseOrder {B : Spectrum H} {S J : Unitary H H} {p q : ℝ}
    (hS : Transported B A S) (h : PowerOrderOn A (S.symm.trans J.symm) Set.univ p q) :
    ∃ C ≥ (0 : ℝ), ∀ v w, Graph (B.power p) v w → A.graphBound q (J.symm v) (C * ‖w‖) := by
  obtain ⟨C, hC, hJ⟩ := h
  refine ⟨C, hC, fun v w hw => ?_⟩
  have hb := hJ (S v) (Set.mem_univ _) (S w) ((transportPower hS p v w).mp hw)
  simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map] using hb

open Construction Boson QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c))

/-- The relative change uses the actual ordered product of the factor
family. The routing data here concern the stopped-to-final input. -/
theorem relative_power_of_routes {q : ℝ} (hq : 0 ≤ q)
    (D : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F.occupied.map F.clockRotation.map
      F.occupied.map.symm F.emission.map.symm) :
    PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.relative.map Set.univ (lateInverseOrder q) q :=
  D.power (elementaryBoundary c).free.positive hq

/-- On the actual final cut, the late inverse route cost is unchanged
if the shared principal factors preserve that source order. -/
theorem finalCut_inverse_power_of_routes (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) {q : ℝ} (hq : 0 ≤ q)
    (D : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F.binding.map.symm F.clockRotation.map
      F.occupied.map.symm F.emission.map.symm)
    (h : PowerOrderOn (elementaryBoundary c).boundary.fock.energy (principalInverse F) Set.univ (lateInverseOrder q) (lateInverseOrder q)) :
    ∃ C ≥ (0 : ℝ), ∀ v w, Graph ((finalCut F p o).D.energy.power (lateInverseOrder q)) v w →
      (elementaryBoundary c).boundary.fock.energy.graphBound q ((finalCut F p o).J.symm v) (C * ‖w‖) := by
  apply physicalInverseOrder (MapLaws.energyTransport F.maps)
  have hfull := powerOrder_trans h (D.power (elementaryBoundary c).free.positive hq)
  exact hfull

/-- The stopped cut uses its own initial routing, with identity stages
in place of the removed clock rotation and emission. -/
theorem stoppedCut_inverse_power_of_routes (p : CutPlan F.stopLaws P k)
    (o : OperatingData completedHilbert) {q : ℝ} (hq : 0 ≤ q)
    (D : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F.binding.map.symm (LinearIsometryEquiv.refl ℂ _)
      F.occupied.map.symm (LinearIsometryEquiv.refl ℂ _))
    (h : PowerOrderOn (elementaryBoundary c).boundary.fock.energy (principalInverse F) Set.univ (lateInverseOrder q) (lateInverseOrder q)) :
    ∃ C ≥ (0 : ℝ), ∀ v w, Graph ((stoppedCut F p o).D.energy.power (lateInverseOrder q)) v w →
      (elementaryBoundary c).boundary.fock.energy.graphBound q ((stoppedCut F p o).J.symm v) (C * ‖w‖) := by
  apply physicalInverseOrder (MapLaws.energyTransport F.stopMaps)
  have hfull := powerOrder_trans h (D.power (elementaryBoundary c).free.positive hq)
  exact hfull

end QG.Scalar.Integration
