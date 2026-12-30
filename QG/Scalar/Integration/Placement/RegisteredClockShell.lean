import QG.Scalar.Integration.Placement.RegisteredClockBlockActions
import QG.Scalar.Integration.Placement.RegisteredOccupiedShell
import QG.Scalar.Integration.Placement.RegisteredBindingProtection
import QG.Scalar.Integration.Placement.RegisteredEightMaps
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingInactiveRow

/-! Choose the full late head without a system. On the selected
registration its projection equals the canonical late block with
both original inverses, since binding fixes the entire source. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.MovingProduct (Cell)
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open QG.Scalar.Binding.PhysicalBindingFactor (bind)
open private wave_zero_ae from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingInactiveRow
open private range_projection_eq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ lo hi : ℝ}
    (Z : RegisteredClockBlocks) (P : FactorMap (elementaryBoundary c))

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The tests on inverse placement are on all ordered clock inputs of
the original two-sided line cut, including unused multiplicities. -/
structure Shell (Z : RegisteredClockBlocks) {c : Constants}
    (P : FactorMap (elementaryBoundary c)) (lo hi : ℝ) : Prop where
  positive : 0 < lo
  ordered : lo ≤ hi
  actions : ∀ j, Z.s.floor ≤ j → Z.PutActions c j
  recoil : ∀ j, Z.s.floor ≤ j → ∀ u, QG.Scalar.Binding.RowMomentum.cut (elementaryInputs c).witness
    (Metric.closedBall 0 (r j / 50)) (Z.put j u) = Z.put j u
  energy : ∀ j, Z.s.floor ≤ j → ∀ u,
    Supported (elementaryInputs c).witness (Z.inversePlaced P.map j u)
      (fun _ k _ => lo * r j ≤ Body.energy c k ∧ Body.energy c k ≤ hi * r j)
  count : ∀ j, Z.s.floor ≤ j → ∀ u,
    Supported (elementaryInputs c).witness (Z.inversePlaced P.map j u) (fun m _ _ => 8 ≤ m)
  hard : ∀ j, Z.s.floor ≤ j → ∀ u,
    HardFraction (elementaryInputs c).witness (1/20) (Z.inversePlaced P.map j u)

private theorem zero_supported {x : Realized c} (t : ∀ m, ScalarModel.Shell m → Spins m → Prop) :
    Supported x 0 t := by
  intro m
  filter_upwards [wave_zero_ae x m] with k hk σ hn
  exact (hn (congrFun hk σ)).elim

variable (D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ)
    (hFixed : RegisteredFixedExclusion c n)
    (G : ∀ a : Cell, Between completedHilbert (QG.Scalar.Binding.OccupiedSynthesis.E c n a))
    (hG : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then G a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hActions : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n)
      (by exact G))
    (S : Z.Shell P lo hi)

include S in
theorem hard (j : ℕ) (v : completedHilbert.E) :
    HardFraction X (1/20) (Z.Q P.map j v) :=
  Z.on_Q P.map (p := HardFraction X (1/20)) (zero_supported _) (S.hard j) v

include S in
private theorem shell_energy (j : ℕ) (v : completedHilbert.E) : Supported X (Z.Q P.map j v)
    (fun _ k _ => lo * r j ≤ Body.energy c k ∧ Body.energy c k ≤ hi * r j) :=
  Z.on_Q P.map (j := j)
    (p := fun w => Supported X w (fun _ k _ => lo * r j ≤ Body.energy c k ∧ Body.energy c k ≤ hi * r j))
    (zero_supported _) (S.energy j) v

include S in
private theorem shell_count (j : ℕ) (v : completedHilbert.E) : Supported X (Z.Q P.map j v)
    (fun m _ _ => 8 ≤ m) :=
  Z.on_Q P.map (j := j) (p := fun w => Supported X w (fun m _ _ => 8 ≤ m))
    (zero_supported _) (S.count j) v

def occupied : RegisteredOccupiedInputs D :=
  registeredOccupiedOfShell D (@hFixed) G hG hActions (Z.Q P.map) (Z.project P.map)
    (Z.apart P.map) (fun j => Z.covariance P j (S.actions j))
    (fun j => Z.recoil P j (S.recoil j)) S.positive S.ordered
    (Z.shell_energy P S) (Z.shell_count P S) (Z.hard P S)

theorem occupied_fields :
    let O : RegisteredOccupiedInputs D := Z.occupied P D (@hFixed) G hG hActions S
    O.Q = Z.Q P.map ∧ O.analyse = G ∧
      ∀ j v, HardFraction X (1/20) (O.Q j v) :=
  ⟨rfl, rfl, Z.hard P S⟩

variable {axes : WeightedAxes} {m : ℕ → ℕ} {J : ℝ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)

/-- Both projections are orthogonal. Equality of their entire ranges
follows by cancelling the binding inverse on each inverse-placed vector. -/
theorem fullLate
    (h : ∀ j v, F.binding.map (Z.Q F.placement.map j v) = Z.Q F.placement.map j v)
    (hZ : ofClock F p o d = Z) :
    Z.Q F.placement.map = QG.Scalar.Microscopic.lateProjection d := by
  subst Z
  let Z := ofClock F p o d
  funext j
  by_cases hj : d.s.floor ≤ j
  · have hQ := Z.project F.placement.map j
    have hL := QG.Scalar.Microscopic.lateProjection_project d j
    apply range_projection_eq (x := finalCut F p o) ⟨hQ.2, hQ.1⟩ ⟨hL.2, hL.1⟩
    rw [QG.Scalar.Microscopic.OpeningSourceBands.range_lateProjection d hj]
    change Set.range (Z.Q F.placement.map j) = _
    rw [Z.range_Q F.placement.map hj]
    congr 1
    funext u
    let v := Z.inversePlaced F.placement.map j u
    have hv : v ∈ Set.range (Z.Q F.placement.map j) := by
      rw [Z.range_Q F.placement.map hj]
      exact ⟨u, rfl⟩
    obtain ⟨a, ha⟩ := hv
    change v = F.binding.map.symm v
    rw [← ha]
    exact (F.binding.map.symm_apply_eq.mpr (h j a).symm).symm
  · erw [Q, ite_eq_right hj, QG.Scalar.Microscopic.lateProjection, ite_eq_right hj]
    rfl

end QG.Scalar.Integration.RegisteredClockBlocks

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation

variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)
    {J : ℝ}

local notation "F" => L.family H P

/-- Match the preregistration head to the original full late projection.
The only clock equality is on schedule, line, joins and embeddings. -/
theorem fullLate {Z : RegisteredClockBlocks}
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)
    (hZ : RegisteredClockBlocks.ofClock F p o d = Z) (hQ : O.Q = Z.Q P.placement.map) :
    O.Q = QG.Scalar.Microscopic.lateProjection d := by
  refine hQ.trans (Z.fullLate F p o d ?_ hZ)
  change ∀ j v, (F).binding.map (Z.Q P.placement.map j v) = Z.Q P.placement.map j v
  rw [← hQ]
  exact fun j v => RegisteredEmission.binding_supported D (O.fixed j v) (O.scalar j v)

end QG.Scalar.Integration.RegisteredOpeningColumns
