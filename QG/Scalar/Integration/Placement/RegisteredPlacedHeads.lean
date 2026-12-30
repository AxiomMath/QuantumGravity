import QG.Scalar.Integration.Placement.RegisteredPlacedClock
import QG.Scalar.Integration.Placement.RegisteredLateGrowth
import QG.Scalar.Integration.Placement.RegisteredFixedExtraction
import QG.Scalar.Integration.Placement.RegisteredBindingProtection

/-! The three possible rises at the actual heads. Extract binding by
the placed strip identity, the moving head by its placed band and
emission by the protected radial target. The signed rotation enters
only through its active correction. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open ScalarModel
open ScalarModel.BH Witness Boson QG.Approximation QG.Spectral
open QG.Scalar.Binding.PhysicalBindingFactor (bind)
open QG.Scalar.Binding.MovingShiftGraph (HeadBand kineticBand oldWeight)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads
  factorUnitary completion)
open RegisteredHead (OnStrips head_fixed)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem emission_head_fixed {c : Constants} {x : Realized c}
    {S : PhysicalSources x} (A : FactorInputs S) (U : Unitary x.H x.H)
    (fix : ∀ j v, U ((physicalLevels S true).level 0 j v) = (physicalLevels S true).level 0 j v) :
    unitaryOp U * A.head = A.head := by
  have hh : A.head * A.head.adjoint * A.head = A.head := by
    have hs : A.head.adjoint * A.head = A.enclosure := (completion A).source
    rw [mul_assoc, hs]
    exact (completion A).headFixed
  apply ContinuousLinearMap.ext
  intro v
  have h := A.targetSum (A.head v)
  change HasSum _ ((A.head * A.head.adjoint * A.head) v) at h
  rw [hh] at h
  exact CutGrowth.fixed_sum (P := unitaryOp U) h (fun j => fix j _)

variable {c : Constants}

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy

/-- Compose the placed estimates from the selected binding chains,
the full occupied shifts and the physical clock and emission banks. -/
private theorem placed_inverse_of_heads {n : ℕ}
    {G : QG.Scalar.Binding.FixedCompression.Inputs QG.Scalar.Binding.radiusCalibration X₀ n}
    (A : QG.Scalar.Binding.BindingChainAssembly.Inputs G)
    {S : PhysicalSources X₀} {K : FactorInputs S} {f : Factors X₀}
    (L : QG.Scalar.Microscopic.PhysicalClockFactor.Inputs K f)
    {P₀ : ℕ → Op completedHilbert} {lower : ℕ → ℝ}
    (M : QG.Scalar.Binding.MovingPhysicalInstallation.Data QG.Scalar.Binding.radiusCalibration P₀ (QG.Scalar.Microscopic.PhysicalClockFactor.Q L) lower)
    (F : FactorFamily (elementaryBoundary c))
    (placement : Unitary completedHilbert completedHilbert)
    (hBinding : F.binding.map = QG.Scalar.Binding.BindingChainAssembly.unitary A)
    (hOccupied : F.occupied.map = f.occupied)
    (hEmission : F.emission.map = factorUnitary K)
    (hRotation : F.clockRotation.map = QG.Scalar.Microscopic.PhysicalClockFactor.unitary L)
    (hMoving : f.occupied = QG.Scalar.Binding.MovingCompletion.unitary M.completion)
    (gMoving : CompletionGrowth E (QG.Scalar.Binding.MovingCompletion.completion M.completion))
    (old : HeadBand X₀ (fun j v => P₀ j v) oldWeight)
    (late : HeadBand X₀ (fun j v => QG.Scalar.Microscopic.PhysicalClockFactor.Q L j v) r)
    (hemission : CutGrowth E (unitaryOp (factorUnitary K).symm * unitaryOp f.occupied.symm) (5/3))
    (fixSource : ∀ j v, QG.Scalar.Binding.BindingChainAssembly.unitary A (QG.Scalar.Microscopic.PhysicalClockFactor.Q L j v) =
      QG.Scalar.Microscopic.PhysicalClockFactor.Q L j v)
    (fixRadial : ∀ j v, QG.Scalar.Binding.BindingChainAssembly.unitary A ((physicalLevels S true).level 0 j v) =
      (physicalLevels S true).level 0 j v)
    {q : ℝ} (hq : 0 ≤ q)
    (hV : PowerOrderOn E placement.symm univ (lateInverseOrder q) q)
    (strips : OnStrips X₀ n placement)
    (band : HeadBand X₀ (fun j v => placement (QG.Scalar.Microscopic.PhysicalClockFactor.Q L j v)) r)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch X₀ (true,j) 0).reads v → placement v = v)
    (hg : CompletionGrowth E (completion K)) :
    PowerOrderOn E ((finalLateMap F).trans placement).symm univ (lateInverseOrder q) q ∧
    PowerOrderOn E ((stoppedLateMap F).trans placement).symm univ (lateInverseOrder q) q := by
  let binding := QG.Scalar.Binding.BindingChainAssembly.unitary A
  let occupied := f.occupied
  let emission := factorUnitary K
  let R := QG.Scalar.Microscopic.PhysicalClockFactor.unitary L
  let U := binding.trans placement
  have hE : (E).nonnegative := (elementaryBoundary c).free.positive
  have hu : PowerOrderOn E U.symm univ (lateInverseOrder q) q :=
    (CutGrowth.binding A).inverse_fixed_head hE hq hV (head_fixed A strips)
  let placed : HeadBand X₀ (fun j v => U (QG.Scalar.Microscopic.PhysicalClockFactor.Q L j v)) r :=
    ⟨band.lower, band.upper, band.lower_pos, band.lower_le_upper, fun j v => by
      let w := QG.Scalar.Microscopic.PhysicalClockFactor.Q L j v
      let P : Op completedHilbert := (E).P (kineticBand c band.lower band.upper (r j))
      change P (placement (binding w)) = placement (binding w)
      rw [show binding w = w from fixSource j v]
      exact band.fixes j v⟩
  have hx : PowerOrderOn E (occupied.trans U).symm univ (lateInverseOrder q) q := by
    have h := gMoving.inverse_step («V» := U) hE hq hu (CutGrowth.moving_placed M U old placed)
    change PowerOrderOn E ((QG.Scalar.Binding.MovingCompletion.unitary M.completion).trans U).symm
      univ (lateInverseOrder q) q at h
    change PowerOrderOn E (f.occupied.trans U).symm univ (lateInverseOrder q) q
    exact hMoving.symm ▸ h
  have hr (j : ℕ) (v : completedHilbert.E) :
      U ((physicalLevels S true).level 0 j v) = (physicalLevels S true).level 0 j v := by
    let w : completedHilbert.E := (physicalLevels S true).level 0 j v
    change placement (binding w) = w
    rw [show binding w = w from fixRadial j v]
    exact radial j _ (physicalLevel_reads S true 0 j v)
  have hTarget (j : ℕ) (v : completedHilbert.E) :
      (occupied.trans U) ((physicalLevels S true).level 0 j v) =
        (physicalLevels S true).level 0 j v := by
    let w : completedHilbert.E := (physicalLevels S true).level 0 j v
    change U (occupied w) = w
    rw [show occupied w = w from L.occupiedTarget j v]
    exact hr j v
  have hfixed := emission_head_fixed (x := X₀) K (occupied.trans U) hTarget
  have hs' : PowerOrderOn E (emission.trans (occupied.trans U)).symm univ (lateInverseOrder q) q :=
    hg.inverse_fixed_head («V» := occupied.trans U) hE hq hx hfixed
  have hassoc : (emission.trans occupied).trans U = emission.trans (occupied.trans U) :=
    LinearIsometryEquiv.ext fun _ => rfl
  have hs : PowerOrderOn E ((emission.trans occupied).trans U).symm univ (lateInverseOrder q) q := by
    rw [hassoc]
    exact hs'
  have hclock := CutGrowth.clock_placed L U late placed hr
  have hfinal : PowerOrderOn E (((emission.trans occupied).trans R.symm).trans U).symm
      univ (lateInverseOrder q) q :=
    inverse_with_clock (R := R) («X» := occupied) («Y» := emission) (U := U) hE hq hs hemission hclock
  have hPlaced (T : Unitary completedHilbert completedHilbert) :
      (T.trans binding).trans placement = T.trans U :=
    LinearIsometryEquiv.ext fun _ => rfl
  have finalEquality : (finalLateMap F).trans placement =
      ((emission.trans occupied).trans R.symm).trans U := by
    unfold finalLateMap
    rw [hBinding, hOccupied, hEmission, hRotation]
    exact hPlaced _
  have stoppedEquality : (stoppedLateMap F).trans placement = occupied.trans U := by
    unfold stoppedLateMap
    rw [hBinding, hOccupied]
    exact hPlaced _
  rw [finalEquality, stoppedEquality]
  exact ⟨hfinal, hx⟩

variable {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c)

local notation "F" => L.family H P
local notation "V" => P.placement.map

theorem placed_inverse {q : ℝ} (hq : 0 ≤ q)
    (hV : PowerOrderOn E (V).symm univ (lateInverseOrder q) q)
    (strips : OnStrips X₀ n V)
    (band : HeadBand X₀ (fun j v => (V) (O.Q j v)) r)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch X₀ (true,j) 0).reads v → (V) v = v)
    (hg : CompletionGrowth E (completion L.bank)) :
    PowerOrderOn E ((finalLateMap F).trans V).symm univ (lateInverseOrder q) q ∧
    PowerOrderOn E ((stoppedLateMap F).trans V).symm univ (lateInverseOrder q) q := by
  let A := QG.Scalar.Binding.BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart
  let M := QG.Scalar.Binding.OccupiedColumn.shifts D O.analyse O.budget O.heads O.actions O.covariance O.lateApart
  obtain ⟨_, _, hb, ho, he, hR⟩ := L.family_maps H P
  exact placed_inverse_of_heads A (L.clock P) M (F) (V) hb ho he hR rfl O.growth
    (QG.Scalar.Binding.OccupiedColumn.oldBand D O.analyse O.budget O.heads) O.band
    (L.emission_after_occupied P hg.inverse)
    (fun j v => RegisteredEmission.binding_supported D (O.fixed j v) (O.scalar j v))
    (fun j v => RegisteredEmission.binding_radial D L.sources true 0 j v)
    hq hV strips band radial hg

end QG.Scalar.Integration.RegisteredOpeningColumns
