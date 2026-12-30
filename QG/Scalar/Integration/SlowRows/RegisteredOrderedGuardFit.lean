import QG.Scalar.Integration.SlowRows.RegisteredOrderedGuards
import QG.Scalar.Integration.SlowRows.RegisteredAnnularWickSeries

/-! The matched dispersion on both physical edges of the registered trial. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Polynomial Topology

namespace QG.Scalar.Integration

open ScalarModel Recognition Spectral Fields Scattering Witness Boson QG.Approximation
open Canonical Canonical.RadialDelay Canonical.RadialGroup Canonical.UpperClock
open Canonical.CellFrame (decaysOnFree)

variable {c : Constants}

/-- Both energy insertions and the mass term are measured on the
original carrier. The polynomial includes its actual bias and length
correction. -/
structure OrderedShellSoftCopy (x : Realized c) where
  polynomial : ℝ[X]
  bias : ℝ
  gamma : ℝ
  beta : ℝ
  mass : Op x.H
  length : Op x.H
  sine : Op x.H
  cosine : Op x.H
  step : Op x.H
  energyGate : Op x.H
  energyZero : Op x.H
  energyNu : Op x.H
  massDecay : decaysOnFree x mass
  energyZeroDecay : decaysOnFree x energyZero
  energyNuDecay : decaysOnFree x energyNu
  lengthFree : ∀ t, Commute length (x.F.free t : Op x.H)
  sineFree : ∀ t, Commute sine (x.F.free t : Op x.H)
  cosineFree : ∀ t, Commute cosine (x.F.free t : Op x.H)
  stepFree : ∀ t, Commute step (x.F.free t : Op x.H)
  energyGateFree : ∀ t, Commute energyGate (x.F.free t : Op x.H)

variable {x : Realized c}

def OrderedShellSoftCopy.operator (S : OrderedShellSoftCopy x) : Op x.H :=
  movingOrderedWait_softCopy S.bias S.gamma S.beta S.mass
    (movingOrderedWait_slackGate S.polynomial (movingOrderedWait_slack S.mass S.length)
      S.sine S.cosine S.step) S.energyGate S.energyZero S.energyNu

theorem OrderedShellSoftCopy.decays (S : OrderedShellSoftCopy x) : decaysOnFree x S.operator :=
  movingOrderedWait_softCopy_decays S.polynomial S.bias S.gamma S.beta S.mass S.length
    S.sine S.cosine S.step S.energyGate S.energyZero S.energyNu
    S.massDecay S.energyZeroDecay S.energyNuDecay S.lengthFree S.sineFree S.cosineFree
    S.stepFree S.energyGateFree

/-- The actual soft map must equal the complete two-copy correction.
The upper and intermediate rows and the four remaining ordinary
factors retain their own input laws. -/
structure OrderedShellOrdinaryDispersion (x : Realized c) (A : MovingOrderedWaitShell x.H) where
  first : OrderedShellSoftCopy x
  second : OrderedShellSoftCopy x
  softEq : A.soft = movingOrderedWait_soft first.sine first.operator second.operator
  upperDecay : decaysOnFree x A.upper
  intermediateDecay : decaysOnFree x A.intermediate
  massGateFree : ∀ t, Commute A.massGate (x.F.free t : Op x.H)
  upperGuardFree : ∀ t, Commute A.upperGuard (x.F.free t : Op x.H)
  intermediateGuardFree : ∀ t, Commute A.intermediateGuard (x.F.free t : Op x.H)
  intermediateAngleFree : ∀ t, Commute A.intermediateAngle (x.F.free t : Op x.H)

theorem OrderedShellOrdinaryDispersion.soft_decays {A : MovingOrderedWaitShell x.H}
    (Q : OrderedShellOrdinaryDispersion x A) : decaysOnFree x A.soft := by
  rw [Q.softEq]
  exact movingOrderedWait_soft_decays _ _ _ Q.first.sineFree Q.first.decays Q.second.decays

section Shell

variable {M : UpperMesh} {d : Design c M} {a : ℝ} {onset : ℕ}
  (R : CellRegion.Data x d.windows a onset) {zeta : ℝ → ℝ} (hzeta : Measurable zeta)

theorem orderedGuardedShell_decays (A : MovingOrderedWaitShell x.H) (i : ℕ)
    (Q : OrderedShellOrdinaryDispersion x A) (hCollision : decaysOnFree x A.collision)
    (hWindow : ∀ t, Commute A.ordinaryWindow (x.F.free t : Op x.H)) :
    decaysOnFree x ((orderedGuardedShell R zeta hzeta A i).interaction ((2 : ℝ)^i)) :=
  movingOrderedWait_shell_decays _ _ Q.soft_decays Q.upperDecay Q.intermediateDecay hCollision
    (fun t => (orderedGuardedShell_free_commutes R hzeta A i t).1) Q.massGateFree hWindow
    Q.upperGuardFree Q.intermediateGuardFree Q.intermediateAngleFree
    (fun t => (orderedGuardedShell_free_commutes R hzeta A i t).2)

/-- The three ordinary rows also give decay of their own gated sum.
Set the collision row and its window to zero only in this auxiliary
application of the full-word lemma. -/
theorem orderedShell_guardedOrdinary_decays (A : MovingOrderedWaitShell x.H) (i : ℕ)
    (Q : OrderedShellOrdinaryDispersion x A) :
    let S := orderedGuardedShell R zeta hzeta A i
    decaysOnFree x ((S.strongGuard * S.massGate) * S.ordinary ((2 : ℝ)^i) *
      (S.massGate * S.strongGuard)) := by
  intro S
  let A₀ : MovingOrderedWaitShell x.H := { S with collision := 0, ordinaryWindow := 0 }
  have hZero : decaysOnFree x (0 : Op x.H) := by
    intro out v
    simpa only [zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : x.H.E)) _ (𝓝 0))
  have h := movingOrderedWait_shell_decays A₀ ((2 : ℝ)^i) Q.soft_decays Q.upperDecay
    Q.intermediateDecay hZero (fun t => (orderedGuardedShell_free_commutes R hzeta A i t).1)
    Q.massGateFree (fun t => Commute.zero_left (x.F.free t : Op x.H))
    Q.upperGuardFree Q.intermediateGuardFree Q.intermediateAngleFree
    (fun t => (orderedGuardedShell_free_commutes R hzeta A i t).2)
  simpa only [A₀, MovingOrderedWaitShell.interaction, MovingOrderedWaitShell.ordinary,
    mul_zero, zero_mul, add_zero] using h

variable (A : ℕ → MovingOrderedWaitShell x.H) {C : ℕ → Op x.H} {ζ : ℝ}
  (D : TrialShellBounds x.F.energy C (c.mass * a) ζ) (b : ℝ)

/-- The four actual rows yield the local tests when their guarded word
is the installed shell coefficient at each retained index. -/
theorem orderedShell_boundaryTests_fourRows
    (hCoefficient : ∀ i ∈ coarseBoundaryShells D b,
      C i = (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i))
    (hSpatial : ∀ i ∈ coarseBoundaryShells D b,
      Commute (coarseBoundaryShell x C b i) (coarseSpatialCut x b))
    (hOrdinary : ∀ i ∈ coarseBoundaryShells D b, OrderedShellOrdinaryDispersion x (A i))
    (hCollision : ∀ i ∈ coarseBoundaryShells D b, decaysOnFree x (A i).collision)
    (hWindow : ∀ i ∈ coarseBoundaryShells D b, ∀ t, Commute (A i).ordinaryWindow (x.F.free t : Op x.H)) :
    ShellBoundaryTests D b := by
  refine ⟨hSpatial, fun i hi out v => ?_⟩
  let P := x.F.energy.P (Iic (32*b))
  have h : decaysOnFree x (C i) := by
    rw [hCoefficient i hi]
    exact orderedGuardedShell_decays R hzeta (A i) i (hOrdinary i hi) (hCollision i hi) (hWindow i hi)
  have hCap := (P.continuous.tendsto 0).comp (h out (P v))
  rw [map_zero] at hCap
  refine hCap.congr fun t => ?_
  have hFree : P (x.F.free t v) = x.F.free t (P v) :=
    delayFreeCommutation_of_energyProjection x measurableSet_Iic t v
  change P (C i (x.F.free t (P v))) = P (C i (P (x.F.free t v)))
  rw [hFree]

/-- The annular sum need only give the ordinary-window sandwich of the collision. Both
sides retain the physical hard projection. The row equalities and phase limits concern that
exact windowed operator. -/
theorem orderedShell_boundaryTests_wickCollision
    (hCoefficient : ∀ i, C i = (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i))
    (hSpatial : ∀ i ∈ coarseBoundaryShells D b,
      Commute (coarseBoundaryShell x C b i) (coarseSpatialCut x b))
    (hOrdinary : ∀ i ∈ coarseBoundaryShells D b, OrderedShellOrdinaryDispersion x (A i))
    (hWick : ∀ i ∈ coarseBoundaryShells D b,
      AnnularWickShellDecay x ((A i).ordinaryWindow * (A i).collision * (A i).ordinaryWindow)) :
    ShellBoundaryTests D b := by
  let S i := orderedGuardedShell R zeta hzeta (A i) i
  have hC : C = fun i => (S i).interaction ((2 : ℝ)^i) := funext hCoefficient
  subst C
  apply shellBoundaryTests_of_orderedWickCollision S D b hSpatial
  · exact fun i hi => orderedShell_guardedOrdinary_decays R hzeta (A i) i (hOrdinary i hi)
  · intro i _ t v
    exact DFunLike.congr_fun (orderedGuardedShell_free_commutes R hzeta (A i) i t).2.eq v
  · exact hWick

end Shell

section Registered

variable {M : UpperMesh} {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}
  {R : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
  {ζ : ℝ} {C : ℕ → Op x.H} (D : TrialShellBounds x.F.energy C (c.mass * V.blocks.a) ζ)

local notation "edge(" i ")" => c.mass * M.edge i

/-- The installed coefficients give the original clipped fine trial
once their spatial commutation and the original coarse start and price
are supplied. Pre-onset vanishing is a law of these coefficients. -/
theorem exists_ordered_registeredShellFineTrial {zeta : ℝ → ℝ} (hzeta : Measurable zeta)
    (A : ℕ → MovingOrderedWaitShell x.H)
    (hCoefficient : ∀ i, C i = (orderedGuardedShell R zeta hzeta (A i) i).interaction ((2 : ℝ)^i))
    (hBeforeOnset : ∀ i < V.blocks.trialPower, C i = 0)
    (hStart : 16 ≤ registeredShellCoarseEdge c V.blocks 0) (hPrice : ζ ≤ 1/200)
    (hSpatial : ∀ i B, MeasurableSet B → Commute (C i) (x.F.charge.P (Prod.snd ⁻¹' B))) :
    Nonempty (RegisteredShellFineTrial (d := d) (V := V) R D) :=
  exists_registeredShellFineTrial R D hStart hPrice
    (orderedShell_coefficients_active R hzeta A hCoefficient hBeforeOnset) hSpatial

/-- Either boundary dispersion certificate can be used independently at
each physical edge. The retained comparison and both signed fitted
limits use the original reserve and the same fitted polar map. -/
theorem orderedShell_registeredRounded_fit
    (T : RegisteredShellFineTrial (d := d) (V := V) R D)
    (F : Fit d V) (hFlat : F.flat = T.joint) (j : ℕ) (m : Option ℕ)
    (sLower sUpper : ℝ) (hLower : ShellBoundaryTests D edge(j)) (hUpper : ShellBoundaryTests D edge(j+1))
    (hMatch :
      let P := F.X * upperCountClass x V.blocks j m
      P * (installedUpperJointCut F edge(j+1) - (registeredShellBoundary D M (j+1) sUpper hUpper).cut) =
      P * (installedUpperJointCut F edge(j) - (registeredShellBoundary D M j sLower hLower).cut))
    {massFloor high a : ℝ} (hm : M.B < massFloor) (hh : M.B < high)
    (hres : 1 ≤ V.blocks.Eres) (hTrial : TrialCellReserve F j m) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hPolar :
      let X := fittedTrialWithoutReserve F j m
      let Z := fittedFreeWithoutReserve F j m
      let hX := fittedTrialWithoutReserve_projection F hres j m hTrial
      let hZ := fittedFreeWithoutReserve_projection F hres j m
      unitaryOp F.map * goodOverlap X Z hX hZ a = fittedPartial X Z hX hZ a) :
    ∃ B : RegisteredRoundedCell F j m,
      B.lower.interaction = D.compression (32 * edge(j)) ∧
      B.upper.interaction = D.compression (32 * edge(j+1)) ∧
      fittedCell T.joint M j * V.R4 j = V.R4 j ∧
      (let P := F.X * upperCountClass x V.blocks j m
       P * T.joint.P {p | max p.1 ‖p.2‖ ∈ Ico edge(j) edge(j+1)} =
         P * (B.upper.cut - B.lower.cut)) ∧
      ∀ (out : Bool) (v : x.H.E), registeredUpperFreeClass F j m v = v →
        Tendsto (fun t => freeTranslate x F.map t v - v) (times out) (𝓝 0) ∧
        Tendsto (fun t => freeTranslate x F.map.symm t v - v) (times out) (𝓝 0) := by
  let B := registeredShellRoundedCell D F j m sLower sUpper hLower hUpper hMatch
  exact ⟨B, rfl, rfl, T.fixes_fourReserve j,
    registeredAnnularRoundedCell_physicalEdges D F j m B T hFlat,
    registeredRounded_fit_tendsto F hm hh j m B hres hTrial ha hPolar⟩

end Registered

section Dynamics

variable {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)

/-- The graph and signed waits at both registered cuts use the same
physical-scale ordered sum when the installed generator agrees. -/
theorem orderedShell_registered_graph_wait {a ζ : ℝ} {C : ℕ → Op completedHilbert}
    (D : TrialShellBounds (finalCut F p o).F.energy C (c.mass * a) ζ)
    (hGenerator : (finalCut F p o).D.energy.operator = D.operator) :
    let E := (finalCut F p o).F.energy
    let T := (finalCut F p o).D.energy
    let T' := (stoppedCut F q s).D.energy
    let g (v w : completedHilbert.E) := ∃ b : completedHilbert.E,
      Graph E.operator v b ∧ w = b + ∑' i, C i v
    T.operator.domain = E.operator.domain ∧ T'.operator.domain = E.operator.domain ∧
      (∀ v w, Graph T.operator v w ↔ g v w) ∧ (∀ v w, Graph T'.operator v w ↔ g v w) ∧
      ∀ t : ℝ, ∀ v : completedHilbert.E,
        ((finalCut F p o).wait t v = (movingOrderedFreeGroup T).U (-t/c.hbar) v ∧
         ((finalCut F p o).wait t).symm v = (movingOrderedFreeGroup T).U (t/c.hbar) v) ∧
        ((stoppedCut F q s).wait t v = (movingOrderedFreeGroup T).U (-t/c.hbar) v ∧
         ((stoppedCut F q s).wait t).symm v = (movingOrderedFreeGroup T).U (t/c.hbar) v) := by
  obtain ⟨hX, hY, hGX, hGY⟩ := registeredOrderedTrial_graph_pair F p q o s D hGenerator
  exact ⟨hX, hY, hGX, hGY, registeredOrderedTrial_wait_pair F p q o s rfl⟩

end Dynamics

end QG.Scalar.Integration
