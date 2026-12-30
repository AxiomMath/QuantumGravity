import QG.Canonical.RadialDelay
import QG.Canonical.LogMass
import QG.Boson.Cone

/-! Volumes I and II · The free radial reserve in each upper cell, with a fixed total
spatial momentum and a common radial profile across shapes. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical InnerProductSpace

namespace QG.Canonical.CellReserve
open ScalarModel RadialDelay

def reserveStart (a : ℝ) (r : ℕ) : ℝ := a * (2 : ℝ)^r / 4

def coarseEdge (first : ℤ) (i : ℕ) : ℝ := (8 : ℝ) ^ (first + (i : ℤ))

structure Blocks (M : UpperMesh) where
  a : ℝ
  a_pos : 0 < a
  trialPower : ℕ
  firstPower : ℤ
  firstUpper : 4 * reserveStart a trialPower ≤ coarseEdge firstPower 0
  firstLeast : ∀ k < firstPower, (8 : ℝ)^k < 4 * reserveStart a trialPower
  reserveBoundary : reserveStart a trialPower ∈ Set.range M.edge
  layerBoundaries : ∀ k ≥ trialPower, (2 : ℝ)^k ∈ Set.range M.edge
  coarseBoundaries : ∀ i, coarseEdge firstPower i ∈ Set.range M.edge
  block : ℕ → ℕ
  cellInBlock : ∀ j, M.cell j ⊆
    Set.Ico (Nat.casesOn (block j) M.B (coarseEdge firstPower)) (coarseEdge firstPower (block j))

def Blocks.Eres {M : UpperMesh} (C : Blocks M) := reserveStart C.a C.trialPower

def Blocks.d {M : UpperMesh} (C : Blocks M) (j : ℕ) := coarseEdge C.firstPower (C.block j)

def Blocks.active {M : UpperMesh} (C : Blocks M) (j : ℕ) : Prop := C.Eres ≤ M.edge j

def physicalEnergy (c : Constants) (ϑ : LogMass.Cutoff) (P : Space3) (y : ℝ) : ℝ :=
  (LogMass.momentumAt ϑ P y).1 / c.mass

def eligible (c : Constants) (M : UpperMesh) (j : ℕ) (P : Space3) : Prop :=
  P ≠ 0 ∧ ‖P‖ / c.mass < M.edge (j+1)

def radialInterval (c : Constants) (M : UpperMesh) (ϑ : LogMass.Cutoff) (j : ℕ) (P : Space3) :
    Set ℝ := physicalEnergy c ϑ P ⁻¹' Set.Ioo (M.edge j) (M.edge (j+1))

structure Profile (c : Constants) (M : UpperMesh) (ϑ : LogMass.Cutoff) (j : ℕ) where
  left : Space3 → ℝ
  right : Space3 → ℝ
  value : Space3 → ℝ → ℝ
  measurable : Measurable (Function.uncurry value)
  interior : ∀ P, eligible c M j P → left P < right P ∧
    Set.Icc (left P) (right P) ⊆ radialInterval c M ϑ j P
  supported : ∀ P, eligible c M j P → tsupport (value P) ⊆ Set.Icc (left P) (right P)
  normalized : ∀ P, eligible c M j P → MemLp (value P) 2 volume ∧ ∫ y, value P y ^ 2 = 1
  absent : ∀ P, ¬eligible c M j P → value P = 0

def ShapeField (n : ℕ) := Space3 → Sector n

def unitShapes (n : ℕ) : Set (Shell n) :=
  {q | (∀ i, q i ≠ 0) ∧ total q = (1, 0)}

def reserveGeometry (c : Constants) {M : UpperMesh} (C : Blocks M) (j m : ℕ)
    (p : Shell (m+4)) : Prop :=
  let u := M.edge (j+1)
  let d := C.d j
  let E := (total p).1 / c.mass
  let h := fun i => ‖p i‖ / c.mass
  let tiny := Finset.univ.filter fun i => h i < d^(-4 : ℤ)
  E ∈ M.cell j ∧ tiny.card = m ∧ (∑ i ∈ tiny, h i) < E/100 ∧
    (∀ i ∈ tiny, h i < ((1+u)^(-64 : ℤ))/4) ∧
    ∀ i ∉ tiny, h i ∈ Set.Ioo (E/8) (3*E/8)

def transportedProfile {c : Constants} {M : UpperMesh} {ϑ : LogMass.Cutoff} {j n : ℕ}
    (p : Profile c M ϑ j) (s : ShapeField n) : Sector n :=
  fun k i =>
    if massShell k then
      let P := total k
      let q := LogMass.restShape k
      let y := LogMass.logCoordinate ϑ P
      (p.value P.2 y : ℂ) * LogMass.transport (boostTo P) q (s P.2 q) i /
        (LogMass.halfDensity n (invariantMass P) P.1 : ℂ)
    else 0

def tensorRange {c : Constants} (x : Realized c) {M : UpperMesh} {ϑ : LogMass.Cutoff} {j n : ℕ}
    (p : Profile c M ϑ j) (shapes : Space3 → Set (Shell n)) (v : x.H.E) : Prop :=
  (∀ l ≠ n, x.F.wave l v =ᵐ[volume] 0) ∧
  ∃ s : ShapeField n, (∀ P q, q ∉ shapes P → s P q = 0) ∧
    x.F.wave n v =ᵐ[volume] cartesian c (transportedProfile p s)

structure Lane {c : Constants} (x : Realized c) {M : UpperMesh} {ϑ : LogMass.Cutoff} {j n : ℕ}
    (p : Profile c M ϑ j) (shapes : Space3 → Set (Shell n)) where
  range : Submodule ℂ x.H.E
  closed : IsClosed (range : Set x.H.E)
  exactRange : ∀ v, v ∈ range ↔ tensorRange x p shapes v
  inCell : ∀ v ∈ range, cellProjection x M j v = v
  realRange : ∀ v ∈ range, x.θ.boundary.symmetry.mate v ∈ range
  ample : ∃ v : ℕ → x.H.E, Orthonormal ℂ v ∧ ∀ k, v k ∈ range

structure Four {c : Constants} (x : Realized c) (M : UpperMesh) (ϑ : LogMass.Cutoff) (j : ℕ) where
  profile : Profile c M ϑ j
  lane : Lane x profile (fun _ => unitShapes 4)

structure Large {c : Constants} (x : Realized c) {M : UpperMesh} (C : Blocks M)
    (ϑ : LogMass.Cutoff) (j m : ℕ) where
  profile : Profile c M ϑ j
  width : ∀ P, eligible c M j P →
    physicalEnergy c ϑ P (profile.right P) - physicalEnergy c ϑ P (profile.left P) ≤
      Real.exp (-(m : ℝ)^2)
  shapes : Space3 → Set (Shell (m+4))
  patch : ∀ P, eligible c M j P →
    (shapes P).Nonempty ∧ ∃ U : Set (Shell (m+4)), IsOpen U ∧ shapes P = unitShapes (m+4) ∩ U
  geometry : ∀ P, eligible c M j P → ∀ q ∈ shapes P, ∀ y ∈ Set.Icc (profile.left P) (profile.right P),
    reserveGeometry c C j m (LogMass.shellAt q (LogMass.massAt ϑ y) (LogMass.momentumAt ϑ P y))
  lane : Lane x profile shapes

structure Data {c : Constants} (x : Realized c) (M : UpperMesh) (ϑ : LogMass.Cutoff) where
  blocks : Blocks M
  four : ∀ j, blocks.active j → Four x M ϑ j
  fourWidth : ∀ᶠ j in atTop, ∀ (hj : blocks.active j) P, eligible c M j P →
    BddBelow (radialInterval c M ϑ j P) → BddAbove (radialInterval c M ϑ j P) →
    ((four j hj).profile.right P - (four j hj).profile.left P) ≤ Real.exp (-M.edge (j+1)) *
      (sSup (radialInterval c M ϑ j P) - sInf (radialInterval c M ϑ j P))
  large : ∀ j m : ℕ, blocks.active j → (blocks.d j)^8 < (m : ℝ) → Large x blocks ϑ j m

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}

def Data.fourSpace (V : Data x M ϑ) (j : ℕ) : Submodule ℂ x.H.E :=
  if h : V.blocks.active j then (V.four j h).lane.range else ⊥

def Data.largeSpace (V : Data x M ϑ) (j m : ℕ) : Submodule ℂ x.H.E :=
  if h : V.blocks.active j ∧ (V.blocks.d j)^8 < (m : ℝ)
    then (V.large j m h.1 h.2).lane.range else ⊥

private theorem Data.fourClosed (V : Data x M ϑ) (j : ℕ) :
    IsClosed (V.fourSpace j : Set x.H.E) := by
  classical
  unfold fourSpace
  split
  · exact (V.four j ‹_›).lane.closed
  · exact isClosed_singleton

private theorem Data.largeClosed (V : Data x M ϑ) (j m : ℕ) :
    IsClosed (V.largeSpace j m : Set x.H.E) := by
  classical
  unfold largeSpace
  split
  next h => exact (V.large j m h.1 h.2).lane.closed
  · exact isClosed_singleton

def Data.R4 (V : Data x M ϑ) (j : ℕ) : Op x.H :=
  letI := (V.fourClosed j).completeSpace_coe
  (V.fourSpace j).starProjection

def Data.Rlarge (V : Data x M ϑ) (j m : ℕ) : Op x.H :=
  letI := (V.largeClosed j m).completeSpace_coe
  (V.largeSpace j m).starProjection

def Data.space (V : Data x M ϑ) (j : ℕ) : Submodule ℂ x.H.E :=
  (V.fourSpace j ⊔ ⨆ m, V.largeSpace j m).topologicalClosure

/-- Orthogonal projection onto the completed sum of the free reserve ranges. -/
private instance Data.spaceComplete (V : Data x M ϑ) (j : ℕ) :
    CompleteSpace (V.space j) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def Data.R (V : Data x M ϑ) (j : ℕ) : Op x.H :=
  (V.space j).starProjection

theorem Data.projection (V : Data x M ϑ) (j : ℕ) :
    IsSelfAdjoint (V.R j) ∧ V.R j * V.R j = V.R j := by
  unfold R
  exact ⟨isSelfAdjoint_starProjection _, (V.space j).isIdempotentElem_starProjection⟩

theorem Data.inCell (V : Data x M ϑ) (j : ℕ) :
    cellProjection x M j * V.R j = V.R j := by
  let A := cellProjection x M j
  let H := (A - 1).ker
  have hH : IsClosed (H : Set x.H.E) := (A - 1).isClosed_ker
  have h4 : V.fourSpace j ≤ H := by
    intro v hv
    rw [fourSpace] at hv
    split at hv
    next h =>
      change (A - 1) v = 0
      simpa only [sub_apply, one_apply_eq_self, sub_eq_zero] using (V.four j h).lane.inCell v hv
    next _ =>
      have hv' : v = 0 := by simpa only [Submodule.mem_bot] using hv
      rw [hv']
      exact H.zero_mem
  have hm (m : ℕ) : V.largeSpace j m ≤ H := by
    intro v hv
    rw [largeSpace] at hv
    split at hv
    next h =>
      change (A - 1) v = 0
      simpa only [sub_apply, one_apply_eq_self, sub_eq_zero] using (V.large j m h.1 h.2).lane.inCell v hv
    next _ =>
      have hv' : v = 0 := by simpa only [Submodule.mem_bot] using hv
      rw [hv']
      exact H.zero_mem
  have hspace : V.space j ≤ H := Submodule.topologicalClosure_minimal _
    (sup_le h4 (iSup_le hm)) hH
  apply ContinuousLinearMap.ext
  intro v
  have hv : V.R j v ∈ H := hspace ((V.space j).orthogonalProjectionOnto v).property
  change (A - 1) (V.R j v) = 0 at hv
  simpa only [sub_apply, one_apply_eq_self, sub_eq_zero, mul_apply_eq_comp, Function.comp_apply] using hv

theorem Data.zero_below (V : Data x M ϑ) (j : ℕ) (hj : M.edge j < V.blocks.Eres) :
    V.R j = 0 := by
  have h : ¬V.blocks.active j := not_le.mpr hj
  have hs : V.space j = ⊥ := by simp [space, fourSpace, largeSpace, h]
  apply ContinuousLinearMap.ext
  intro v
  have hv : V.R j v ∈ V.space j := ((V.space j).orthogonalProjectionOnto v).property
  rw [hs] at hv
  simpa only [Submodule.mem_bot, zero_apply] using hv

end QG.Canonical.CellReserve
