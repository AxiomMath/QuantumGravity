import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAssembly
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve
import QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection

/-! The bounded physical shell trial on the registered coarse and fine mesh. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel Recognition Spectral Canonical Canonical.RadialDelay Canonical.UpperClock
open Scattering QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum)
open BindingSourceBundle (InternalFibre MomentumBundle)
open private trialEvent_commutes_vacuum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private fittedCellEvent_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve
open private coarseTrialEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private fittedRegion_measurable fittedRegion_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}
  {scale price : ℝ} {C : ℕ → Op x.H}

/-- The specified upper endpoint of a registered coarse row in physical energy units. -/
def registeredShellCoarseEdge (c : Constants) (B : CellReserve.Blocks M) (i : ℕ) : ℝ :=
  c.mass * CellReserve.coarseEdge B.firstPower i

/-- Each registered coarse endpoint is a literal endpoint of the given fine mesh. -/
theorem registeredShellCoarseEdge_mem_fineEdges (c : Constants) (B : CellReserve.Blocks M)
    (i : ℕ) : registeredShellCoarseEdge c B i ∈ range (fun j => c.mass * M.edge j) := by
  obtain ⟨j, hj⟩ := B.coarseBoundaries i
  exact ⟨j, congrArg (fun t : ℝ => c.mass * t) hj⟩

private theorem registeredShellCoarseEdge_pos (c : Constants) (B : CellReserve.Blocks M) (i : ℕ) :
    0 < registeredShellCoarseEdge c B i := by
  unfold registeredShellCoarseEdge CellReserve.coarseEdge
  exact mul_pos (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)) (zpow_pos (by norm_num) _)

private theorem registeredShellCoarseEdge_succ (c : Constants) (B : CellReserve.Blocks M)
    (i : ℕ) : registeredShellCoarseEdge c B (i+1) = 8 * registeredShellCoarseEdge c B i := by
  unfold registeredShellCoarseEdge CellReserve.coarseEdge
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_one]
  ring

private theorem registeredShellCoarseEdge_tendsto (c : Constants) (B : CellReserve.Blocks M) :
    Tendsto (registeredShellCoarseEdge c B) atTop atTop := by
  let initial := c.mass * (8 : ℝ) ^ B.firstPower
  have hInitial : 0 < initial :=
    mul_pos (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)) (zpow_pos (by norm_num) _)
  have hPower : Tendsto (fun i : ℕ => (8 : ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [hPower.eventually (eventually_ge_atTop (t / initial))] with i hi
  unfold registeredShellCoarseEdge CellReserve.coarseEdge
  rw [zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_natCast, ← mul_assoc, mul_comm]
  exact (div_le_iff₀ hInitial).mp hi

private theorem registeredShellFineEdge_pos (c : Constants) (M : UpperMesh) (i : ℕ) :
    0 < c.mass * M.edge i := by
  exact mul_pos (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity))
    (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le i)))

/-- The second-row measures and their common clipped physical joint resolution on the
registered mesh. The coefficients and the row decisions occur in the model itself. -/
structure RegisteredShellFineTrial
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (S : TrialShellBounds x.F.energy C scale price) where
  firstCoefficient : ℕ → ℝ
  secondCoefficient : ℕ → ℝ
  rows : FixedRowHilbertSum x.H
  joint : Spectral x.H Four
  rowJoint : ∀ i : Option ℕ, Spectral (rows.block i) Four
  exhausts : rows.fixed = 1
  decisions : rows.row = coarseTrialRow (fun i =>
    coarseRoundedTrialCut x (registeredShellCoarseEdge_pos c V.blocks i)
      (S.compression_selfAdjoint (32 * registeredShellCoarseEdge c V.blocks i)) (firstCoefficient i))
  energySupport : ∀ i, x.F.energy.P (Iio (2 * registeredShellCoarseEdge c V.blocks i)) *
    rows.row i = rows.row i
  firstChoice : ∀ i, let b := registeredShellCoarseEdge c V.blocks i
    let K := S.compression (32*b)
    0 < firstCoefficient i ∧ ‖(firstCoefficient i : ℂ) • (K * K)‖ ≤ Real.exp (-b) ∧
      (boundedSpectrum (coarseTrialEnergy x b K (firstCoefficient i))
        (coarseTrialEnergy_selfAdjoint x (registeredShellCoarseEdge_pos c V.blocks i)
          (S.compression_selfAdjoint (32*b)) (firstCoefficient i))).P {b} = 0
  secondBudget : ∀ i, 0 < secondCoefficient i ∧
    ‖(secondCoefficient i : ℂ) • secondTrialGram (rows.row i)
      (coarseFreeEnergy x (registeredShellCoarseEdge c V.blocks i))
      (S.compression (32 * registeredShellCoarseEdge c V.blocks i))‖ ≤
      Real.exp (-registeredShellCoarseEdge c V.blocks i)
  secondEnergy : ∀ i U, MeasurableSet U → (rowJoint i).P (Prod.fst ⁻¹' U) =
    (boundedSpectrum
      (shellSecondTrialRow x S rows (registeredShellCoarseEdge c V.blocks)
        (registeredShellCoarseEdge_pos c V.blocks) secondCoefficient i)
      (shellSecondTrialRow_selfAdjoint x S rows (registeredShellCoarseEdge c V.blocks)
        (registeredShellCoarseEdge_pos c V.blocks) secondCoefficient i)).P U
  rawAtoms : ∀ i j,
    (rowJoint (some i)).P (Prod.fst ⁻¹' {registeredShellCoarseEdge c V.blocks j}) = 0 ∧
    (rowJoint (some i)).P (Prod.fst ⁻¹' {c.mass * M.edge j}) = 0
  spatial : ∀ B : Set Space3, MeasurableSet B →
    joint.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)
  reducesActive : ∀ B, MeasurableSet B → Commute A.active (joint.P B)
  outside : ∀ B, MeasurableSet B →
    joint.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active)
  activeEvent : ∀ (i : ℕ) B, MeasurableSet B → ∀ v,
    rows.coordinates (joint.P B (A.active v)) (some i) =
      (rowJoint (some i)).P (coarseRowTrialCharge (registeredShellCoarseEdge c V.blocks) i ⁻¹' B)
        (rows.coordinates (A.active v) (some i))

/-- The published physical shell assembly supplies the registered trial with
a sufficient first coarse endpoint and the original shell commutations. -/
theorem exists_registeredShellFineTrial
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (S : TrialShellBounds x.F.energy C scale price)
    (hStart : 16 ≤ registeredShellCoarseEdge c V.blocks 0) (hPrice : price ≤ 1/200)
    (hActive : ∀ k, Commute (C k) A.active)
    (hSpatial : ∀ k B, MeasurableSet B → Commute (C k) (x.F.charge.P (Prod.snd ⁻¹' B))) :
    Nonempty (RegisteredShellFineTrial (d := d) (V := V) A S) := by
  let b := registeredShellCoarseEdge c V.blocks
  have hStep (i : ℕ) : b (i+1) = 8 * b i := registeredShellCoarseEdge_succ c V.blocks i
  have hLarge (i : ℕ) : 16 ≤ b i := by
    induction i with
    | zero => exact hStart
    | succ i hi => rw [hStep]; linarith
  have hSep (i : ℕ) : 2 * b i ≤ b (i+1) / 2 := by
    rw [hStep]
    linarith [hLarge i]
  obtain ⟨s₀, s₁, D, J, R, hFixed, hRows, hSupport, hFirst, hSecond, hEnergy,
    hMom, hActive', hOutside, hEvent⟩ :=
    exists_shellRoundedTrialSpectrum_noPhysicalAtoms x A S b (fun i => c.mass * M.edge i)
      hLarge (registeredShellFineEdge_pos c M) hSep (registeredShellCoarseEdge_tendsto c V.blocks)
      hPrice hActive hSpatial
  exact ⟨⟨s₀, s₁, D, J, R, hFixed, hRows, hSupport, hFirst, fun i => ⟨(hSecond i).1, (hSecond i).2.1⟩,
    hEnergy, fun i j => (hSecond i).2.2 j, hMom, hActive', hOutside, hEvent⟩⟩

/-- The cell of the very same clipped resolution fixes the registered
four-particle reserve, as a global operator on the physical Fock space. -/
theorem RegisteredShellFineTrial.fixes_fourReserve {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C scale price}
    (T : RegisteredShellFineTrial (d := d) (V := V) A S) (j : ℕ) :
    fittedCell T.joint M j * V.R4 j = V.R4 j :=
  fittedCell_fourReserve_of_outside A V T.joint T.outside j

/-- The original registered normalized cell cuts coincide with the physical joint
thresholds used for the scattering row tests. -/
theorem RegisteredShellFineTrial.fineCell_physicalEdges {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C scale price}
    (T : RegisteredShellFineTrial (d := d) (V := V) A S) (j : ℕ) :
    fittedCell T.joint M j =
      T.joint.P {p | max p.1 ‖p.2‖ ∈ Ico (c.mass * M.edge j) (c.mass * M.edge (j+1))} := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  unfold fittedCell
  congr 1
  ext p
  change (M.edge j ≤ max p.1 ‖p.2‖ / c.mass ∧ max p.1 ‖p.2‖ / c.mass < M.edge (j+1)) ↔
    (c.mass * M.edge j ≤ max p.1 ‖p.2‖ ∧ max p.1 ‖p.2‖ < c.mass * M.edge (j+1))
  rw [le_div_iff₀ hm, div_lt_iff₀ hm, mul_comm (M.edge j), mul_comm (M.edge (j+1))]

/-- The same clipped physical resolution has a fine fibre field that fixes
the entire eligible four-particle reserve in every axial and parity class. -/
theorem RegisteredShellFineTrial.exists_fineFibre {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C scale price}
    (T : RegisteredShellFineTrial (d := d) (V := V) A S) (j : ℕ) :
    ∃ L : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ v, StronglyMeasurable (fun P => L P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (L P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x
        (trialPositiveRestrict x (fittedCell T.joint M j)
          (trialEvent_commutes_vacuum x A T.joint T.outside
            (fittedCellEvent_measurable c M j))) u =ᵐ[volume] fun P => L P (u P)) ∧
      (∀ᵐ P : Space3 ∂volume, CellReserve.eligible c M j P → ∀ s odd,
        L P * fourReserveSpanProjection c M ϑ j s odd P =
          fourReserveSpanProjection c M ϑ j s odd P) :=
  exists_installedFineReserveFibre x A T.joint T.outside T.spatial M ϑ j

private theorem fittedProjection_absorbs_active
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) :
    fittedProjection d V A * A.active = A.active := by
  apply ContinuousLinearMap.ext
  intro v
  change fittedProjection d V A (A.active v) = A.active v
  apply wave_extensionality x.F
  intro n
  filter_upwards [fittedProjection_wave d V A n (A.active v)] with k h
  simpa only [← mul_apply_eq_comp, A.projection.2, ite_self] using h

/-- The physical fitted carrier reduces the new joint resolution. Its
active part reduces the trial by construction and the complementary
part has the original multiplication spectrum. -/
theorem RegisteredShellFineTrial.reduces_fittedProjection
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C scale price}
    (T : RegisteredShellFineTrial (d := d) (V := V) A S) {B : Set Four} (hB : MeasurableSet B) :
    Commute (fittedProjection d V A) (T.joint.P B) := by
  let X := fittedProjection d V A
  let Y := A.active
  let E := T.joint.P B
  let Q := x.F.charge.P B
  have hXY : X * Y = Y := fittedProjection_absorbs_active A
  have hYX : Y * X = Y := by
    have h := congrArg star hXY
    rwa [star_mul, (fittedProjection_projection d V A).1.star_eq, A.projection.1.star_eq] at h
  have hXQ : Commute X Q :=
    CellRegion.shellSetProjection_charge x _ (fittedRegion_measurable d V A) (fittedRegion_perm d V A) hB
  have hYE : Commute Y E := T.reducesActive B hB
  have hOutside : E * (1 - Y) = Q * (1 - Y) := T.outside B hB
  have hActive : X * (E * Y) = (E * Y) * X := by
    rw [← hYE.eq, ← mul_assoc X Y E, hXY, hYE.eq, mul_assoc E Y X, hYX]
  have hInactive : X * (E * (1 - Y)) = (E * (1 - Y)) * X := by
    have hY : Commute X Y := hXY.trans hYX.symm
    have h' : Commute X (1 - Y) := (Commute.one_right X).sub_right hY
    rw [hOutside, ← mul_assoc X Q _, hXQ.eq, mul_assoc Q X _, h'.eq, ← mul_assoc]
  show X * E = E * X
  rw [show E = E * Y + E * (1 - Y) by noncomm_ring, mul_add, add_mul, hActive, hInactive]

/-- Use the constructed spectrum as the actual `flat` of the upper fit.
The physical polar map supplies its real symmetry, complement and cell
identities on that same resolution, and both free ends. -/
def RegisteredShellFineTrial.fit
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C scale price}
    (T : RegisteredShellFineTrial (d := d) (V := V) A S)
    (hFloor : 1 ≤ V.blocks.Eres)
    (hSlow : ∀ r ≥ V.blocks.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (U : Unitary x.H x.H) (hReal : x.θ.boundary.symmetry.equivariant U)
    (hSupport : ∀ v, U (v - fittedProjection d V A v) = v - fittedProjection d V A v)
    (hMatching : ∀ j v, U (fittedCell T.joint M j v) = cellProjection x M j (U v))
    (hEnds : RadialGroup.trivialEnds x U) : Fit d V where
  region := A
  X := fittedProjection d V A
  projection := fittedProjection_projection d V A
  union := fittedProjection_wave d V A
  excludes := fittedProjection_excludes d V A hFloor hSlow
  reserve := fittedProjection_reserve d V A
  flat := T.joint
  spatial := T.spatial
  outside := T.outside
  reduces := fun _ h => T.reduces_fittedProjection h
  map := U
  realMap := hReal
  support := hSupport
  matching := hMatching
  ends := hEnds

end QG.Scalar.Integration
