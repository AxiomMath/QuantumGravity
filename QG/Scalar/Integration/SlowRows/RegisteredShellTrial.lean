import QG.Scalar.Integration.SlowRows.RegisteredRoundedTrialEnds
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial

/-! Exact shell-compressed boundaries and the installed joint-cut match. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Recognition Boson
open Canonical Canonical.RadialDelay Canonical.RadialGroup Canonical.UpperClock
open Scattering

open private TrialShellBounds.cutoffIndex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
open private coarseSpatialCut_commutes_multiplier coarseSpatialCut_projection coarseSpatialCut_freeEnergy
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseLower coarseMiddle from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
open private roundedTrialCut_factors from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding
open private boundedSub bbSub from QG.Spectral.Continuous
open private RoundedTrialBoundary.ends edgeEnergy_pos fittedClass
  from QG.Scalar.Integration.SlowRows.RegisteredRoundedTrialEnds

variable {c : Constants} {x : Realized c} {scale price : ℝ} {C : ℕ → Op x.H}
  (D : TrialShellBounds x.F.energy C scale price)

/-- The finite index set used by the exact scattering compression at this edge. -/
def coarseBoundaryShells (b : ℝ) : Finset ℕ :=
  Finset.range (TrialShellBounds.cutoffIndex D (32*b))

/-- The shell with both incident energies restricted to the scattering boundary cap on the
actual Fock space. -/
def coarseBoundaryShell (x : Realized c) (C : ℕ → Op x.H) (b : ℝ) (k : ℕ) : Op x.H :=
  x.F.energy.P (Iic (32*b)) * C k * x.F.energy.P (Iic (32*b))

/-- Only the compressed summands at this edge need the two local laws. -/
structure ShellBoundaryTests (D : TrialShellBounds x.F.energy C scale price) (b : ℝ) : Prop where
  spatial : ∀ k ∈ coarseBoundaryShells D b,
    Commute (coarseBoundaryShell x C b k) (coarseSpatialCut x b)
  dispersion : ∀ k ∈ coarseBoundaryShells D b,
    CellFrame.decaysOnFree x (coarseBoundaryShell x C b k)

/-- Local tests of the original shell rows suffice, since the physical
energy cap commutes with spatial cuts and free time. -/
theorem shellBoundaryTests_of_shells (b : ℝ)
    (hsp : ∀ k ∈ coarseBoundaryShells D b, Commute (C k) (coarseSpatialCut x b))
    (hdis : ∀ k ∈ coarseBoundaryShells D b, CellFrame.decaysOnFree x (C k)) :
    ShellBoundaryTests D b := by
  let P := x.F.energy.P (Iic (32*b))
  have hp : Commute P (coarseSpatialCut x b) := by
    change Commute (x.F.energy.P (Iic (32*b))) _
    rw [← boundedInd _ measurableSet_Iic]
    exact (coarseSpatialCut_commutes_multiplier x b (indBB measurableSet_Iic)).symm
  refine ⟨fun k hk => (hp.mul_left (hsp k hk)).mul_left hp, fun k hk out v => ?_⟩
  have hl := (P.continuous.tendsto 0).comp (hdis k hk out (P v))
  rw [map_zero] at hl
  apply hl.congr
  intro t
  change P (C k (x.F.free t (P v))) = P (C k (P (x.F.free t v)))
  rw [show P (x.F.free t v) = x.F.free t (P v) from
    delayFreeCommutation_of_energyProjection x measurableSet_Iic t v]

/-- The rounded boundary has interaction equal to the finite double compression. -/
def shellRoundedBoundary (b : ℝ) (hb : 0 < b) (s : ℝ) (h : ShellBoundaryTests D b) :
    RoundedTrialBoundary x b where
  positive := hb
  interaction := D.compression (32*b)
  symmetric := D.compression_selfAdjoint (32*b)
  perturbation := s
  spatial := Commute.sum_left _ _ _ h.spatial
  decay := by
    intro out v
    have ht := tendsto_finsetSum (coarseBoundaryShells D b) (fun k hk => h.dispersion k hk out v)
    simpa only [TrialShellBounds.compression, coarseBoundaryShells, coarseBoundaryShell,
      sum_apply, Finset.sum_const_zero] using ht

/-- The boundary interaction is the compression of the actual strongly
summed shell interaction on the original free energy graph. -/
theorem shellRoundedBoundary_interaction_apply (b : ℝ) (hb : 0 < b) (s : ℝ)
    (h : ShellBoundaryTests D b) (v : x.H.E) :
    (shellRoundedBoundary D b hb s h).interaction v =
      x.F.energy.P (Iic (32*b))
        (D.interaction ⟨x.F.energy.P (Iic (32*b)) v, (coarseFreeEnergy_graph x hb v).choose⟩) :=
  coarseShellCompression_eq x D hb v

/-- The same compression acts as the whole shell interaction on
incident columns below (8b), where the two-sided shell support
guarantees that the (32b) output cap is inactive. -/
theorem shellRoundedBoundary_interaction_low (b : ℝ) (hb : 0 < b) (s : ℝ)
    (h : ShellBoundaryTests D b) (v : x.F.energy.operator.domain)
    (hv : x.F.energy.P (Iic (8*b)) v = (v : x.H.E)) :
    (shellRoundedBoundary D b hb s h).interaction v = D.interaction v :=
  D.compression_eq_interaction (by linarith) (by linarith) v hv

/-- On the incident rounding band the bounded trial uses the original
free energy and both applications of the original shell interaction. -/
theorem shellRoundedBoundary_trialEnergy_low (b : ℝ) (hb : 0 < b) (s : ℝ)
    (h : ShellBoundaryTests D b) (v : x.F.energy.operator.domain)
    (hv : x.F.energy.P (Iic (2*b)) v = (v : x.H.E)) :
    ∃ w : x.F.energy.operator.domain, (w : x.H.E) = D.interaction v ∧
      coarseTrialEnergy x b (shellRoundedBoundary D b hb s h).interaction s v =
        x.F.energy.operator v + D.interaction v + (s : ℂ) • D.interaction w := by
  have hfixed (L : ℝ) (hL : 2*b ≤ L) : x.F.energy.P (Iic L) v = (v : x.H.E) := by
    have hp : x.F.energy.P (Iic L) * x.F.energy.P (Iic (2*b)) = x.F.energy.P (Iic (2*b)) := by
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_right.mpr (Iic_subset_Iic.mpr hL)]
    have he := DFunLike.congr_fun hp (v : x.H.E)
    change x.F.energy.P (Iic L) (x.F.energy.P (Iic (2*b)) v) = x.F.energy.P (Iic (2*b)) v at he
    rwa [hv] at he
  have hP : x.F.energy.P (Iic (8*b)) (D.interaction v) = D.interaction v :=
    D.interaction_support (by linarith) v hv
  have hdom := (coarseFreeEnergy_graph x (b := b/4) (by linarith) (D.interaction v)).choose
  rw [show (32 : ℝ) * (b/4) = 8*b by ring, hP] at hdom
  let w : x.F.energy.operator.domain := ⟨D.interaction v, hdom⟩
  let U := shellRoundedBoundary D b hb s h
  have hC : U.interaction v = D.interaction v :=
    shellRoundedBoundary_interaction_low D b hb s h v (hfixed _ (by linarith))
  have hCw : U.interaction w = D.interaction w :=
    shellRoundedBoundary_interaction_low D b hb s h w hP
  have hC₂ : (U.interaction * U.interaction) v = D.interaction w :=
    (congrArg U.interaction hC).trans hCw
  have hfree := coarseFreeEnergy_graph x hb (v : x.H.E)
  rw [hfixed (32*b) (by linarith)] at hfree
  have hE := QG.Spectral.graphUnique hfree (show Graph x.F.energy.operator v (x.F.energy.operator v)
    from ⟨v.property, rfl⟩)
  refine ⟨w, rfl, ?_⟩
  change coarseFreeEnergy x b v + U.interaction v +
    (s : ℂ) • (U.interaction * U.interaction) v = _
  rw [hE, hC, hC₂]

/-- The two signed limits use this exact boundary on every column. -/
theorem shellRoundedBoundary_ends (b : ℝ) (hb : 0 < b) (s : ℝ)
    (h : ShellBoundaryTests D b) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (shellRoundedBoundary D b hb s h).cut t v)
      (times out) (𝓝 (x.F.energy.P (Iio b) v)) :=
  RoundedTrialBoundary.ends (shellRoundedBoundary D b hb s h) out v

/-- Rounding preserves the physical spatial cutoff on the shell boundary. -/
theorem shellRoundedBoundary_spatial_support (b : ℝ) (hb : 0 < b) (s : ℝ)
    (h : ShellBoundaryTests D b) :
    (shellRoundedBoundary D b hb s h).cut * coarseSpatialCut x b =
      (shellRoundedBoundary D b hb s h).cut := by
  let U := shellRoundedBoundary D b hb s h
  let L := coarseLower x b
  let M := coarseMiddle x b
  let P := x.F.energy.P (Iio b)
  let S := coarseSpatialCut x b
  let J := coarseTrialJointCut x hb U.symmetric s
  let T := L + M * J * M
  have hLP : L * P = L := by
    change x.F.energy.P (Iio (b/2)) * x.F.energy.P (Iio b) = _
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iio,
      inter_eq_left.mpr (Iio_subset_Iio (by linarith))]
    rfl
  have hLS : L * S = L := by
    calc
      _ = (L * P) * S := by rw [hLP]
      _ = _ := by rw [mul_assoc, coarseSpatialCut_freeEnergy, hLP]
  have hS := coarseSpatialCut_projection x b
  have hJS : J * S = J := by
    change (coarseTrialEnergyCut x hb U.symmetric s * S) * S = _
    rw [mul_assoc, hS.2]
    rfl
  have hMS : Commute M S := by
    change Commute (x.F.energy.P (Ico (b/2) (2*b))) S
    rw [← boundedInd _ measurableSet_Ico]
    exact (coarseSpatialCut_commutes_multiplier x b (indBB measurableSet_Ico)).symm
  have hT : IsSelfAdjoint T := by
    have hL : IsSelfAdjoint L := x.F.energy.symm _ measurableSet_Iio
    have hM : IsSelfAdjoint M := x.F.energy.symm _ measurableSet_Ico
    have hJ : IsSelfAdjoint J := (coarseTrialJointCut_projection x hb U.symmetric s U.spatial).1
    change star T = T
    simp only [T, star_add, star_mul, hL.star_eq, hM.star_eq, hJ.star_eq, mul_assoc]
  have hTS : T * S = T := by
    dsimp only [T]
    rw [add_mul, hLS, mul_assoc (M * J) M S, hMS.eq,
      ← mul_assoc (M * J) S M, mul_assoc M J S, hJS]
  obtain ⟨G, _, hG, _⟩ := roundedTrialCut_factors T hT
  change roundedTrialCut T * S = roundedTrialCut T
  rw [hG, mul_assoc, hTS]

section Installed

variable {M : UpperMesh} {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}
  (F : Fit d V)

/-- The installed cumulative joint test uses the clipped physical
energy and strict momentum inequality at the same edge. -/
def installedUpperJointCut (b : ℝ) : Op x.H :=
  F.flat.P {p | max p.1 ‖p.2‖ < b}

/-- The installed joint cut has the literal spatial factor, by the spatial law of the
installed fit and its joint spectral resolution. -/
theorem installedUpperJointCut_factor (b : ℝ) :
    installedUpperJointCut F b =
      F.flat.P (Prod.fst ⁻¹' Iio b) * coarseSpatialCut x b := by
  let Q : Set Space3 := {p | ‖p‖ < b}
  have hQ : MeasurableSet Q := measurableSet_lt continuous_norm.measurable measurable_const
  have hset : {p : Four | max p.1 ‖p.2‖ < b} = (Prod.fst ⁻¹' Iio b) ∩ (Prod.snd ⁻¹' Q) := by
    ext p
    change max p.1 ‖p.2‖ < b ↔ p.1 < b ∧ ‖p.2‖ < b
    exact max_lt_iff
  rw [installedUpperJointCut, hset, F.flat.inter _ _ (measurable_fst measurableSet_Iio)
    (measurable_snd hQ), F.spatial Q hQ]
  rfl

/-- The installed half-open fitted cell is the difference of its two
strict cumulative joint cuts. -/
theorem installedFittedCell_eq_sub (j : ℕ) :
    fittedCell F.flat M j =
      installedUpperJointCut F (c.mass * M.edge (j+1)) -
        installedUpperJointCut F (c.mass * M.edge j) := by
  let f (p : Four) := max p.1 ‖p.2‖
  let a := c.mass * M.edge j
  let b := c.mass * M.edge (j+1)
  have mf : Measurable f := measurable_fst.max measurable_snd.norm
  have hab : a ≤ b :=
    mul_le_mul_of_nonneg_left (M.ordered.monotone (by omega)) (delayMass_pos c).le
  have hcell : {p : Four | max p.1 ‖p.2‖ / c.mass ∈ M.cell j} = f ⁻¹' Ico a b := by
    ext p
    change (M.edge j ≤ f p / c.mass ∧ f p / c.mass < M.edge (j+1)) ↔ (a ≤ f p ∧ f p < b)
    rw [le_div_iff₀ (delayMass_pos c), div_lt_iff₀ (delayMass_pos c), mul_comm (M.edge j),
      mul_comm (M.edge (j+1))]
  have hA : MeasurableSet (f ⁻¹' Iio a) := measurableSet_Iio.preimage mf
  have hB : MeasurableSet (f ⁻¹' Iio b) := measurableSet_Iio.preimage mf
  have hAB : MeasurableSet (f ⁻¹' Ico a b) := measurableSet_Ico.preimage mf
  rw [fittedCell, hcell]
  change F.flat.P (f ⁻¹' Ico a b) = F.flat.P (f ⁻¹' Iio b) - F.flat.P (f ⁻¹' Iio a)
  rw [← boundedInd _ hAB, ← boundedInd _ hA, ← boundedInd _ hB]
  ext v : 1
  rw [sub_apply, ← boundedSub _ (indBB hB) (indBB hA)]
  apply boundedCongr _ (indBB hAB) (bbSub (indBB hB) (indBB hA))
  filter_upwards with p
  change ind (Ico a b) (f p) = ind (Iio b) (f p) - ind (Iio a) (f p)
  by_cases ha : f p < a
  · have hb : f p < b := ha.trans_le hab
    simp [ind, ha, hb, not_le.mpr ha]
  · by_cases hb : f p < b <;> simp [ind, ha, hb, le_of_not_gt ha]

/-- The exact identification needed by the cell consumer is equality
of the two edge discrepancies after restricting to the installed fitted
carrier and count class. Exact matching at both edges implies it. -/
theorem installedUpperCell_match_iff (j : ℕ) (r : Option ℕ) (lower upper : Op x.H) :
    let K := F.X * upperCountClass x V.blocks j r
    K * fittedCell F.flat M j = K * (upper - lower) ↔
      K * (installedUpperJointCut F (c.mass * M.edge (j+1)) - upper) =
        K * (installedUpperJointCut F (c.mass * M.edge j) - lower) := by
  intro K
  rw [installedFittedCell_eq_sub F j]
  simp only [mul_sub]
  constructor
  · intro h
    calc
      _ = (K * installedUpperJointCut F (c.mass * M.edge (j+1)) -
            K * installedUpperJointCut F (c.mass * M.edge j)) -
          (K * upper - K * lower) +
          (K * installedUpperJointCut F (c.mass * M.edge j) - K * lower) := by abel
      _ = _ := by rw [h, sub_self, zero_add]
  · intro h
    calc
      _ = (K * installedUpperJointCut F (c.mass * M.edge (j+1)) - K * upper) -
          (K * installedUpperJointCut F (c.mass * M.edge j) - K * lower) +
          (K * upper - K * lower) := by abel
      _ = _ := by rw [h, sub_self, zero_add]

end Installed

/-- The scattering boundary at the literal physical edge of the registered mesh. -/
def registeredShellBoundary (M : UpperMesh) (i : ℕ) (s : ℝ)
    (h : ShellBoundaryTests D (c.mass * M.edge i)) :
    RoundedTrialBoundary x (c.mass * M.edge i) :=
  shellRoundedBoundary D _ (edgeEnergy_pos M i) s h

section Registered

variable {M : UpperMesh} {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}
  (F : Fit d V)

/-- The two exact shell boundaries provide the registered scattering estimate once their
installed joint discrepancy agrees on the class. -/
def registeredShellRoundedCell (j : ℕ) (r : Option ℕ) (sLower sUpper : ℝ)
    (hLower : ShellBoundaryTests D (c.mass * M.edge j))
    (hUpper : ShellBoundaryTests D (c.mass * M.edge (j+1)))
    (hmatch :
      let K := F.X * upperCountClass x V.blocks j r
      K * (installedUpperJointCut F (c.mass * M.edge (j+1)) -
        (registeredShellBoundary D M (j+1) sUpper hUpper).cut) =
      K * (installedUpperJointCut F (c.mass * M.edge j) -
        (registeredShellBoundary D M j sLower hLower).cut)) :
    RegisteredRoundedCell F j r where
  lower := registeredShellBoundary D M j sLower hLower
  upper := registeredShellBoundary D M (j+1) sUpper hUpper
  cell_eq := (installedUpperCell_match_iff F j r _ _).mpr hmatch

end Registered

end QG.Scalar.Integration
