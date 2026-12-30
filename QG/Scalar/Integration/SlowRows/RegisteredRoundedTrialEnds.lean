import QG.Scalar.Integration.SlowRows.RegisteredUpperReference
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
import QG.Scalar.Scattering.Reserves.ReserveDataDecay
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Signed limits of the rounded trial on a registered upper cell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson Recognition QG.Approximation
open Canonical Canonical.RadialDelay Canonical.RadialGroup Canonical.UpperClock
open Scattering

open private boundedSub bbSub from QG.Spectral.Continuous
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private reserve_absorb reserveProjection projection_absorb_right fitted_projection_eq
  trialClassCell freeClassCell from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
open private CellReserve.Data.spaceComplete from QG.Canonical.CellReserve
open private coarseLower coarseMiddle from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
open private roundedTrialCut_factors from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding
open private delay_cell_edges_pos from QG.Scalar.Scattering.Delay.DelayGraphLimits

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}

/-- The perturbation used in the rounded physical boundary cut, with the
same spatial cone cut in its projection and its signed end limits. -/
structure RoundedTrialBoundary (x : Realized c) (b : ℝ) where
  positive : 0 < b
  interaction : Op x.H
  symmetric : IsSelfAdjoint interaction
  perturbation : ℝ
  spatial : Commute interaction (coarseSpatialCut x b)
  decay : CellFrame.decaysOnFree x interaction

def RoundedTrialBoundary.cut {b : ℝ} (D : RoundedTrialBoundary x b) : Op x.H :=
  coarseRoundedTrialCut x D.positive D.symmetric D.perturbation

private theorem RoundedTrialBoundary.ends {b : ℝ} (D : RoundedTrialBoundary x b)
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x D.cut t v) (times out) (𝓝 (x.F.energy.P (Iio b) v)) :=
  coarseRoundedTrialCut_free x D.positive D.symmetric D.perturbation
    (coarseTrialJointCut_projection x D.positive D.symmetric D.perturbation D.spatial).1
    D.decay out v

private theorem energyProjection_absorbs {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S ⊆ T) :
    x.F.energy.P T * x.F.energy.P S = x.F.energy.P S := by
  rw [← x.F.energy.inter _ _ hT hS, inter_eq_right.mpr h]

private theorem nonnegative_Iio (b : ℝ) :
    x.F.energy.P (Iio b) = x.F.energy.P (Ico 0 b) := by
  rw [← boundedInd _ measurableSet_Iio, ← boundedInd _ measurableSet_Ico]
  ext v : 1
  apply boundedCongr _ (indBB measurableSet_Iio) (indBB measurableSet_Ico)
  filter_upwards [positiveAE (fockEnergy_nonnegative x.F) v] with e he
  by_cases heb : e < b <;> simp [ind, heb, he]

private theorem RoundedTrialBoundary.support {b : ℝ} (D : RoundedTrialBoundary x b)
    {B : ℝ} (hB : 2*b ≤ B) : x.F.energy.P (Icc 0 B) * D.cut = D.cut := by
  let T := coarseLower x b + coarseMiddle x b *
    coarseTrialJointCut x D.positive D.symmetric D.perturbation * coarseMiddle x b
  let P := x.F.energy.P (Iio (2*b))
  have hL : IsSelfAdjoint (coarseLower x b) := x.F.energy.symm _ measurableSet_Iio
  have hF : IsSelfAdjoint (coarseMiddle x b) := x.F.energy.symm _ measurableSet_Ico
  have hC := (coarseTrialJointCut_projection x D.positive D.symmetric D.perturbation D.spatial).1
  have hT : IsSelfAdjoint T := by
    change star T = T
    simp only [T, star_add, star_mul, hL.star_eq, hF.star_eq, hC.star_eq, mul_assoc]
  have hLP : coarseLower x b * P = coarseLower x b := by
    change x.F.energy.P (Iio (b/2)) * x.F.energy.P (Iio (2*b)) = _
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iio,
      inter_eq_left.mpr (Iio_subset_Iio (by linarith [D.positive]))]
    rfl
  have hFP : coarseMiddle x b * P = coarseMiddle x b := by
    change x.F.energy.P (Ico (b/2) (2*b)) * x.F.energy.P (Iio (2*b)) = _
    rw [← x.F.energy.inter _ _ measurableSet_Ico measurableSet_Iio,
      inter_eq_left.mpr (fun _ he => he.2)]
    rfl
  have hTP : T * P = T := by
    simp only [T, add_mul, mul_assoc, hLP, hFP]
  obtain ⟨J, _, hJ, _⟩ := roundedTrialCut_factors T hT
  have hRP : D.cut * P = D.cut := by
    change roundedTrialCut T * P = roundedTrialCut T
    rw [hJ, mul_assoc, hTP]
  have hcut : IsSelfAdjoint D.cut := by
    change IsSelfAdjoint (cfc _ T)
    exact cfc_predicate _ T
  have hPS := x.F.energy.symm (Iio (2*b)) measurableSet_Iio
  have hPR : P * D.cut = D.cut := by
    have hs : star (D.cut * P) = star D.cut := congrArg star hRP
    change star P = P at hPS
    rw [star_mul, hPS, hcut.star_eq] at hs
    exact hs
  have hcap : x.F.energy.P (Icc 0 B) * P = P := by
    dsimp only [P]
    rw [nonnegative_Iio]
    exact energyProjection_absorbs measurableSet_Ico measurableSet_Icc
      (fun _ he => ⟨he.1, he.2.le.trans hB⟩)
  rw [← hPR, ← mul_assoc, hcap]

private theorem edgeEnergy_pos (M : UpperMesh) (j : ℕ) : 0 < c.mass * M.edge j :=
  mul_pos (delayMass_pos c) (delay_cell_edges_pos M j)

private theorem cellProjection_eq_sub (j : ℕ) :
    cellProjection x M j =
      x.F.energy.P (Iio (c.mass * M.edge (j+1))) - x.F.energy.P (Iio (c.mass * M.edge j)) := by
  let a := c.mass * M.edge j
  let b := c.mass * M.edge (j+1)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (M.ordered.monotone (by omega)) (delayMass_pos c).le
  change x.F.energy.P (cellEvent c M j) = x.F.energy.P (Iio b) - x.F.energy.P (Iio a)
  rw [cellEvent_eq_Ico, ← boundedInd _ measurableSet_Ico,
    ← boundedInd _ measurableSet_Iio, ← boundedInd _ measurableSet_Iio]
  ext v : 1
  rw [sub_apply, ← boundedSub _ (indBB measurableSet_Iio) (indBB measurableSet_Iio)]
  apply boundedCongr _ (indBB measurableSet_Ico)
    (bbSub (indBB measurableSet_Iio) (indBB measurableSet_Iio))
  filter_upwards with e
  change ind (Ico a b) e = ind (Iio b) e - ind (Iio a) e
  by_cases hea : e < a
  · have heb : e < b := hea.trans_le hab
    simp [ind, hea, heb, not_le.mpr hea]
  · by_cases heb : e < b <;> simp [ind, hea, heb, le_of_not_gt hea]

variable (F : Fit d V)

private def fittedClass (j : ℕ) (r : Option ℕ) : Op x.H :=
  F.X * upperCountClass x V.blocks j r

/-- The fixed free class and cell before subtracting its physical reserve. -/
def registeredUpperFreeClass (j : ℕ) (r : Option ℕ) : Op x.H :=
  fittedClass F j r * cellProjection x M j

/-- The two rounded cuts are identified with the installed fitted cell
after restricting to the actual carrier and count class. -/
structure RegisteredRoundedCell (F : Fit d V) (j : ℕ) (r : Option ℕ) where
  lower : RoundedTrialBoundary x (c.mass * M.edge j)
  upper : RoundedTrialBoundary x (c.mass * M.edge (j+1))
  cell_eq : fittedClass F j r * fittedCell F.flat M j =
    fittedClass F j r * (upper.cut - lower.cut)

private theorem fittedClass_energy (j : ℕ) (r : Option ℕ) (S : Set ℝ) (hS : MeasurableSet S) :
    Commute (fittedClass F j r) (x.F.energy.P S) := by
  unfold fittedClass
  rw [fitted_projection_eq F, fittedProjection, upperCountClass, x.F.totalEnergy _ hS]
  exact (CellRegion.shellSetProjection_charge x _ _ _ (measurable_fst hS)).mul_left
    (CellRegion.shellSetProjection_charge x _ _ _ (measurable_fst hS))

private theorem fittedClass_free (j : ℕ) (r : Option ℕ) (t : ℝ) :
    Commute (fittedClass F j r) (x.F.free t) :=
  Fields.bounded_commutes_of_events x.F.energy _ (fittedClass_energy F j r) (forwardBB c.hbar t)

private theorem freeClass_commutes_free (j : ℕ) (r : Option ℕ) (t : ℝ) :
    Commute (registeredUpperFreeClass F j r) (x.F.free t) := by
  apply (fittedClass_free F j r t).mul_left
  apply ContinuousLinearMap.ext
  exact delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) t

private theorem conj_freeClass (j : ℕ) (r : Option ℕ) (t : ℝ) (v : x.H.E) :
    delayFreeConjugate x (registeredUpperFreeClass F j r) t v = registeredUpperFreeClass F j r v := by
  rw [delayFreeConjugate_apply]
  have hc := DFunLike.congr_fun (freeClass_commutes_free F j r t).eq v
  simp only [mul_apply_eq_comp] at hc
  rw [hc]
  simpa only [neg_neg] using delay_free_cancel x (-t) (registeredUpperFreeClass F j r v)

private theorem conj_tendsto_of_decay {D : Op x.H} (h : CellFrame.decaysOnFree x D)
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x D t v) (times out) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [delayFreeConjugate_apply, free_norm, ScalarModel.times] using tendsto_zero_iff_norm_tendsto_zero.mp (h out v)

private theorem classReserve_decay (j : ℕ) (r : Option ℕ) :
    CellFrame.decaysOnFree x (upperClassReserve V j r) := by
  have hR : CellFrame.IsProjection (V.R j) := by
    let := CellReserve.Data.spaceComplete V j
    exact ⟨isSelfAdjoint_starProjection _, (V.space j).isIdempotentElem_starProjection⟩
  have habs := projection_absorb_right hR (reserveProjection V j r) (reserve_absorb V j r)
  intro out v
  have hl := ((upperClassReserve V j r).continuous.tendsto 0).comp (reserveData_decays V j out v)
  rw [map_zero] at hl
  apply hl.congr
  intro t
  exact DFunLike.congr_fun habs (x.F.free t v)

private theorem roundedDifference_tendsto (j : ℕ) (r : Option ℕ)
    (D : RegisteredRoundedCell F j r) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (fittedTrialWithoutReserve F j r -
      fittedFreeWithoutReserve F j r) t v) (times out) (𝓝 0) := by
  let K := fittedClass F j r
  let T := D.upper.cut - D.lower.cut
  let Z := cellProjection x M j
  have hmatch : fittedTrialWithoutReserve F j r - fittedFreeWithoutReserve F j r = K * (T - Z) := by
    rw [fittedTrialWithoutReserve, fittedFreeWithoutReserve,
      show trialClassCell F j r = K * T from D.cell_eq,
      show freeClassCell F j r = K * Z from rfl, mul_sub K T Z]
    abel
  have hround : Tendsto (fun t => delayFreeConjugate x T t v) (times out) (𝓝 (Z v)) := by
    have h := (D.upper.ends out v).sub (D.lower.ends out v)
    rw [show x.F.energy.P (Iio (c.mass * M.edge (j+1))) v -
      x.F.energy.P (Iio (c.mass * M.edge j)) v = Z v from
        (DFunLike.congr_fun (cellProjection_eq_sub (x := x) j) v).symm] at h
    apply h.congr
    intro t
    simp only [delayFreeConjugate_apply, T, sub_apply, map_sub]
  have hz (t : ℝ) : delayFreeConjugate x Z t v = Z v := by
    rw [delayFreeConjugate_apply]
    change x.F.free (-t) (x.F.energy.P (cellEvent c M j) (x.F.free t v)) = Z v
    rw [delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j)]
    change x.F.free (-t) (x.F.free t (Z v)) = Z v
    simpa only [neg_neg] using delay_free_cancel x (-t) (Z v)
  have hl := hround.sub (tendsto_const_nhds (x := Z v))
  rw [sub_self] at hl
  have h := (K.continuous.tendsto 0).comp hl
  rw [map_zero] at h
  apply h.congr
  intro t
  have hc (w : x.H.E) : K (x.F.free (-t) w) = x.F.free (-t) (K w) :=
    DFunLike.congr_fun (fittedClass_free F j r (-t)).eq w
  change K (delayFreeConjugate x T t v - Z v) =
    delayFreeConjugate x (fittedTrialWithoutReserve F j r - fittedFreeWithoutReserve F j r) t v
  rw [hmatch, ← hz t]
  simp only [delayFreeConjugate_apply, sub_apply, mul_apply_eq_comp, ← map_sub, hc]

private theorem conj_sub (A B : Op x.H) (t : ℝ) (v : x.H.E) :
    delayFreeConjugate x (A - B) t v =
      delayFreeConjugate x A t v - delayFreeConjugate x B t v := by
  simp only [delayFreeConjugate_apply, sub_apply, map_sub]

private theorem conj_one (t : ℝ) (v : x.H.E) :
    delayFreeConjugate x 1 t v = v := by
  simp only [delayFreeConjugate_apply, one_apply_eq_self]
  simpa only [neg_neg] using delay_free_cancel x (-t) v

private theorem roundedFreeClass_tendsto (j : ℕ) (r : Option ℕ) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (fittedFreeWithoutReserve F j r) t v)
      (times out) (𝓝 (registeredUpperFreeClass F j r v)) := by
  have hzero := conj_tendsto_of_decay (classReserve_decay (V := V) j r) out v
  have h := (tendsto_const_nhds (x := registeredUpperFreeClass F j r v)).sub hzero
  rw [sub_zero] at h
  apply h.congr
  intro t
  change _ = delayFreeConjugate x (registeredUpperFreeClass F j r - upperClassReserve V j r) t v
  rw [conj_sub, conj_freeClass]

variable {massFloor high : ℝ} (hm : M.B < massFloor) (hh : M.B < high)
local notation "Pb" => PhysicalReferenceData.Pb (physicalReferenceData x M hm hh)

/-- The two residuals converge to the same fixed complement on every
column, while the trial/free projection difference converges to zero.
The reserve is the actual registered reserve on both sides. -/
theorem registeredRounded_residuals_tendsto (j : ℕ) (r : Option ℕ)
    (D : RegisteredRoundedCell F j r) (out : Bool) (v : x.H.E) :
    let B := registeredUpperFreeClass F j r
    let X := fittedTrialWithoutReserve F j r
    let Z := fittedFreeWithoutReserve F j r
    Tendsto (fun t => delayFreeConjugate x (1 - X - Pb) t v) (times out) (𝓝 (v - B v)) ∧
    Tendsto (fun t => delayFreeConjugate x (1 - Z - Pb) t v) (times out) (𝓝 (v - B v)) ∧
    Tendsto (fun t => delayFreeConjugate x (X - Z) t v) (times out) (𝓝 0) := by
  intro B X Z
  have hZ := roundedFreeClass_tendsto F j r out v
  have hdiff := roundedDifference_tendsto F j r D out v
  have hX : Tendsto (fun t => delayFreeConjugate x X t v) (times out) (𝓝 (B v)) := by
    have h := hdiff.add hZ
    rw [zero_add] at h
    apply h.congr
    intro t
    change delayFreeConjugate x (X - Z) t v + delayFreeConjugate x Z t v = _
    rw [conj_sub, sub_add_cancel]
  have hp := conj_tendsto_of_decay (physicalReferenceData x M hm hh).pairDecay out v
  have hres (A : Op x.H)
      (hA : Tendsto (fun t => delayFreeConjugate x A t v) (times out) (𝓝 (B v))) :
      Tendsto (fun t => delayFreeConjugate x (1 - A - Pb) t v) (times out) (𝓝 (v - B v)) := by
    have h := ((tendsto_const_nhds (x := v)).sub hA).sub hp
    rw [sub_zero] at h
    exact h.congr fun t => by rw [conj_sub, conj_sub, conj_one]
  exact ⟨hres X hX, hres Z hZ, hdiff⟩

/-- The conjugated residuals use the pair-complement representative of
the actual orbit, with no error from removing the pair component. -/
theorem registeredRounded_pairResidual_eq (j : ℕ) (r : Option ℕ) (t : ℝ) (v : x.H.E) :
    let u := x.F.free t v
    let w := u - Pb u
    let X := fittedTrialWithoutReserve F j r
    let Z := fittedFreeWithoutReserve F j r
    delayFreeConjugate x (1 - X - Pb) t v = x.F.free (-t) (w - X w) ∧
    delayFreeConjugate x (1 - Z - Pb) t v = x.F.free (-t) (w - Z w) ∧
    delayFreeConjugate x (X - Z) t v = x.F.free (-t) (X w - Z w) := by
  intro u w X Z
  obtain ⟨_, hX, hZ⟩ := physicalPair_registeredCells_zero hm hh F j r
  have hx : X (Pb u) = 0 := DFunLike.congr_fun hX u
  have hz : Z (Pb u) = 0 := DFunLike.congr_fun hZ u
  have hA (A : Op x.H) (h : A (Pb u) = 0) :
      delayFreeConjugate x (1 - A - Pb) t v = x.F.free (-t) (w - A w) := by
    rw [delayFreeConjugate_apply]
    congr 1
    change u - A u - Pb u = u - Pb u - A (u - Pb u)
    rw [map_sub, h, sub_zero]
    abel
  refine ⟨hA X hx, hA Z hz, ?_⟩
  rw [delayFreeConjugate_apply]
  change x.F.free (-t) (X u - Z u) = x.F.free (-t) (X (u - Pb u) - Z (u - Pb u))
  simp only [map_sub, hx, hz, sub_zero]

/-- The upper edge of the larger physical rounding band. -/
def registeredRoundedCap (c : Constants) (M : UpperMesh) (j : ℕ) : ℝ :=
  2 * (c.mass * M.edge (j+1))

private theorem freeCell_supported (i : ℕ) {b : ℝ} (h : c.mass * M.edge (i+1) ≤ b) :
    x.F.energy.P (Icc 0 b) * cellProjection x M i = cellProjection x M i := by
  change x.F.energy.P (Icc 0 b) * x.F.energy.P (cellEvent c M i) = x.F.energy.P _
  apply energyProjection_absorbs (cellEvent_measurable c M i) measurableSet_Icc
  rw [cellEvent_eq_Ico]
  intro e he
  exact ⟨(edgeEnergy_pos M i).le.trans he.1, he.2.le.trans h⟩

private theorem cell_contains_reserve (j : ℕ) (r : Option ℕ) :
    cellProjection x M j * upperClassReserve V j r = upperClassReserve V j r := by
  calc
    _ = cellProjection x M j * (V.R j * upperClassReserve V j r) := by rw [reserve_absorb]
    _ = _ := by rw [← mul_assoc, V.inCell, reserve_absorb]

/-- Both restricted projections and the unsubtracted free class are
supported within the same physical upper energy bound. -/
theorem registeredRounded_cell_support (j : ℕ) (r : Option ℕ)
    (D : RegisteredRoundedCell F j r) :
    let E := x.F.energy.P (Icc 0 (registeredRoundedCap c M j))
    E * fittedTrialWithoutReserve F j r = fittedTrialWithoutReserve F j r ∧
      E * fittedFreeWithoutReserve F j r = fittedFreeWithoutReserve F j r ∧
      E * registeredUpperFreeClass F j r = registeredUpperFreeClass F j r := by
  intro E
  let K := fittedClass F j r
  have hK : E * K = K * E := (fittedClass_energy F j r _ measurableSet_Icc).eq.symm
  have hmono : c.mass * M.edge j ≤ c.mass * M.edge (j+1) :=
    mul_le_mul_of_nonneg_left (M.ordered.monotone (by omega)) (delayMass_pos c).le
  have hu : E * D.upper.cut = D.upper.cut := D.upper.support le_rfl
  have hl : E * D.lower.cut = D.lower.cut := D.lower.support (mul_le_mul_of_nonneg_left hmono (by norm_num))
  have hc : E * cellProjection x M j = cellProjection x M j :=
    freeCell_supported j (by dsimp only [registeredRoundedCap]; linarith [edgeEnergy_pos (c := c) M (j+1)])
  have hR : E * upperClassReserve V j r = upperClassReserve V j r := by
    calc
      _ = E * (cellProjection x M j * upperClassReserve V j r) := by rw [cell_contains_reserve]
      _ = _ := by rw [← mul_assoc, hc, cell_contains_reserve]
  have hB : E * registeredUpperFreeClass F j r = registeredUpperFreeClass F j r := by
    change E * (K * cellProjection x M j) = K * cellProjection x M j
    rw [← mul_assoc, hK, mul_assoc, hc]
  refine ⟨?_, ?_, hB⟩
  · rw [fittedTrialWithoutReserve, show trialClassCell F j r =
      K * (D.upper.cut - D.lower.cut) from D.cell_eq,
      mul_sub, ← mul_assoc, hK, mul_assoc, mul_sub, hu, hl, hR]
  · change E * (registeredUpperFreeClass F j r - upperClassReserve V j r) =
      registeredUpperFreeClass F j r - upperClassReserve V j r
    rw [mul_sub, hB, hR]

private theorem physicalPair_cap (j : ℕ) :
    x.F.energy.P (Icc 0 (registeredRoundedCap c M j)) * Pb = Pb := by
  have hc : x.F.energy.P (Icc 0 (registeredRoundedCap c M j)) *
      cellProjection x M 0 = cellProjection x M 0 := by
    apply freeCell_supported
    have hmono : c.mass * M.edge 1 ≤ c.mass * M.edge (j + 1) :=
      mul_le_mul_of_nonneg_left (M.ordered.monotone (by omega)) (delayMass_pos c).le
    dsimp only [registeredRoundedCap]
    linarith [edgeEnergy_pos (c := c) M (j+1)]
  have hp : cellProjection x M 0 * Pb = Pb := by
    simpa using physicalPair_freeCell (x := x) hm hh 0
  calc
    _ = x.F.energy.P (Icc 0 (registeredRoundedCap c M j)) * (cellProjection x M 0 * Pb) := by
      rw [hp]
    _ = _ := by rw [← mul_assoc, hc, hp]

private theorem cap_graph_tendsto {u : ℝ → x.H.E} {out : Bool} {q B : ℝ}
    (hB : 0 ≤ B) (h : Tendsto u (times out) (𝓝 0))
    (hfix : ∀ t, x.F.energy.P (Icc 0 B) (u t) = u t) :
    ∃ y : ℝ → x.H.E, (∀ t, Graph (x.F.energy.power q) (u t) (y t)) ∧
      Tendsto y (times out) (𝓝 0) :=
  delay_graph_tendsto x.F.energy measurableSet_Icc hB Set.Subset.rfl h hfix

/-- The residuals centered at their common limit and their mismatch
converge in every real free-energy power graph on the same bounded band. -/
theorem registeredRounded_residuals_graph (j : ℕ) (r : Option ℕ)
    (D : RegisteredRoundedCell F j r) (out : Bool) (q : ℝ) (v : x.H.E) :
    let B := registeredUpperFreeClass F j r
    let X := fittedTrialWithoutReserve F j r
    let Z := fittedFreeWithoutReserve F j r
    let vanishes (A : Op x.H) := ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power q) (delayFreeConjugate x A t v) (y t)) ∧
      Tendsto y (times out) (𝓝 0)
    vanishes (B - X - Pb) ∧ vanishes (B - Z - Pb) ∧ vanishes (X - Z) := by
  intro B X Z vanishes
  let E := x.F.energy.P (Icc 0 (registeredRoundedCap c M j))
  obtain ⟨hsX, hsZ, hsB⟩ := registeredRounded_cell_support F j r D
  have hsP : E * Pb = Pb := physicalPair_cap hm hh j
  obtain ⟨hX, hZ, hdiff⟩ := registeredRounded_residuals_tendsto F hm hh j r D out v
  have hvan (A : Op x.H) (hA : E * A = A)
      (hl : Tendsto (fun t => delayFreeConjugate x A t v) (times out) (𝓝 0)) :
      vanishes A := by
    apply cap_graph_tendsto (B := registeredRoundedCap c M j)
      (by dsimp only [registeredRoundedCap]; linarith [edgeEnergy_pos (c := c) M (j+1)]) hl
    intro t
    rw [delayFreeConjugate_apply]
    rw [delayFreeCommutation_of_energyProjection x measurableSet_Icc]
    exact congrArg (x.F.free (-t)) (DFunLike.congr_fun hA (x.F.free t v))
  have hcenter (A : Op x.H)
      (hA : Tendsto (fun t => delayFreeConjugate x (1 - A - Pb) t v) (times out) (𝓝 (v - B v))) :
      Tendsto (fun t => delayFreeConjugate x (B - A - Pb) t v) (times out) (𝓝 0) := by
    have h := hA.sub (tendsto_const_nhds (x := v - B v))
    rw [sub_self] at h
    apply h.congr
    intro t
    rw [conj_sub, conj_sub, conj_one, conj_sub, conj_sub, conj_freeClass]
    abel
  exact ⟨hvan _ (by rw [mul_sub, mul_sub, hsB, hsX, hsP]) (hcenter X hX),
    hvan _ (by rw [mul_sub, mul_sub, hsB, hsZ, hsP]) (hcenter Z hZ),
    hvan _ (by rw [mul_sub, hsX, hsZ]) hdiff⟩

include hm hh in
/-- On the actual free-class test space the two installed displacements
vanish at each signed end, provided the installed fit completes the
prescribed partial polar on this cell and count class. -/
theorem registeredRounded_fit_tendsto (j : ℕ) (r : Option ℕ)
    (D : RegisteredRoundedCell F j r) (hres : 1 ≤ V.blocks.Eres)
    (hTrial : TrialCellReserve F j r) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let X := fittedTrialWithoutReserve F j r
    let Z := fittedFreeWithoutReserve F j r
    let hX := fittedTrialWithoutReserve_projection F hres j r hTrial
    let hZ := fittedFreeWithoutReserve_projection F hres j r
    unitaryOp F.map * goodOverlap X Z hX hZ a = fittedPartial X Z hX hZ a →
      ∀ (out : Bool) (v : x.H.E), registeredUpperFreeClass F j r v = v →
        Tendsto (fun t => freeTranslate x F.map t v - v) (times out) (𝓝 0) ∧
        Tendsto (fun t => freeTranslate x F.map.symm t v - v) (times out) (𝓝 0) := by
  intro X Z hX hZ hU out v hv
  let u (t : ℝ) := x.F.free t v
  let w (t : ℝ) := u t - Pb (u t)
  obtain ⟨htrial, hfree, hdiff⟩ := registeredRounded_residuals_tendsto F hm hh j r D out v
  rw [hv, sub_self] at htrial hfree
  have hr (t : ℝ) := registeredRounded_pairResidual_eq F hm hh j r t v
  have h₁ : Tendsto (fun t => ‖w t - X (w t)‖) (times out) (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero.mp htrial).congr
    intro t
    rw [(hr t).1, free_norm]
  have h₂ : Tendsto (fun t => ‖w t - Z (w t)‖) (times out) (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero.mp hfree).congr
    intro t
    rw [(hr t).2.1, free_norm]
  have h₃ : Tendsto (fun t => ‖X (w t) - Z (w t)‖) (times out) (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero.mp hdiff).congr
    intro t
    rw [(hr t).2.2, free_norm]
  obtain ⟨C, _, hC⟩ := fittedCompletion_defects F.map X Z hX hZ ha hU
  have hnorm (U : Unitary x.H x.H) (t : ℝ) :
      ‖freeTranslate x U t v - v‖ = ‖U (u t) - u t‖ := by
    have hcancel : x.F.free (-t) (u t) = v := by
      simpa only [u, neg_neg] using delay_free_cancel x (-t) v
    rw [freeTranslate_apply]
    change ‖x.F.free (-t) (U (u t)) - v‖ = _
    rw [← hcancel, ← map_sub, free_norm]
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (h₁.const_mul 2).add (h₃.const_mul (2*C))
    rw [mul_zero, mul_zero, add_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
    rw [hnorm, (physicalPair_fit_displacements hm hh F (u t)).1]
    exact (hC (w t)).1
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (h₂.const_mul 2).add (h₃.const_mul (2*(C+1)))
    rw [mul_zero, mul_zero, add_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
    rw [hnorm, (physicalPair_fit_displacements hm hh F (u t)).2]
    exact (hC (w t)).2.1

/-- The component of an installed displacement in the original free
cell inherits the Hilbert limit in each real energy power graph. -/
theorem registeredRounded_fit_freeCell_graph (j : ℕ) (U : Unitary x.H x.H) (out : Bool)
    (q : ℝ) (v : x.H.E) (h : Tendsto (fun t => freeTranslate x U t v - v) (times out) (𝓝 0)) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power q) (cellProjection x M j (freeTranslate x U t v - v)) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  have hl := ((cellProjection x M j).continuous.tendsto 0).comp h
  rw [map_zero] at hl
  have hband : cellEvent c M j ⊆ Icc 0 (c.mass * M.edge (j+1)) := by
    rw [cellEvent_eq_Ico]
    exact fun _ he => ⟨(edgeEnergy_pos M j).le.trans he.1, he.2.le⟩
  exact delay_graph_tendsto x.F.energy (cellEvent_measurable c M j)
    (edgeEnergy_pos (c := c) M (j+1)).le hband hl
    (fun t => DFunLike.congr_fun (cellProjection_idempotent x M j) (freeTranslate x U t v - v))

private theorem inverse_preserves_carrier (u : x.H.E) (hu : F.X u = u) :
    F.X (F.map.symm u) = F.map.symm u := by
  have hf : unitaryOp F.map * (1 - F.X) = 1 - F.X := by
    ext v : 1
    exact F.support v
  have hs : star (unitaryOp F.map * (1 - F.X)) = star (1 - F.X) := congrArg star hf
  have ha : star (unitaryOp F.map) = unitaryOp F.map.symm := F.map.adjoint_eq_symm
  simp only [star_mul, star_sub, star_one, ha, F.projection.1.star_eq] at hs
  have he := DFunLike.congr_fun hs u
  change F.map.symm u - F.X (F.map.symm u) = u - F.X u at he
  rw [hu, sub_self] at he
  exact (sub_eq_zero.mp he).symm

/-- For an adjoint orbit kept in the same count class, the installed
spectral matching and the rounded cut bound its full displacement in
the physical energy graph. -/
theorem registeredRounded_fit_adjoint_graph_of_class (j : ℕ) (r : Option ℕ)
    (D : RegisteredRoundedCell F j r) (out : Bool) (q : ℝ) (v : x.H.E)
    (hv : registeredUpperFreeClass F j r v = v)
    (hclass : ∀ t, upperCountClass x V.blocks j r (F.map.symm (x.F.free t v)) =
      F.map.symm (x.F.free t v))
    (h : Tendsto (fun t => freeTranslate x F.map.symm t v - v) (times out) (𝓝 0)) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power q) (freeTranslate x F.map.symm t v - v) (y t)) ∧
      Tendsto y (times out) (𝓝 0) := by
  let E := x.F.energy.P (Icc 0 (registeredRoundedCap c M j))
  let B := registeredUpperFreeClass F j r
  let K := fittedClass F j r
  have hK : E * K = K * E := (fittedClass_energy F j r _ measurableSet_Icc).eq.symm
  have hBcap : E * B = B := (registeredRounded_cell_support F j r D).2.2
  have hev : E v = v := by
    have h := DFunLike.congr_fun hBcap v
    change E (B v) = B v at h
    rwa [show B v = v from hv] at h
  have hc : cellProjection x M j * B = B := by
    have hcomm : cellProjection x M j * K = K * cellProjection x M j :=
      (fittedClass_energy F j r _ (cellEvent_measurable c M j)).eq.symm
    change cellProjection x M j * (K * cellProjection x M j) = K * cellProjection x M j
    rw [← mul_assoc, hcomm, mul_assoc, cellProjection_idempotent]
  have hX : F.X * B = B := by
    change F.X * ((F.X * upperCountClass x V.blocks j r) * cellProjection x M j) = _
    rw [← mul_assoc, ← mul_assoc, F.projection.2]
    rfl
  have hmono : c.mass * M.edge j ≤ c.mass * M.edge (j+1) :=
    mul_le_mul_of_nonneg_left (M.ordered.monotone (by omega)) (delayMass_pos c).le
  have hupper : E * D.upper.cut = D.upper.cut := D.upper.support le_rfl
  have hlower : E * D.lower.cut = D.lower.cut :=
    D.lower.support (mul_le_mul_of_nonneg_left hmono (by norm_num))
  have hfit : E * (K * fittedCell F.flat M j) = K * fittedCell F.flat M j := by
    rw [show K * fittedCell F.flat M j = K * (D.upper.cut - D.lower.cut) from D.cell_eq,
      ← mul_assoc, hK, mul_assoc, mul_sub, hupper, hlower]
  apply cap_graph_tendsto (B := registeredRoundedCap c M j)
    (by dsimp only [registeredRoundedCap]; linarith [edgeEnergy_pos (c := c) M (j+1)]) h
  intro t
  let u := x.F.free t v
  let z := F.map.symm u
  have hBu : B u = u := by
    have hcomm : B (x.F.free t v) = x.F.free t (B v) :=
      DFunLike.congr_fun (freeClass_commutes_free F j r t).eq v
    rw [show B v = v from hv] at hcomm
    exact hcomm
  have hcu : cellProjection x M j u = u := by
    have hu : cellProjection x M j (B u) = B u := DFunLike.congr_fun hc u
    rwa [hBu] at hu
  have hXu : F.X u = u := by
    have hu : F.X (B u) = B u := DFunLike.congr_fun hX u
    rwa [hBu] at hu
  have hKz : K z = z := by
    change F.X (upperCountClass x V.blocks j r z) = z
    rw [show upperCountClass x V.blocks j r z = z from hclass t]
    exact inverse_preserves_carrier F u hXu
  have hfz : fittedCell F.flat M j z = z := by
    apply F.map.injective
    rw [F.matching]
    change cellProjection x M j (F.map (F.map.symm u)) = F.map (F.map.symm u)
    rw [F.map.apply_symm_apply, hcu]
  have hez : E z = z := by
    have he : E (K (fittedCell F.flat M j z)) = K (fittedCell F.flat M j z) :=
      DFunLike.congr_fun hfit z
    rwa [hfz, hKz] at he
  change E (x.F.free (-t) z - v) = x.F.free (-t) z - v
  rw [map_sub, show E (x.F.free (-t) z) = x.F.free (-t) (E z) from
    delayFreeCommutation_of_energyProjection x measurableSet_Icc (-t) z, hev, hez]

end QG.Scalar.Integration
