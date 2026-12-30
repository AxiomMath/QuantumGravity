import QG.Scalar.Fields.Probes.Moments.ResponseOrdinaryLetter
import QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredActive
import QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! The part of the original second active clock column in the (8r) reserve
strips has the same ordinary energy order as the placed input. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration QG.Scalar.Binding QG.Witness QG.Approximation
open QG.Canonical.BH.IdleLaw (Live Feed)
open QG.Canonical.BindingRanges (emissionPrice)
open RadialEmissionBank (PhysicalSources physicalLevels physicalLevel_reads)
open MovingShiftGraph (HeadBand)
open private energy_fixes_superset r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private sum_admitted_columns from QG.Scalar.Fields.Probes.Moments.ResponseInitialAdmittedSeries
open private response_graph_finset_sum from QG.Scalar.Fields.Probes.Moments.ResponseMomentSynthesis
open private oldColumnEnergy_projection from QG.Scalar.Fields.Probes.Moments.ResponseOccupiedCosine
open private active_band from QG.Scalar.Integration.Placement.RegisteredPlacedClock
open private response_placedClock_support from QG.Scalar.Fields.Probes.Moments.ResponseInitialClockPlacement
open private reached_wait_capped_power from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c}

private theorem response_graph_series_of_disjoint_bands {H : Hilbert}
    (E : Spectrum H) (hE : E.nonnegative) {q : ℝ} (hq : 0 ≤ q)
    (A : ℕ → Set ℝ) (hA : ∀ j, MeasurableSet (A j))
    (hApart : Pairwise fun i j => Disjoint (A i) (A j))
    (v : ℕ → H.E) (hv : ∀ j, E.P (A j) (v j) = v j)
    (p : ℕ → ℝ) (hp : Summable (fun j => (p j)^2)) (hRow : ∀ j, E.graphBound q (v j) (p j)) :
    ∃ V, HasSum v V ∧ E.graphBound q V (Real.sqrt (∑' j, (p j)^2)) := by
  choose z hz hzn using hRow
  have hFixed j : E.P (A j) (z j) = z j := by
    have hh := projectionGraph (hA j) (powerMeas q) (hz j)
    rw [hv j] at hh
    exact graphUnique hh (hz j)
  have hOrth (w : ℕ → H.E) (hw : ∀ j, E.P (A j) (w j) = w j) :
      Pairwise fun i j => ⟪w i, w j⟫_ℂ = 0 := by
    intro i j hij
    have hProduct : E.P (A i) (E.P (A j) (w j)) = 0 := by
      change (E.P (A i) * E.P (A j)) (w j) = 0
      rw [← E.inter _ _ (hA i) (hA j), (hApart hij).inter_eq]
      exact (lawZero E MeasurableSet.empty (w j)).mp measure_empty
    have hCross : E.P (A i) (w j) = 0 := by rwa [hw j] at hProduct
    have hAdj := (E.symm _ (hA i)).adjoint_eq
    calc
      _ = ⟪E.P (A i) (w i), w j⟫_ℂ := by rw [hw i]
      _ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, hCross, inner_zero_right]
  have hNorm j : ‖v j‖ ≤ p j := (powerExpansive hE hq (hz j)).trans (hzn j)
  obtain ⟨hs, _⟩ := sum_admitted_columns v (hOrth v hv) hp
    (fun j => pow_le_pow_left₀ (norm_nonneg _) (hNorm j) 2)
  obtain ⟨hsz, hB⟩ := sum_admitted_columns z (hOrth z hFixed) hp
    (fun j => pow_le_pow_left₀ (norm_nonneg _) (hzn j) 2)
  refine ⟨∑' j, v j, hs.hasSum, ∑' j, z j, ?_, hB⟩
  exact graphLimit (powerClosed _ q) hs.hasSum hsz.hasSum
    (Filter.Eventually.of_forall fun I => response_graph_finset_sum I fun j _ => hz j)

private theorem response_reserve_strips_disjoint (c : Constants) :
    Pairwise fun i j : ℕ => Disjoint
      (Icc (c.mass * emissionPrice false i) (c.mass * (emissionPrice false i + 1)))
      (Icc (c.mass * emissionPrice false j) (c.mass * (emissionPrice false j + 1))) := by
  have hOrdered (i j : ℕ) (h : i < j) :
      c.mass * (emissionPrice false i + 1) < c.mass * emissionPrice false j := by
    have hStep : 2 * r i ≤ r j := by
      change 2 * (2 : ℝ)^i ≤ (2 : ℝ)^j
      rw [mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
    apply mul_lt_mul_of_pos_left _ mass_pos
    change 8 * r i + 1 < 8 * r j
    linarith only [hStep, r_one_le i]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.mpr (fun _ e f => (not_lt_of_ge (f.1.trans e.2)) (hOrdered i j h))
  · exact Set.disjoint_left.mpr (fun _ e f => (not_lt_of_ge (e.1.trans f.2)) (hOrdered j i h))


section Reserve

variable {f : Factors x} {src : PhysicalSources x} {E : RadialEmissionBank.FactorInputs src}
  (clock : PhysicalClockFactor.Inputs E f)

-- Both active input legs contribute to this completed sine column.
def responseActiveSineSecond (j : ℕ) (u : x.H.E) : x.H.E :=
  (clock.defect j).second
    (PhysicalClockFactor.sine clock j u +
      PhysicalClockFactor.cosine clock j ((PhysicalClockFactor.image clock j).adjoint u))

private theorem response_active_sine_second_le (j : ℕ) (u : x.H.E) :
    ‖responseActiveSineSecond clock j u‖ ≤ ‖(PhysicalClockFactor.block clock j).activeProjection u‖ := by
  have h := response_initial_active_clock_norm_sq clock j u
  dsimp only at h
  have hh : ‖responseActiveSineSecond clock j u‖^2 ≤
      ‖(PhysicalClockFactor.block clock j).activeProjection u‖^2 := by
    rw [← h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rwa [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hh

variable {w : Field x} {J : ℝ} {barrier : Barrier} {B : QG.Canonical.BH.System w f J barrier}
  {b : Radius} {p : Body.Calibration b}
  (A : PhysicalStationaryOpening.Family B)
  (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources x)
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)

local notation "bank" => PhysicalSelectedEmissionCopies.factorInputs A G windows S actions

/-- Restrict the exact completed active sine output to the installed
reserve. The dyad band lies between (8r) and (8r+1). -/
def responseActiveSineReserve (j : ℕ) (u : x.H.E) : x.H.E :=
  (bank).source.level 0 (j, false) (responseActiveSineSecond clock j u)

/-- The active sine reserve has every same-order ordinary graph. Its
price comes directly from the orthogonal 8r output strips and the two
input legs of the placed active clock. -/
theorem response_active_sine_reserve_power
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ pre y : x.H.E, Graph (x.F.energy.power q) pre y →
      let u := f.binding.symm (f.placement.symm pre)
      ∃ out, HasSum (fun j => responseActiveSineReserve clock A G windows S actions j u) out ∧
        x.F.energy.graphBound q out (K * ‖y‖) := by
  let V := f.binding.trans f.placement
  let π j := (PhysicalClockFactor.block clock j).activeProjection
  have hBand : HeadBand x (fun j v => V (π j v)) r := active_band clock V source fix
  obtain ⟨L, hL, hBudget⟩ := response_initial_placed_projection_square V π
    (fun j => (PhysicalClockFactor.block clock j).activeProjection_project)
    hBand.lower_pos hBand.fixes hq
  obtain ⟨hMeas, hStrip, _⟩ := response_initial_sine_reserve_carrier A G windows S actions rows hF
  let B (j : ℕ) := Icc (c.mass * emissionPrice false j) (c.mass * (emissionPrice false j + 1))
  let D := (1 + 9 * c.mass) ^ q
  have hMass : 0 < c.mass := mass_pos
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : x.F.energy.nonnegative := (freeOrbit x.F c.quantum).positive
  refine ⟨D * L, mul_nonneg hD hL, ?_⟩
  intro pre y hy u
  let v j := responseActiveSineReserve clock A G windows S actions j u
  let g j := D * r j ^ q * ‖π j u‖
  have hFixed (j : ℕ) : x.F.energy.P (B j) (v j) = v j := by
    rw [← oldColumnEnergy_projection rows hF (hMeas j)]
    exact hStrip j (responseActiveSineSecond clock j u)
  have hNorm (j : ℕ) : ‖v j‖ ≤ ‖π j u‖ := by
    have hProj := (bank).source.projection 0 (j, false)
    have hN := IsStarProjection.norm_le ((bank).source.level 0 (j, false)) ⟨hProj.2, hProj.1⟩
    have hc := ((bank).source.level 0 (j, false)).le_of_opNorm_le hN
      (responseActiveSineSecond clock j u)
    exact (hc.trans_eq (one_mul _)).trans (response_active_sine_second_le clock j u)
  have hRows (j : ℕ) : x.F.energy.graphBound q (v j) (g j) := by
    have hj := r_one_le j
    have hTop : 0 ≤ 9 * c.mass * r j := by positivity
    have hCap : boundedEnergy x (9 * c.mass * r j) (v j) := by
      apply energy_fixes_superset x (hMeas j) measurableSet_Iic _ (hFixed j)
      intro e he
      have ht : e ≤ c.mass * (8 * r j + 1) := he.2
      exact ht.trans (by nlinarith only [mul_le_mul_of_nonneg_left hj hMass.le])
    obtain ⟨z, hz, hzn⟩ := reached_wait_capped_power x.F.energy hE hTop hq hCap
    refine ⟨z, hz, hzn.trans ?_⟩
    have he : 1 + 9 * c.mass * r j ≤ (1 + 9 * c.mass) * r j := by nlinarith only [hj]
    have hp : (1 + 9 * c.mass * r j)^q ≤ D * (r j)^q := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + 9 * c.mass) (zero_le_one.trans hj)]
      exact Real.rpow_le_rpow (by positivity) he hq
    exact mul_le_mul hp (hNorm j) (norm_nonneg _) (by positivity)
  have hFinite (I : Finset ℕ) : ∑ j ∈ I, (g j)^2 ≤ (D * (L * ‖y‖))^2 := by
    have hInput : ∑ j ∈ I, (r j ^ q)^2 * ‖π j u‖^2 ≤ (L * ‖y‖)^2 := by
      simpa only [u, V, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
        using hBudget pre y hy I
    calc
      _ = D^2 * ∑ j ∈ I, (r j ^ q)^2 * ‖π j u‖^2 := by
        simp only [g, mul_pow, Finset.mul_sum, mul_assoc]
      _ ≤ D^2 * (L * ‖y‖)^2 := mul_le_mul_of_nonneg_left hInput (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  obtain ⟨out, hOut, z, hz, hzn⟩ := response_graph_series_of_disjoint_bands x.F.energy hE hq
    B hMeas (response_reserve_strips_disjoint c) v hFixed g
    (summable_of_sum_le (fun j => sq_nonneg (g j)) hFinite) hRows
  have hSquare : Real.sqrt (∑' j, (g j)^2) ≤ D * (L * ‖y‖) := by
    have h := Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hFinite)
    rwa [Real.sqrt_sq (by positivity)] at h
  exact ⟨out, hOut, z, hz, hzn.trans (hSquare.trans_eq (mul_assoc _ _ _).symm)⟩

end Reserve


section Registered

variable {c : Constants} {n : ℕ} {C τ : ℝ}
  {D : BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration n C τ}
  {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
  (H : L.Bounds) (P : PrincipalFactors c) {axes : WeightedAxes} {a : ℕ → ℕ}
  (plan : CutPlan (L.family H P).finalLaws axes a) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "X" => finalCut F plan o
local notation "f₀" => registeredFactors F plan o
local notation "clock" => registeredPhysicalClock (L.clock P) F plan o rfl

variable {w : Field (finalCut (L.family H P) plan o)} {J : ℝ} {barrier : Barrier}
  {Bsys : QG.Canonical.BH.System w (registeredFactors (L.family H P) plan o) J barrier}
  (A : PhysicalStationaryOpening.Family Bsys)
  (G : ∀ s : Live Bsys, Feed radiusCalibration (A.table.atKey s))
  (windows : ∀ s : Live Bsys, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources (finalCut (L.family H P) plan o))
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)

local notation "copies" => PhysicalPolygonCopyShift.copies A G windows
local notation "bank" => PhysicalSelectedEmissionCopies.factorInputs A G windows S actions

/-- The second active output is the original pair of selected depth-zero
rows. In particular the reserve in this file uses the column of the
literal two-leg split. -/
theorem response_registered_active_sine_split
    (gen : L.generators.generators = PhysicalAdmittedDepths.generators copies)
    (reserve : ∀ j, (S.source (false, j)).space = (O.Q j).range)
    (j : ℕ) (u : completedHilbert.E) :
    let v := responseActiveSineSecond (clock) j u
    (bank).source.level 0 (j, true) v +
      responseActiveSineReserve (clock) A G windows S actions j u = v := by
  change (bank).source.level 0 (j, true)
      (((L.clock P).defect j).second (((PhysicalClockFactor.sine (clock)) j u) +
        ((PhysicalClockFactor.cosine (clock)) j ((PhysicalClockFactor.image (clock) j).adjoint u)))) +
      (bank).source.level 0 (j, false)
      (((L.clock P).defect j).second (((PhysicalClockFactor.sine (clock)) j u) +
        ((PhysicalClockFactor.cosine (clock)) j ((PhysicalClockFactor.image (clock) j).adjoint u)))) = _
  exact response_registered_second_dyad L F plan o A G windows S actions P gen reserve j _

private theorem response_registered_sine_reserve_input
    (d : QG.Canonical.BH.HighClock (X) (f₀) J)
    (head : O.Q = (RegisteredClockBlocks.ofClock F plan o d).Q P.placement.map)
    {K : QG.Canonical.ClockEntry.Bins} (bins : RegisteredClockBlocks.ActiveBins d K)
    (floor : 12 ≤ r d.s.floor)
    (radial : ∀ j v,
      (EmissionBanks.depthPatch (elementaryInputs c).witness (true, j) 0).reads v →
        P.placement.map v = v) :
    ∃ _ : HeadBand (X) (fun j v => (f₀).placement ((f₀).binding (PhysicalClockFactor.Q (clock) j v))) r,
    (∀ j v, (f₀).placement ((f₀).binding ((physicalLevels
       (registeredPhysicalSources L.sources F plan o) true).level 0 j v)) =
      (physicalLevels (registeredPhysicalSources L.sources F plan o) true).level 0 j v) := by
  have hQ := response_registered_clock_full L H P plan o d head
  refine ⟨⟨1/4, 4, by norm_num, by norm_num,
    response_placedClock_support (clock) d hQ
      (response_registered_clock_cutPut_band d bins floor)⟩, ?_⟩
  intro j v
  rw [registeredPhysicalSources_levels]
  change P.placement.map ((PhysicalBindingFactor.bind D).map
    ((physicalLevels L.sources true).level 0 j v)) = _
  have h := RegisteredEmission.binding_radial D L.sources true 0 j v
  exact (congrArg P.placement.map h).trans
    (radial j _ (physicalLevel_reads L.sources true 0 j v))

/-- The placed radial and occupied input bands register the same-order
bound on the true active sine reserve. -/
theorem response_registered_active_sine_reserve_power
    (d : QG.Canonical.BH.HighClock (X) (f₀) J)
    (head : O.Q = (RegisteredClockBlocks.ofClock F plan o d).Q P.placement.map)
    {K : QG.Canonical.ClockEntry.Bins} (bins : RegisteredClockBlocks.ActiveBins d K)
    (floor : 12 ≤ r d.s.floor)
    (radial : ∀ j v,
      (EmissionBanks.depthPatch (elementaryInputs c).witness (true, j) 0).reads v →
        P.placement.map v = v) {q : ℝ} (hq : 0 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ pre y : completedHilbert.E, Graph ((X).F.energy.power q) pre y →
      let u := (f₀).binding.symm ((f₀).placement.symm pre)
      ∃ out, HasSum (fun j => responseActiveSineReserve (clock) A G windows S actions j u) out ∧
        (X).F.energy.graphBound q out (K * ‖y‖) := by
  obtain ⟨source, fix⟩ := response_registered_sine_reserve_input L H P plan o d head bins floor radial
  exact response_active_sine_reserve_power (clock) A G windows S actions completedSectors rfl
    source fix hq

end Registered


section MiddleSeries

open private response_graph_geometric_series from QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

/-- The polynomial upper ceiling may vary with the original incident dyad.
A same-order graph for the full component and a polynomial higher graph on
bounded incident columns suffice for the exact summed middle event. -/
theorem response_uncovered_middle_series_of_component
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (T : ℝ → Op x.H) {L K q b : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hb : q + 1 ≤ b)
    (hFull : ∀ (t : ℝ) (u y : x.H.E), Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (T t u) (L * ‖y‖))
    (hCap : ∀ {cap : ℝ}, 0 ≤ cap → ∀ (t : ℝ) (u y : x.H.E), boundedEnergy x cap u →
      Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15 + 1) (T t u) (K * (1 + cap)^q * ‖y‖)) :
    ∀ (R M t : ℝ), 1 ≤ M → ∀ (u y : x.H.E), Graph (x.F.energy.power (23/15)) u y →
      let D (j : ℕ) := M * (1 + (2 : ℝ)^j) ^ b - 1
      let v (j : ℕ) := T t (x.F.energy.P (responseIncidentDyad j) u)
      let σ := (responseRetainedObservable c C R₀ patch).spectral rows
      ∃ z, HasSum (fun j => σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D j)) (v j)) z ∧
        x.F.energy.graphBound (23/15) z ((L + 2 * K / M) * ‖y‖) := by
  intro R M t hM u y hy D v σ
  let far (j : ℕ) := responseUncoveredVector rows C R₀ patch (max R (D j)) (v j)
  have hp : (0 : ℝ) ≤ 23/15 := by norm_num
  have hM₀ := zero_lt_one.trans_le hM
  have hRows (j : ℕ) : (rows.fock c.hbar).energy.graphBound (23/15) (far j)
      ((K / M * ‖y‖) * (1 / 2 : ℝ)^j) := by
    let cap := (2 : ℝ)^j
    have hcap : 0 < cap := by positivity
    have hm : MeasurableSet (responseIncidentDyad j) :=
      MeasurableSet.disjointed (fun _ => measurableSet_Iic) j
    have hu : boundedEnergy x cap (x.F.energy.P (responseIncidentDyad j) u) := by
      change (x.F.energy.P (Iic cap) * x.F.energy.P (responseIncidentDyad j)) u = _
      have hSub : responseIncidentDyad j ⊆ Iic cap :=
        disjointed_subset (fun l : ℕ => Iic ((2 : ℝ)^l)) j
      rw [← x.F.energy.inter _ _ measurableSet_Iic hm, inter_eq_right.mpr hSub]
    have hPower : 1 ≤ (1 + cap) ^ b := Real.one_le_rpow (by linarith) (by linarith)
    have hD : 0 ≤ max R (D j) :=
      (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hM hPower)).trans (le_max_right _ _)
    have hBase : M * (1 + cap) ^ (q + 1) ≤ 1 + max R (D j) := by
      have hCeiling := le_max_right R (D j)
      change M * (1 + cap) ^ b - 1 ≤ _ at hCeiling
      have hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ 1 + cap by linarith) hb) hM₀.le
      linarith
    have hInv : (1 + max R (D j)) ^ (-(1 : ℝ)) ≤ (M * (1 + cap) ^ (q + 1))⁻¹ := by
      rw [Real.rpow_neg (by linarith : 0 ≤ 1 + max R (D j)), Real.rpow_one]
      exact inv_anti₀ (by positivity) hBase
    let yⱼ := x.F.energy.P (responseIncidentDyad j) y
    have hHigh : x.F.energy.graphBound (23/15 + 1) (v j) (K * (1 + cap)^q * ‖yⱼ‖) :=
      hCap hcap.le t _ _ hu (projectionGraph hm (powerMeas _) hy)
    rw [hF] at hHigh
    obtain ⟨g, hg, hgn⟩ := responseUncovered_tail_graph rows C R₀ patch _ hF hD
      (show (0 : ℝ) ≤ 1 by norm_num) hHigh
    refine ⟨g, hg, hgn.trans ?_⟩
    have hHalf : (1 + cap)⁻¹ ≤ (1 / 2 : ℝ)^j := by
      rw [div_pow, one_pow, one_div]
      exact inv_anti₀ hcap (by linarith)
    calc
      _ ≤ (M * (1 + cap) ^ (q + 1))⁻¹ * (K * (1 + cap)^q * ‖yⱼ‖) :=
        mul_le_mul_of_nonneg_right hInv (by positivity)
      _ = K / M * ((1 + cap)⁻¹ * ‖yⱼ‖) := by
        have hpos : 0 < 1 + cap := by positivity
        rw [Real.rpow_add hpos, Real.rpow_one]
        field_simp [ne_of_gt hM₀, ne_of_gt hpos, ne_of_gt (Real.rpow_pos_of_pos hpos q)]
      _ ≤ K / M * ((1 / 2 : ℝ)^j * ‖y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hHalf (response_projection_contract x.F.energy hm y)
          (norm_nonneg _) (by positivity)) (div_nonneg hK hM₀.le)
      _ = _ := by ring
  obtain ⟨e, he, wₑ, hwₑ, hnₑ⟩ := response_graph_geometric_series _ (rows.energyScale c.quantum).nonnegative
    hp (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) far hRows
  have hv : HasSum v (T t u) := (responseIncidentDyad_hasSum u).mapL (T t)
  have hAll := hv.mapL (σ.P (responseUncoveredHigh R))
  have hGraph := hFull t u y hy
  rw [hF] at hGraph
  obtain ⟨w, hw, hn⟩ := responseUncovered_graph rows C R₀ patch R hGraph
  refine ⟨responseUncoveredVector rows C R₀ patch R (T t u) - e, ?_, w - wₑ, ?_, ?_⟩
  · refine (hAll.sub he).congr_fun fun j => ?_
    exact (response_uncovered_middle_event rows C R₀ patch R (D j) (v j)).symm
  · rw [hF]
    exact graphSub hw hwₑ
  · calc
      ‖w - wₑ‖ ≤ ‖w‖ + ‖wₑ‖ := norm_sub_le _ _
      _ ≤ L * ‖y‖ + (K / M * ‖y‖) / (1 - 1 / 2) := add_le_add hn hnₑ
      _ = _ := by ring

end MiddleSeries

section Return

variable {f : Factors x} {src : PhysicalSources x} {E : RadialEmissionBank.FactorInputs src}
  (clock : PhysicalClockFactor.Inputs E f)
  {w : Field x} {J : ℝ} {barrier : Barrier} {B : QG.Canonical.BH.System w f J barrier}
  {b : Radius} {p : Body.Calibration b}
  (A : PhysicalStationaryOpening.Family B)
  (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources x)
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)

local notation "reserve" => responseActiveSineReserve clock A G windows S actions

/-- Sum the installed (8r) portion of the sine column after reading
both coordinates of each active input block. -/
def responseActiveSineReserveCut (pre : x.H.E) : x.H.E :=
  ∑' j, reserve j (f.binding.symm (f.placement.symm pre))

private theorem response_active_sine_reserve_cut_hasSum
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v) (pre : x.H.E) :
    HasSum (fun j => reserve j (f.binding.symm (f.placement.symm pre)))
      (responseActiveSineReserveCut clock A G windows S actions pre) := by
  obtain ⟨K, hK, h⟩ := response_active_sine_reserve_power clock A G windows S actions
    rows hF source fix (q := 0) le_rfl
  obtain ⟨out, hs, _⟩ := h pre pre ((powerZero _ _ _).mpr rfl)
  rw [responseActiveSineReserveCut, hs.tsum_eq]
  exact hs

/-- The exact active contribution to the first inverse wait splits into
its occupied output, selected admitted output and installed reserve. -/
theorem response_active_clock_cut_split
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    (hClock : f.clockRotation = PhysicalClockFactor.unitary clock)
    (hEmit : f.emission = RadialEmissionBank.factorUnitary E)
    (cover : ∀ j v,
      let bank := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
      bank.source.level 0 (j, true) (responseActiveSineSecond clock j v) + reserve j v =
        responseActiveSineSecond clock j v) (pre : x.H.E) :
    let u := f.binding.symm (f.placement.symm pre)
    let act := responseClockActive (PhysicalClockFactor.blocks clock) u
    let v := f.emission.symm (f.occupied.symm (f.clockRotation act))
    let bank := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
    HasSum (fun j =>
      f.occupied.symm (PhysicalClockFactor.cosine clock j u -
        PhysicalClockFactor.sine clock j ((PhysicalClockFactor.image clock j).adjoint u)) +
      bank.source.level 0 (j, true) (responseActiveSineSecond clock j u))
      (v - responseActiveSineReserveCut clock A G windows S actions pre) := by
  intro u act v bank
  let Z := (f.clockRotation.trans f.occupied.symm).trans f.emission.symm
  have hActive := (response_clock_active_sum (PhysicalClockFactor.blocks clock) u).map Z Z.continuous
  have hReserve := response_active_sine_reserve_cut_hasSum clock A G windows S actions rows hF source fix pre
  refine (hActive.sub hReserve).congr_fun fun j => ?_
  symm
  change Z ((PhysicalClockFactor.block clock j).activeProjection u) - reserve j u = _
  have hu : (PhysicalClockFactor.block clock j).activeProjection u = PhysicalClockFactor.Q clock j u +
      PhysicalClockFactor.image clock j ((PhysicalClockFactor.image clock j).adjoint u) := rfl
  change f.emission.symm (f.occupied.symm (f.clockRotation _)) - reserve j u = _
  rw [hu, hClock, hEmit, (PhysicalClockFactor.relative_columns clock j u _).1]
  change _ + responseActiveSineSecond clock j u - reserve j u = _
  conv_lhs => rw [← cover j u, ← add_assoc, add_sub_cancel_right]

/-- The reserve sum is a bounded linear map on the original placed
Hilbert coordinates. -/
theorem response_active_sine_reserve_cut_operator
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v) :
    ∃ T : QG.ScalarModel.Op x.H, ∀ pre, T pre = responseActiveSineReserveCut clock A G windows S actions pre := by
  let V := (f.binding.trans f.placement).symm
  let R (j : ℕ) (pre : x.H.E) := reserve j (V pre)
  let out := responseActiveSineReserveCut clock A G windows S actions
  have hs (pre : x.H.E) : HasSum (fun j => R j pre) (out pre) :=
    response_active_sine_reserve_cut_hasSum clock A G windows S actions rows hF source fix pre
  have hAdd (j : ℕ) (a b : x.H.E) : R j (a + b) = R j a + R j b := by
    simp only [R, responseActiveSineReserve, responseActiveSineSecond, map_add]
    abel
  have hSmul (j : ℕ) (k : ℂ) (a : x.H.E) : R j (k • a) = k • R j a := by
    simp only [R, responseActiveSineReserve, responseActiveSineSecond, map_smul, ← smul_add]
  let B : x.H.E →ₗ[ℂ] x.H.E :=
    { toFun := out
      map_add' := fun a b => (hs (a + b)).unique (((hs a).add (hs b)).congr_fun fun j => hAdd j a b)
      map_smul' := fun k a => (hs (k • a)).unique (((hs a).const_smul k).congr_fun fun j => hSmul j k a) }
  obtain ⟨K, hK, h⟩ := response_active_sine_reserve_power clock A G windows S actions
    rows hF source fix (q := 0) le_rfl
  have hBound (pre : x.H.E) : ‖B pre‖ ≤ K * ‖pre‖ := by
    obtain ⟨u, hu, z, hz, hn⟩ := h pre pre ((powerZero _ _ _).mpr rfl)
    change ‖out pre‖ ≤ _
    rw [(hs pre).unique hu, (powerZero _ _ _).mp hz]
    exact hn
  exact ⟨B.mkContinuous K hBound, fun _ => rfl⟩

/-- The closed (8r) part of the active second column pays the unchanged
physical spectral order at its exit. -/
theorem response_active_sine_reserve_cut_power
    (rows : Sectors x.H) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    {q : ℝ} (hq : 0 ≤ q) :
    PowerOrderOn x.F.energy (responseActiveSineReserveCut clock A G windows S actions) univ q q := by
  obtain ⟨K, hK, h⟩ :=
    response_active_sine_reserve_power clock A G windows S actions rows hF source fix hq
  refine ⟨K, hK, fun pre _ y hy => ?_⟩
  obtain ⟨out, hs, hOut⟩ := h pre y hy
  rw [responseActiveSineReserveCut, hs.tsum_eq]
  exact hOut

/-- The exact intermediate uncovered event admits the original signed
second return on the (8r) active sine reserve, with the order-23/15 price
on the actual incident vector. The bound is uniform in the event and
both signed dates. -/
theorem response_active_sine_reserve_middle_return
    (a : Shear c) (rows : Sectors x.H) (W : WhiteBasis)
    (hx : x.θ.boundary = a.boundary rows W) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    (hAssigned : Assigned x f) (label : Label) {L K M : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hEntry : ∀ u y : x.H.E, Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖))
    (hRadial : PowerOrderOn x.F.energy f.radial.symm univ (23/15) (23/15))
    (hRegular : PowerOrderOn x.F.energy f.regular.symm univ (23/15) (23/15))
    (hForward : PowerOrderOn x.F.energy (x.J.trans x.energyMap) univ (23/15) (23/15))
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) (x.J.symm (x.wait t (x.energyMap.symm v))) z ∧
        ResponseMomentGraph rows 2 (x.J.symm (x.wait t (x.energyMap.symm v))) m ∧
        ‖z‖ + ‖m‖ ≤ M * ‖y‖)
    (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop)) :
    ∃ Q ≥ (0 : ℝ), ∀ (R D t s : ℝ) (u y : x.H.E),
      Graph (x.F.energy.power (23/15)) u y →
      let pre := f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L u))))
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label))
        (x.J (responseActiveSineReserveCut clock A G windows S actions pre)))
      let σ := (responseRetainedObservable c C R₀ patch).spectral rows
      let e := σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic D) v
      let out := x.J.symm (x.wait s (x.energyMap.symm e))
      ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph rows 2 out m ∧ ‖z‖ + ‖m‖ ≤ Q * ‖y‖ := by
  have hReserve := response_active_sine_reserve_cut_power clock A G windows S actions rows hF
    source fix (show (0 : ℝ) ≤ 23/15 by norm_num)
  obtain ⟨T, hT, hIn⟩ := response_ordinary_first_wait_probe w a rows W hx hF hAssigned label hL
    hK hEntry hRadial hRegular hReserve
  obtain ⟨F, hF₀, hExit⟩ := hForward
  refine ⟨M * (F * T), by positivity, ?_⟩
  intro R D t s u y hy pre v σ e out
  let cut := x.J.symm (w.W (responseProbe L (amplitude c.hbar label))
    (x.J (responseActiveSineReserveCut clock A G windows S actions pre)))
  obtain ⟨q, hq, hqn⟩ := hIn t u y hy
  change Graph (x.F.energy.power (23/15)) cut q at hq
  obtain ⟨g, hg, hgn⟩ := hExit cut (mem_univ _) q hq
  have hv : Graph (x.F.energy.power (23/15)) v g := by
    simpa only [cut, v, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using hg
  have hEvent : MeasurableSet (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic D :
      Set (ℝ × (ResponseRetainedRow → Prop))) :=
    (responseUncoveredHigh_measurable R).inter (measurable_fst measurableSet_Iic)
  have hvg : (rows.fock c.hbar).energy.graphBound (23/15) v (F * (T * ‖y‖)) := by
    rw [← hF]
    exact ⟨g, hv, hgn.trans (mul_le_mul_of_nonneg_left hqn hF₀)⟩
  obtain ⟨p, hp, hpn⟩ := (responseRetainedObservable c C R₀ patch).energy_graphBound rows hEvent hvg
  rw [← hF] at hp
  obtain ⟨z, m, hz, hm, hOut⟩ := hReturn s e p hp
  refine ⟨z, m, hz, hm, hOut.trans ?_⟩
  rw [mul_assoc M (F * T), mul_assoc F T]
  exact mul_le_mul_of_nonneg_left hpn hM

open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private graphBound_apply from QG.Scalar.Integration.Placement.RelativeOrders

/-- The entire incident-dyad middle series of the exact active sine reserve
can be fed to the original signed return at order `23/15`. The ordinary
factor bounds supply the higher graph used only beyond the polynomial cut. -/
theorem response_active_sine_reserve_middle_series_return
    (a : Shear c) (rows : Sectors x.H) (W : WhiteBasis)
    (hx : x.θ.boundary = a.boundary rows W) (hF : x.F = rows.fock c.hbar)
    (source : HeadBand x (fun j v => f.placement (f.binding (PhysicalClockFactor.Q clock j v))) r)
    (fix : ∀ j v,
      f.placement (f.binding ((physicalLevels src true).level 0 j v)) =
        (physicalLevels src true).level 0 j v)
    (hAssigned : Assigned x f) (hFactors : QG.Canonical.FactorBounds f)
    (label : Label) {L K M : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hEntry : ∀ u y : x.H.E, Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖))
    (hRadial : PowerOrderOn x.F.energy f.radial.symm univ (23/15) (23/15))
    (hRegular : PowerOrderOn x.F.energy f.regular.symm univ (23/15) (23/15))
    (hForward : PowerOrderOn x.F.energy (x.J.trans x.energyMap) univ (23/15) (23/15))
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) (x.J.symm (x.wait t (x.energyMap.symm v))) z ∧
        ResponseMomentGraph rows 2 (x.J.symm (x.wait t (x.energyMap.symm v))) m ∧
        ‖z‖ + ‖m‖ ≤ M * ‖y‖)
    (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop)) :
    ∃ b₀ ≥ (1 : ℝ), ∃ Q ≥ (0 : ℝ), ∀ (b : ℝ), b₀ ≤ b →
      ∀ (R N t s : ℝ), 1 ≤ N → ∀ (u y : x.H.E),
      Graph (x.F.energy.power (23/15)) u y →
      let v (j : ℕ) := x.F.energy.P (responseIncidentDyad j) u
      let pre (j : ℕ) := f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L (v j)))))
      let p (j : ℕ) := x.energyMap (w.W (responseProbe L (amplitude c.hbar label))
        (x.J (responseActiveSineReserveCut clock A G windows S actions (pre j))))
      let σ := (responseRetainedObservable c C R₀ patch).spectral rows
      let D (j : ℕ) := N * (1 + (2 : ℝ)^j) ^ b - 1
      ∃ mid, HasSum (fun j => σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D j)) (p j)) mid ∧
        let out := x.J.symm (x.wait s (x.energyMap.symm mid))
        ∃ z m, Graph ((rows.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph rows 2 out m ∧ ‖z‖ + ‖m‖ ≤ Q * ‖y‖ := by
  let probe := w.W (responseProbe L (amplitude c.hbar label))
  have hp : (0 : ℝ) ≤ 23/15 := by norm_num
  have hE := (freeOrbit x.F c.quantum).positive
  have hReserve {q : ℝ} (hq : 0 ≤ q) := response_active_sine_reserve_cut_power clock A G windows S actions
    rows hF source fix hq
  obtain ⟨B, hB⟩ := response_active_sine_reserve_cut_operator clock A G windows S actions rows hF source fix
  let T (t : ℝ) : Op x.H := unitaryOp (probe.trans x.energyMap) * unitaryOp x.J * B *
    unitaryOp (f.radial.symm.trans f.regular.symm) * x.F.free t *
    unitaryOp ((x.F.scaling L).trans x.energyMap)
  have hT (t : ℝ) (u : x.H.E) : T t u = x.energyMap (probe (x.J
      (responseActiveSineReserveCut clock A G windows S actions
        (f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L u)))))))) := by
    change x.energyMap (probe (x.J (B _))) = _
    rw [hB]
    rfl
  obtain ⟨A₁, hA₁, hSame⟩ := response_ordinary_first_wait_probe w a rows W hx hF hAssigned label hL
    hK hEntry hRadial hRegular (hReserve hp)
  obtain ⟨F, hF₀, hFwd⟩ := hForward
  have hFull (t : ℝ) (u y : x.H.E) (hy : Graph (x.F.energy.power (23/15)) u y) :
      x.F.energy.graphBound (23/15) (T t u) ((F * A₁) * ‖y‖) := by
    have h := graphBound_apply hF₀ hFwd (mem_univ _) (hSame t u y hy)
    simpa only [hT, probe, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, mul_assoc] using h
  obtain ⟨b, C₀, hb, hC₀, hOut⟩ := hAssigned.2.2.2.1 (23/15 + 1) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_ge b
  let m := n + 1
  have hbm : b ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr (Nat.le_succ n))
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  obtain ⟨d, C₁, hd, hC₁, hReg⟩ := (hFactors f.regular (by simp)).2 m hm
  obtain ⟨k, C₂, hk, hC₂, hRad⟩ := (hFactors f.radial (by simp)).2 d hd
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [hAssigned.1]
    exact QG.Canonical.graphControl_trans (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  obtain ⟨q, C₃, hq, hC₃, hMap⟩ := hMap k hk
  obtain ⟨C₄, hC₄, hCut⟩ := hReserve hm
  obtain ⟨C₅, hC₅, hProbe⟩ := response_literal_probe_cut_price w a rows W hx label hL
    (show 0 < m from Nat.succ_pos n)
  rw [← hF] at hProbe
  let B₀ := (max 1 L⁻¹) ^ q
  let C₆ := C₀ * (C₅ * (C₄ * (C₁ * (C₂ * (C₃ * B₀)))))
  have hC₆ : 0 ≤ C₆ := by positivity
  have hCap {cap : ℝ} (hcap : 0 ≤ cap) (t : ℝ) (u y : x.H.E) (hu : boundedEnergy x cap u)
      (hy : Graph (x.F.energy.power (23/15)) u y) :
      x.F.energy.graphBound (23/15 + 1) (T t u) (C₆ * (1 + cap)^q * ‖y‖) := by
    obtain ⟨y₁, hy₁, h₁⟩ := reached_wait_capped_power x.F.energy hE hcap hq hu
    have hY₁ : ‖y₁‖ ≤ (1 + cap)^q * ‖y‖ :=
      h₁.trans (mul_le_mul_of_nonneg_left (powerExpansive hE hp hy) (by positivity))
    have hScale : x.F.energy.graphBound q (x.F.scaling L u) (B₀ * ‖y₁‖) := by
      rw [hF] at hy₁ ⊢
      exact sharpReturn_scaling_power c rows hL hq hy₁
    obtain ⟨y₂, hy₂, h₂⟩ := hScale
    obtain ⟨y₃, hy₃, h₃⟩ := closing_apply_graphControl hMap hy₂
    obtain ⟨hy₄, h₄⟩ := response_free_energyGraph k t hy₃
    obtain ⟨y₅, hy₅, h₅⟩ := closing_apply_graphControl hRad hy₄
    obtain ⟨y₆, hy₆, h₆⟩ := closing_apply_graphControl hReg hy₅
    obtain ⟨y₇, hy₇, h₇⟩ := hCut _ (mem_univ _) _ hy₆
    let pre := f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L u))))
    let cut := responseActiveSineReserveCut clock A G windows S actions pre
    have hyJ : Graph (x.F.energy.power m) (x.J.symm (x.J cut)) y₇ := by
      rwa [LinearIsometryEquiv.symm_apply_apply]
    obtain ⟨y₈, hy₈, h₈⟩ := hProbe (x.J cut) y₇ hyJ
    obtain ⟨y₉, hy₉, h₉⟩ := powerMono hE hbm hy₈
    obtain ⟨z, hz, hzn⟩ := closing_apply_graphControl hOut hy₉
    refine ⟨z, ?_, hzn.trans ?_⟩
    · simpa only [hT, probe, cut, pre, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply] using hz
    · rw [h₄] at h₅
      have hB₀ : 0 ≤ B₀ := by positivity
      have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hY₁ hB₀)
      have h₃' := h₃.trans (mul_le_mul_of_nonneg_left h₂' hC₃.le)
      have h₅' := h₅.trans (mul_le_mul_of_nonneg_left h₃' hC₂.le)
      have h₆' := h₆.trans (mul_le_mul_of_nonneg_left h₅' hC₁.le)
      have h₇' := h₇.trans (mul_le_mul_of_nonneg_left h₆' hC₄)
      have h₈' := h₈.trans (mul_le_mul_of_nonneg_left h₇' (zero_le_one.trans hC₅))
      exact (mul_le_mul_of_nonneg_left (h₉.trans h₈') hC₀.le).trans_eq (by dsimp only [C₆]; ring)
  let Q := M * (F * A₁ + 2 * C₆)
  refine ⟨q + 1, by linarith, Q, by positivity, ?_⟩
  intro β hβ R N t s hN u y hy v pre p σ D
  obtain ⟨mid, hmid, z, hz, hzn⟩ := response_uncovered_middle_series_of_component rows hF C R₀ patch T
    hC₆ hq hβ hFull hCap R N t hN u y hy
  obtain ⟨z', m', hz', hm', hMix⟩ := hReturn s mid z hz
  refine ⟨mid, ?_, z', m', hz', hm', hMix.trans ?_⟩
  · simpa only [hT, v, pre, p, D, σ, probe] using hmid
  · have hDiv : 2 * C₆ / N ≤ 2 * C₆ := div_le_self (mul_nonneg (by norm_num) hC₆) hN
    have hN₀ : F * A₁ + 2 * C₆ / N ≤ F * A₁ + 2 * C₆ := add_le_add le_rfl hDiv
    exact (mul_le_mul_of_nonneg_left (hzn.trans (mul_le_mul_of_nonneg_right hN₀ (norm_nonneg _))) hM).trans_eq
      (mul_assoc _ _ _).symm

end Return

end QG.Scalar.Fields
