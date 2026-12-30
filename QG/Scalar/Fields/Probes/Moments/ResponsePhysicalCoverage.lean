import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

/-! Exact coverage test and spectral and returned graph bounds for the
uncovered high part of the first literal probe. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Scattering
open scoped Classical

namespace QG.Scalar.Fields

set_option autoImplicit false

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private boundedAdd from QG.Spectral.Continuous

private abbrev Readout := ℝ × (ResponseRetainedRow → Prop)

private def high (R : ℝ) : Set Readout := Prod.fst ⁻¹' Ioi R

private theorem high_measurable (R : ℝ) : MeasurableSet (high R) :=
  measurable_fst measurableSet_Ioi

private def candidate (R : ℝ) (i : ResponseRetainedRow) : Set Readout :=
  {z | R < z.1 ∧ z.2 i}

private theorem candidate_measurable (R : ℝ) (i : ResponseRetainedRow) :
    MeasurableSet (candidate R i) :=
  ((high_measurable R).mem.and ((measurable_pi_apply i).comp measurable_snd)).setOf

/-- Each admitted coefficient goes to the first eligible row in the chosen enumeration.
The row still has both its original price index and its ordinary dyad. -/
def responseRetainedEvent (R : ℝ) (order : ResponseRetainedRow ≃ ℕ) (i : ResponseRetainedRow) :
    Set Readout :=
  disjointed (fun n => candidate R (order.symm n)) (order i)

theorem responseRetainedEvent_measurable (R : ℝ) (order : ResponseRetainedRow ≃ ℕ)
    (i : ResponseRetainedRow) : MeasurableSet (responseRetainedEvent R order i) :=
  MeasurableSet.disjointed (fun n => candidate_measurable R (order.symm n)) (order i)

theorem responseRetainedEvent_apart (R : ℝ) (order : ResponseRetainedRow ≃ ℕ) :
    Pairwise (fun i j => Disjoint (responseRetainedEvent R order i) (responseRetainedEvent R order j)) :=
  fun _ _ h => disjoint_disjointed _ (fun hij => h (order.injective hij))

/-- An admitted coefficient still passes the test of the row that receives it. -/
theorem responseRetainedEvent_test (R : ℝ) (order : ResponseRetainedRow ≃ ℕ)
    (i : ResponseRetainedRow) {z : Readout} (hz : z ∈ responseRetainedEvent R order i) :
    R < z.1 ∧ z.2 i := by
  have h := disjointed_subset (fun n => candidate R (order.symm n)) (order i) hz
  rw [order.symm_apply_apply] at h
  exact h

private theorem retained_union (R : ℝ) (order : ResponseRetainedRow ≃ ℕ) :
    (⋃ i, responseRetainedEvent R order i) = ⋃ i, candidate R i := by
  unfold responseRetainedEvent
  rw [order.surjective.iUnion_comp, iUnion_disjointed, order.symm.surjective.iUnion_comp]

/-- The high event left over when every candidate row fails. -/
def responseUncoveredHigh (R : ℝ) : Set Readout := {z | R < z.1 ∧ ∀ i, ¬ z.2 i}

private theorem uncovered_eq_candidates (R : ℝ) :
    responseUncoveredHigh R = high R \ ⋃ i, candidate R i := by
  ext z
  simp only [responseUncoveredHigh, high, candidate, mem_ofPred_eq, Set.mem_sdiff, mem_preimage,
    mem_Ioi, mem_iUnion, not_exists]
  constructor
  · exact fun h => ⟨h.1, fun i hi => h.2 i hi.2⟩
  · exact fun h => ⟨h.1, fun i hi => h.2 i ⟨h.1, hi⟩⟩

private theorem uncovered_eq (R : ℝ) (order : ResponseRetainedRow ≃ ℕ) :
    responseUncoveredHigh R = high R \ ⋃ i, responseRetainedEvent R order i := by
  rw [retained_union, uncovered_eq_candidates]

theorem responseUncoveredHigh_measurable (R : ℝ) : MeasurableSet (responseUncoveredHigh R) := by
  rw [uncovered_eq_candidates]
  exact (high_measurable R).diff (MeasurableSet.iUnion (candidate_measurable R))

variable {c : Constants} {x : Realized c} {f : Factors x}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (R : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "A" => responseRetainedObservable c C R₀ patch
local notation "σ" => SpinShellObservable.spectral A S

/-- The retained row vector is a projection of the exact spectral entrance. -/
def responseRetainedVector (v : x.H.E) (i : ResponseRetainedRow) : x.H.E :=
  (σ).P (responseRetainedEvent R order i) v

/-- The high residual is a projection of the very same entrance. -/
def responseUncoveredVector (v : x.H.E) : x.H.E :=
  (σ).P (responseUncoveredHigh R) v

/-- Project the sum of the ordinary dyads at fixed carrying index, before lowering. -/
theorem responseCarrying_hasSum (v : x.H.E) (j : ℕ) :
    HasSum (fun d : ℤ => responseRetainedVector S C R₀ patch R order v (2, j, d))
      ((σ).P (⋃ d : ℤ, responseRetainedEvent R order (2, j, d)) v) := by
  apply spectral_hasSum σ _ (fun i => responseRetainedEvent_measurable R order (2, j, i)) _ v
  intro a b hab
  exact responseRetainedEvent_apart R order (fun h => hab (congrArg (fun i => i.2.2) h))

private theorem energy_marginal {U : Set ℝ} (hF : x.F = S.fock c.hbar) (hU : MeasurableSet U) :
    (σ).P (Prod.fst ⁻¹' U) = x.F.energy.P U := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  have hWave : ∀ᵐ k ∂volume, S.wave n (x.F.energy.P U v) k =
      ind U (freeTotal c.hbar k).1 • S.wave n v k := by
    rw [hF, ← boundedInd _ hU]
    exact (S.energy_graph (indBB hU).1 _ _).mp (graphBounded (S.fock c.hbar).energy (indBB hU) v) n
  filter_upwards [(A).event S _ (measurable_fst hU) v n, hWave] with k hk hw
  funext j
  rw [hk, hw]
  by_cases h : (freeTotal c.hbar k).1 ∈ U <;> simp [ind, responseRetainedObservable, h]

/-- The retained sum plus the exact uncovered projection exhausts the entire
ordinary high-energy projection. This identity places no support assumption on the input. -/
theorem responseRetained_high_split (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    HasSum (responseRetainedVector S C R₀ patch R order v)
      (x.F.energy.P (Ioi R) v - responseUncoveredVector S C R₀ patch R v) := by
  let U := ⋃ i, responseRetainedEvent R order i
  let E := responseUncoveredHigh R
  have hU : MeasurableSet U := MeasurableSet.iUnion (responseRetainedEvent_measurable R order)
  have hE : MeasurableSet E := responseUncoveredHigh_measurable R
  have hsum : ind U + ind E = ind (high R) := by
    funext z
    by_cases hz : z ∈ U
    · have hh : z ∈ high R := by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact (responseRetainedEvent_test R order i hi).1
      have hn : z ∉ E := by
        change z ∉ responseUncoveredHigh R
        rw [uncovered_eq R order]
        exact fun he => he.2 hz
      simp [ind, hz, hn, hh]
    · have he : z ∈ E ↔ z ∈ high R := by
        change z ∈ responseUncoveredHigh R ↔ _
        rw [uncovered_eq R order]
        exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
      by_cases hh : z ∈ high R
      · simp [ind, hz, he.mpr hh, hh]
      · simp [ind, hz, mt he.mp hh, hh]
  have hopp : (σ).P U v + (σ).P E v = x.F.energy.P (Ioi R) v := by
    rw [← boundedInd _ hU, ← boundedInd _ hE]
    rw [← boundedAdd _ (indBB hU) (indBB hE), hsum, boundedInd _ (high_measurable R)]
    exact DFunLike.congr_fun (energy_marginal S C R₀ patch hF measurableSet_Ioi) v
  change HasSum _ (_ - (σ).P E v)
  rw [← hopp, add_sub_cancel_right]
  exact spectral_hasSum σ _ (responseRetainedEvent_measurable R order)
    (responseRetainedEvent_apart R order) v

/-- Exact high coverage is equivalent to vanishing of the original spin coefficients
above the ceiling whenever all the retained shell tests fail. -/
theorem responseRetained_coverage_iff (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    HasSum (responseRetainedVector S C R₀ patch R order v) (x.F.energy.P (Ioi R) v) ↔
      ∀ n, ∀ᵐ k ∂volume, ∀ j, R < (freeTotal c.hbar k).1 →
        (∀ i, ¬ responseRetainedTest c C R₀ patch i k j) → S.wave n v k j = 0 := by
  have hSplit := responseRetained_high_split S C R₀ patch R order hF v
  have hz := (A).event_zero_iff S (responseUncoveredHigh_measurable R) v
  constructor
  · intro h
    have h0 : responseUncoveredVector S C R₀ patch R v = 0 :=
      sub_eq_self.mp (hSplit.unique h)
    intro n
    filter_upwards [(hz.mp h0) n] with k hk j hR hm
    exact hk j ⟨hR, hm⟩
  · intro h
    have h0 : responseUncoveredVector S C R₀ patch R v = 0 := by
      apply hz.mpr
      intro n
      filter_upwards [h n] with k hk j hj
      exact hk j hj.1 hj.2
    simpa only [h0, sub_zero] using hSplit

/-- The uncovered projection is entirely above the chosen ordinary-energy threshold. -/
theorem responseUncovered_above (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    x.F.energy.P (Ioi R) (responseUncoveredVector S C R₀ patch R v) =
      responseUncoveredVector S C R₀ patch R v := by
  rw [← energy_marginal S C R₀ patch hF measurableSet_Ioi, responseUncoveredVector]
  change ((σ).P (high R) * (σ).P (responseUncoveredHigh R)) v =
    (σ).P (responseUncoveredHigh R) v
  rw [← (σ).inter _ _ (high_measurable R) (responseUncoveredHigh_measurable R),
    inter_eq_right.mpr (fun _ hz => hz.1)]

/-- Projection of any physical shifted-energy graph commutes with the multiplier,
with contraction of its graph value on the uncovered event. -/
theorem responseUncovered_graph {p K : ℝ} {v : x.H.E}
    (hv : (S.fock c.hbar).energy.graphBound p v K) :
    (S.fock c.hbar).energy.graphBound p (responseUncoveredVector S C R₀ patch R v) K :=
  (A).energy_graphBound S (responseUncoveredHigh_measurable R) hv

/-- An extra shifted-energy power pays a factor of `(1 + R) ^ (-η)`
on the exact uncovered high event. -/
theorem responseUncovered_tail_graph (hF : x.F = S.fock c.hbar) (hR : 0 ≤ R)
    {p η K : ℝ} (hη : 0 ≤ η) {v : x.H.E}
    (hv : (S.fock c.hbar).energy.graphBound (p + η) v K) :
    (S.fock c.hbar).energy.graphBound p (responseUncoveredVector S C R₀ patch R v)
      ((1 + R) ^ (-η) * K) := by
  let e := responseUncoveredVector S C R₀ patch R v
  let E := (S.fock c.hbar).energy
  obtain ⟨z, hz, hzN⟩ := responseUncovered_graph S C R₀ patch R hv
  have hP : E.P (Ioi R) e = e := by
    simpa only [hF] using responseUncovered_above S C R₀ patch R hF v
  have hAE : ∀ᵐ s ∂E.law e, s ∈ Ioi R := by
    rw [← hP, projLaw E measurableSet_Ioi]
    exact ae_restrict_mem measurableSet_Ioi
  have hPos : 0 < 1 + R := by linarith
  obtain ⟨a, ha, haN⟩ := graphOfDomination (powerMeas p) (powerMeas (p + η)) hz
    (Real.rpow_nonneg hPos.le (-η)) (by
      filter_upwards [hAE] with s hs
      have hs' : R < s := hs
      have hb : 0 < 1 + s := by linarith
      have hCmp : (1 + s) ^ (-η) ≤ (1 + R) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos hPos (by linarith) (neg_nonpos.mpr hη)
      simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hb.le _)]
      have hEq : (1 + s) ^ p = (1 + s) ^ (-η) * (1 + s) ^ (p + η) := by
        rw [← Real.rpow_add hb]
        congr 1
        ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hCmp (Real.rpow_nonneg hb.le _))
  exact ⟨a, ha, haN.trans (mul_le_mul_of_nonneg_left hzN (Real.rpow_nonneg hPos.le _))⟩

/-- The Hilbert norm of the uncovered part of the actual probe is at most the
original incident norm, uniformly over signed wait times and ceilings. -/
theorem responsePostProbe_uncovered_norm (w : Field x) (label : Label) (L t : ℝ) (u : x.H.E) :
    let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
    ‖responseUncoveredVector S C R₀ patch R v‖ ≤ ‖u‖ := by
  intro v
  have h := (A).contract S (responseUncoveredHigh_measurable R) v
  simpa only [responseUncoveredVector, v, LinearIsometryEquiv.norm_map] using h

/-- The higher bound on the exact uncovered event, on the original bounded
incident branch. The incident ceiling and the high-event threshold are independent. -/
theorem responsePostProbe_uncovered_graph_of_cap
    (w : Field x) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) (label : Label) {L p : ℝ}
    (hL : 0 < L) (hp : 0 ≤ p) :
    ∃ loss ≥ (0 : ℝ), ∃ K > (0 : ℝ), ∀ (R : ℝ) {cap : ℝ}, 0 ≤ cap →
      ∀ (t : ℝ) {u y : x.H.E}, boundedEnergy x cap u →
      Graph (x.F.energy.power (23 / 15)) u y →
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
      (S.fock c.hbar).energy.graphBound p (responseUncoveredVector S C R₀ patch R v)
        (K * (1 + cap) ^ loss * ‖y‖) := by
  obtain ⟨loss, hLoss, K, hK, hProbe⟩ :=
    response_assigned_post_probe_spectral_of_cap w a S B hx hF h hFactors label hL hp
  refine ⟨loss, hLoss, K, hK, ?_⟩
  intro R cap hCap t u y hu hy v
  apply responseUncovered_graph
  have hv : x.F.energy.graphBound p v (K * (1 + cap) ^ loss * ‖y‖) := hProbe hCap t hu hy
  rwa [hF] at hv

/-- Without an incident cap, the same first returned graph is bounded in
terms of a higher incoming graph selected by the assigned factors. -/
theorem responsePostProbe_uncovered_return_first_of_higher_graph
    (w : Field x) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hMap : GraphControl x.F.energy x.energyMap) (label : Label)
    {L : ℝ} (hL : 0 < L) :
    ∃ q ≥ (0 : ℝ), ∃ K > (0 : ℝ), ∀ (R t s : ℝ) {u y : x.H.E},
      Graph (x.F.energy.power q) u y →
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
      let e := responseUncoveredVector S C R₀ patch R v
      (S.fock c.hbar).energy.graphBound 1 ((x.J.trans x.energyMap).symm (x.F.free s e))
        (Real.sqrt (‖e‖ * (K * ‖y‖))) := by
  obtain ⟨p, hp, D, hD, hReturn⟩ := response_wait_return_first_error S hF h
  obtain ⟨q, hq, K, hK, hProbe⟩ :=
    response_post_probe_spectral_of_higher_graph w a S B hx hF h hMap label hL hp
  refine ⟨q, hq, D * K, mul_pos hD hK, ?_⟩
  intro R t s u y hy v e
  have hv : x.F.energy.graphBound p v (K * ‖y‖) := hProbe t hy
  rw [hF] at hv
  simpa only [mul_assoc] using hReturn s e (responseUncovered_graph S C R₀ patch R hv)

/-- The first shifted cut-energy graph of the uncovered part after the actual
signed return, on the original bounded incident branch. -/
theorem responsePostProbe_uncovered_return_first_of_cap
    (w : Field x) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) (label : Label) {L : ℝ} (hL : 0 < L) :
    ∃ loss ≥ (0 : ℝ), ∃ K > (0 : ℝ), ∀ (R : ℝ) {cap : ℝ}, 0 ≤ cap →
      ∀ (t s : ℝ) {u y : x.H.E}, boundedEnergy x cap u →
      Graph (x.F.energy.power (23 / 15)) u y →
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
      let e := responseUncoveredVector S C R₀ patch R v
      (S.fock c.hbar).energy.graphBound 1
        ((x.J.trans x.energyMap).symm (x.F.free s e))
        (Real.sqrt (‖e‖ * (K * (1 + cap) ^ loss * ‖y‖))) := by
  obtain ⟨p, hp, D, hD, hReturn⟩ := response_wait_return_first_error S hF h
  obtain ⟨loss, hLoss, K, hK, hProbe⟩ :=
    responsePostProbe_uncovered_graph_of_cap S C R₀ patch w a B hx hF h hFactors label hL hp
  refine ⟨loss, hLoss, D * K, mul_pos hD hK, ?_⟩
  intro R cap hCap t s u y hu hy v e
  have hBound := hProbe R hCap t hu hy
  simpa only [mul_assoc] using hReturn s e hBound

end QG.Scalar.Fields
