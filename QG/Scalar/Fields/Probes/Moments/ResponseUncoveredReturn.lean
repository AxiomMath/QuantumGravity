import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage
import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredWaitPrefix

/-! An ordinary uncovered event and a summable far-upper part of the
literal spectral recovery after the first probe. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson QG.Recognition QG.Spectral QG.Scalar.Scattering

namespace QG.Scalar.Fields

set_option autoImplicit false

open private energy_marginal from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage
open private boundedAdd from QG.Spectral.Continuous
open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private response_projection_contract response_projection_supported from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- A sufficiently energetic one-particle TT coefficient cannot be
assigned to any of the three inverse-increase families. -/
theorem response_single_tt_uncovered (c : Constants) {C : ℝ} (hC : 0 < C) (R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (k : Shell 1) (j : Spins 1)
    (hj : j 0 ≠ sc) (hk : (1 + C) ^ 2 < frequency c (k 0)) (a : ResponseRetainedRow) :
    ¬ responseRetainedTest c C R₀ patch a k j := by
  intro h
  let e := frequency c (k 0)
  let d : ℝ := 2 ^ a.2.2
  have he : (1 + C) ^ 2 < e := hk
  have he₁ : 1 < e := by nlinarith
  have hCe : C ≤ e := by nlinarith
  have hd : 0 < d := by dsimp [d]; positivity
  by_cases ha : a.1 = 2
  · simp only [responseRetainedTest, ha, ite_true] at h
    have hClock : goodClock c (r a.2.1) k j := h.2.2.2.2.1
    have hCard := hClock.1
    have hMax : ((clockParticles c (r a.2.1) k j).filter fun i => j i ≠ sc).card ≤ 1 := by
      simpa using Finset.card_le_univ ((clockParticles c (r a.2.1) k j).filter fun i => j i ≠ sc)
    omega
  · simp only [responseRetainedTest, ha, ite_false] at h
    have hE : Body.energy c k = e := by
      simp [Body.energy, e]
    have hLo : d / C ≤ e := by
      simpa only [hE] using h.2.2.2.1.1
    have hd' : d ≤ e ^ 2 := by
      calc
        d ≤ e * C := (div_le_iff₀ hC).mp hLo
        _ ≤ e ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hCe (zero_le_one.trans he₁.le)
    have hTT : ResponseMaxTTIn c (Ioi (d ^ (3 / 20 : ℝ))) k j := by
      refine ⟨0, hj, ?_, fun i _ => ?_⟩
      · change d ^ (3 / 20 : ℝ) < e
        calc
          _ ≤ (e ^ (2 : ℕ)) ^ (3 / 20 : ℝ) := Real.rpow_le_rpow hd.le hd' (by norm_num)
          _ < (e ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (one_lt_pow₀ he₁ (by decide)) (by norm_num)
          _ = e := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (zero_le_one.trans he₁.le)]
      · exact le_of_eq (congrArg (fun i => frequency c (k i)) (Subsingleton.elim i 0))
    exact h.2.2.2.2.1 hTT

variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))

/-- On a bounded incident piece the high tail beyond a sufficiently
large polynomial of the incident cap gains one inverse cap in any fixed
spectral output graph. The mask is the exact uncovered event. -/
theorem response_uncovered_far_band (w : Field x) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) (label : Label) {L p : ℝ}
    (hL : 0 < L) (hp : 0 ≤ p) :
    ∃ b ≥ (1 : ℝ), ∃ K > (0 : ℝ), ∀ (R M : ℝ), 1 ≤ M →
      ∀ {cap : ℝ}, 0 ≤ cap → ∀ (t : ℝ) {u y : x.H.E},
      boundedEnergy x cap u → Graph (x.F.energy.power (23/15)) u y →
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
      (S.fock c.hbar).energy.graphBound p
        (responseUncoveredVector S C R₀ patch (max R (M * (1 + cap) ^ b - 1)) v)
        (K / M * ((1 + cap)⁻¹ * ‖y‖)) := by
  obtain ⟨loss, hloss, K, hK, hGraph⟩ :=
    response_assigned_post_probe_spectral_of_cap w a S B hx hF h hFactors label hL
      (show 0 ≤ p + 1 by linarith)
  refine ⟨loss + 1, by linarith, K, hK, ?_⟩
  intro R M hM cap hcap t u y hu hy v
  let D := max R (M * (1 + cap) ^ (loss + 1) - 1)
  have hc : 0 < 1 + cap := by linarith
  have hPow : 1 ≤ (1 + cap) ^ (loss + 1) := Real.one_le_rpow (by linarith) (by linarith)
  have hOne : 1 ≤ M * (1 + cap) ^ (loss + 1) := one_le_mul_of_one_le_of_one_le hM hPow
  have hD : 0 ≤ D := (sub_nonneg.mpr hOne).trans (le_max_right _ _)
  have hBase : M * (1 + cap) ^ (loss + 1) ≤ 1 + D := by
    linarith only [show M * (1 + cap) ^ (loss + 1) - 1 ≤ D from le_max_right _ _]
  obtain ⟨z, hz, hzN⟩ := hGraph hcap t hu hy
  have hv : (S.fock c.hbar).energy.graphBound (p + 1) v (K * (1 + cap) ^ loss * ‖y‖) := by
    change Graph (x.F.energy.power (p + 1)) v z at hz
    rw [hF] at hz
    exact ⟨z, hz, hzN⟩
  obtain ⟨g, hg, hgN⟩ := responseUncovered_tail_graph S C R₀ patch D hF hD
    (show (0 : ℝ) ≤ 1 by norm_num) hv
  change ‖g‖ ≤ (1 + D) ^ (-(1 : ℝ)) * (K * (1 + cap) ^ loss * ‖y‖) at hgN
  have hInv : (1 + D) ^ (-(1 : ℝ)) ≤ (M * (1 + cap) ^ (loss + 1))⁻¹ := by
    rw [Real.rpow_neg (by linarith : 0 ≤ 1 + D), Real.rpow_one]
    exact inv_anti₀ (zero_lt_one.trans_le hOne) hBase
  refine ⟨g, hg, hgN.trans ?_⟩
  calc
    _ ≤ (M * (1 + cap) ^ (loss + 1))⁻¹ * (K * (1 + cap) ^ loss * ‖y‖) :=
      mul_le_mul_of_nonneg_right hInv (by positivity)
    _ = _ := by
      rw [Real.rpow_add hc, Real.rpow_one]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hc loss), ne_of_gt hc, ne_of_gt (zero_lt_one.trans_le hM)]

/-- Incident bands are disjointed ordinary caps at energies `2^j`. -/
def responseIncidentDyad (j : ℕ) : Set ℝ :=
  disjointed (fun l : ℕ => Iic ((2 : ℝ) ^ l)) j

theorem responseIncidentDyad_hasSum (v : x.H.E) :
    HasSum (fun j => x.F.energy.P (responseIncidentDyad j) v) v := by
  have hm (j : ℕ) : MeasurableSet (responseIncidentDyad j) :=
    MeasurableSet.disjointed (fun _ => measurableSet_Iic) j
  have hU : (⋃ j, responseIncidentDyad j) = univ := by
    unfold responseIncidentDyad
    rw [iUnion_disjointed, eq_univ_iff_forall]
    intro e
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt e (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨j, hj.le⟩
  simpa only [hU, x.F.energy.unit, one_apply_eq_self] using
    spectral_hasSum x.F.energy responseIncidentDyad hm (fun _ _ h => disjoint_disjointed _ h) v

private theorem response_graph_geometric_series {H : Hilbert} (F : Spectrum H)
    (hF : F.nonnegative) {p K γ : ℝ} (hp : 0 ≤ p) (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (e : ℕ → H.E) (hRow : ∀ j, F.graphBound p (e j) (K * γ^j)) :
    ∃ E : H.E, HasSum e E ∧ F.graphBound p E (K / (1 - γ)) := by
  choose g hg hgN using hRow
  have hSum := (summable_geometric_of_lt_one hγ₀ hγ).mul_left K
  have hG : Summable (fun j => ‖g j‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hgN hSum
  have hEN (j : ℕ) : ‖e j‖ ≤ K * γ^j := by
    obtain ⟨z, hz, hzN⟩ := powerMono hF hp (hg j)
    rw [← (powerZero _ _ _).mp hz] at hzN
    exact hzN.trans (hgN j)
  have hE : Summable e := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hEN hSum).of_norm
  have hGraph : Graph (F.power p) (∑' j, e j) (∑' j, g j) := by
    let A := F.power p
    apply graphLimit (powerClosed _ p) hE.hasSum hG.of_norm.hasSum
    filter_upwards with J
    have hFull : (∑ j ∈ J, (e j, g j)) ∈ A.graph :=
      A.graph.sum_mem (fun j _ => graphMem.mp (hg j))
    rw [show (∑ j ∈ J, (e j, g j)) = (∑ j ∈ J, e j, ∑ j ∈ J, g j) by
      ext <;> simp only [Prod.fst_sum, Prod.snd_sum]] at hFull
    exact graphMem.mpr hFull
  refine ⟨∑' j, e j, hE.hasSum, ∑' j, g j, hGraph, ?_⟩
  refine (norm_tsum_le_tsum_norm hG).trans ((hG.tsum_le_tsum hgN hSum).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ, div_eq_mul_inv]

/-- The portion lying beyond the polynomial outgoing cap for each incident
dyad sums in any fixed spectral graph, with no cap on the incident vector. -/
theorem response_uncovered_far_series (w : Field x) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) (label : Label) {L p : ℝ}
    (hL : 0 < L) (hp : 0 ≤ p) :
    ∃ b ≥ (1 : ℝ), ∃ K > (0 : ℝ), ∀ (R M : ℝ), 1 ≤ M →
      ∀ (t : ℝ) {u y : x.H.E}, Graph (x.F.energy.power (23/15)) u y →
      let uⱼ := fun j => x.F.energy.P (responseIncidentDyad j) u
      let v := fun j => x.energyMap (w.W (responseProbe L (amplitude c.hbar label))
        (x.wait t (x.F.scaling L (uⱼ j))))
      let e := fun j => responseUncoveredVector S C R₀ patch
        (max R (M * (1 + (2 : ℝ)^j) ^ b - 1)) (v j)
      ∃ E : x.H.E, HasSum e E ∧ (S.fock c.hbar).energy.graphBound p E (K / M * ‖y‖) := by
  obtain ⟨b, hb, K, hK, hFar⟩ := response_uncovered_far_band S C R₀ patch w a B hx hF h hFactors label hL hp
  refine ⟨b, hb, 2 * K, by positivity, ?_⟩
  intro R M hM t u y hy uⱼ v e
  have hM₀ := zero_lt_one.trans_le hM
  have hRow (j : ℕ) : (S.fock c.hbar).energy.graphBound p (e j)
      (K / M * ((1 / 2 : ℝ)^j * ‖y‖)) := by
    have hm : MeasurableSet (responseIncidentDyad j) :=
      MeasurableSet.disjointed (fun _ => measurableSet_Iic) j
    have hu : boundedEnergy x ((2 : ℝ)^j) (uⱼ j) := by
      change (x.F.energy.P (Iic ((2 : ℝ)^j)) * x.F.energy.P (responseIncidentDyad j)) u = _
      have hSub : responseIncidentDyad j ⊆ Iic ((2 : ℝ)^j) :=
        disjointed_subset (fun l : ℕ => Iic ((2 : ℝ)^l)) j
      rw [← x.F.energy.inter _ _ measurableSet_Iic hm, inter_eq_right.mpr hSub]
    obtain ⟨z, hz, hzN⟩ := hFar R M hM (by positivity) t hu (projectionGraph hm (powerMeas _) hy)
    have hInv : (1 + (2 : ℝ)^j)⁻¹ ≤ (1 / 2 : ℝ)^j := by
      rw [div_pow, one_pow, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    refine ⟨z, hz, hzN.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hInv (response_projection_contract x.F.energy hm y)
        (norm_nonneg _) (by positivity)) (div_nonneg hK.le hM₀.le)
  have hRows (j : ℕ) : (S.fock c.hbar).energy.graphBound p (e j)
      ((K / M * ‖y‖) * (1 / 2 : ℝ)^j) := by
    convert hRow j using 1
    ring
  obtain ⟨E, hE, z, hz, hzN⟩ := response_graph_geometric_series _ (S.energyScale c.quantum).nonnegative
    hp (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) e hRows
  refine ⟨E, hE, z, hz, hzN.trans_eq ?_⟩
  ring

/-- The complementary piece on each incident dyad is precisely its
uncovered output above `R` and at or below `D`. -/
theorem response_uncovered_middle_event (R D : ℝ) (v : x.H.E) :
    let σ := (responseRetainedObservable c C R₀ patch).spectral S
    responseUncoveredVector S C R₀ patch R v -
      responseUncoveredVector S C R₀ patch (max R D) v =
        σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic D) v := by
  intro σ
  let low := responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic D
  let high := responseUncoveredHigh (max R D)
  have hLow : MeasurableSet low :=
    (responseUncoveredHigh_measurable R).inter (measurable_fst measurableSet_Iic)
  have hHigh : MeasurableSet high := responseUncoveredHigh_measurable (max R D)
  have heq : ind low + ind high = ind (responseUncoveredHigh R) := by
    funext z
    change ind low z + ind high z = _
    by_cases hz : z ∈ responseUncoveredHigh R
    · by_cases hD : z.1 ≤ D
      · have hl : z ∈ low := ⟨hz, hD⟩
        have hh : z ∉ high := fun h => (not_lt_of_ge hD) ((le_max_right R D).trans_lt h.1)
        simp [ind, hz, hl, hh]
      · have hl : z ∉ low := fun h => hD h.2
        have hh : z ∈ high := ⟨max_lt hz.1 (lt_of_not_ge hD), hz.2⟩
        simp [ind, hz, hl, hh]
    · have hl : z ∉ low := fun h => hz h.1
      have hh : z ∉ high := fun h => hz ⟨(le_max_left R D).trans_lt h.1, h.2⟩
      simp [ind, hz, hl, hh]
  have hSum : σ.P low v + σ.P high v = σ.P (responseUncoveredHigh R) v := by
    rw [← boundedInd _ hLow, ← boundedInd _ hHigh,
      ← boundedAdd σ (indBB hLow) (indBB hHigh), heq, boundedInd _ (responseUncoveredHigh_measurable R)]
  change σ.P (responseUncoveredHigh R) v - σ.P high v = σ.P low v
  rw [← hSum, add_sub_cancel_right]

/-- Decompose the literal uncovered high output by incident dyads. The
far-upper series lies in the source graph of the actual signed inverse.
The remaining exact series uses the middle event on each dyad. -/
theorem response_uncovered_far_signed_return (w : Field x) (a : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) (label : Label) {L : ℝ} (hL : 0 < L)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hReturn : ∀ (s : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      let out := x.J.symm (x.wait s (x.energyMap.symm v))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph S 2 out m ∧ ‖z‖ + ‖m‖ ≤ K₀ * ‖y‖) :
    ∃ b ≥ (1 : ℝ), ∃ K > (0 : ℝ), ∀ (R M : ℝ), 1 ≤ M →
      ∀ (t s : ℝ) {u y : x.H.E}, Graph (x.F.energy.power (23/15)) u y →
      let T := (((x.F.scaling L).trans (x.wait t)).trans
        (w.W (responseProbe L (amplitude c.hbar label)))).trans x.energyMap
      let v := fun j => T (x.F.energy.P (responseIncidentDyad j) u)
      let D := fun j : ℕ => M * (1 + (2 : ℝ)^j) ^ b - 1
      let e := fun j => responseUncoveredVector S C R₀ patch (max R (D j)) (v j)
      let σ := (responseRetainedObservable c C R₀ patch).spectral S
      ∃ E : x.H.E, HasSum e E ∧
        HasSum (fun j => σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D j)) (v j))
          (responseUncoveredVector S C R₀ patch R (T u) - E) ∧
        let out := x.J.symm (x.wait s (x.energyMap.symm E))
        ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph S 2 out m ∧ ‖z‖ + ‖m‖ ≤ K / M * ‖y‖ := by
  obtain ⟨b, hb, K, hK, hFar⟩ :=
    response_uncovered_far_series S C R₀ patch w a B hx hF h hFactors label hL
      (show (0 : ℝ) ≤ 23/15 by norm_num)
  refine ⟨b, hb, (K₀ + 1) * K, by positivity, ?_⟩
  intro R M hM t s u y hy T v D e σ
  obtain ⟨E, hEs, yE, hE, hEN⟩ := hFar R M hM t hy
  change HasSum e E at hEs
  have hv : HasSum v (T u) := (responseIncidentDyad_hasSum u).map T T.continuous
  have hAll := hv.mapL (σ.P (responseUncoveredHigh R))
  have hMiddle := hAll.sub hEs
  have hSource : Graph (x.F.energy.power (23/15)) E yE := by rwa [hF]
  obtain ⟨z, m, hz, hm, hZM⟩ := hReturn s E yE hSource
  refine ⟨E, hEs, hMiddle.congr_fun (fun j => ?_), z, m, hz, hm, hZM.trans ?_⟩
  · exact (response_uncovered_middle_event S C R₀ patch R (D j) (v j)).symm
  · calc
      K₀ * ‖yE‖ ≤ (K₀ + 1) * (K / M * ‖y‖) :=
        mul_le_mul (by linarith) hEN (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem response_incident_norm (j : ℕ) (u y : x.H.E)
    (hy : Graph (x.F.energy.power (23/15)) u y) :
    ‖x.F.energy.P (responseIncidentDyad j) u‖ ≤
      ((2 : ℝ)^j / 2) ^ (-(23/15 : ℝ)) * ‖y‖ := by
  let F := x.F.energy
  let B := (2 : ℝ)^j / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hm : MeasurableSet (responseIncidentDyad j) :=
    MeasurableSet.disjointed (fun _ => measurableSet_Iic) j
  let v := F.P (responseIncidentDyad j) u
  have hSupp : ∀ᵐ r ∂F.law v, B ≤ 1 + r := by
    filter_upwards [response_projection_supported F hm u,
      positiveAE (freeOrbit x.F c.quantum).positive v] with e he he₀
    cases j with
    | zero =>
      simp only [B, pow_zero]
      linarith
    | succ j =>
      have he' : e ∈ Iic ((2 : ℝ)^(j+1)) ∩ ⋂ i < j+1, (Iic ((2 : ℝ)^i))ᶜ := by
        simpa only [responseIncidentDyad, disjointed_eq_inter_compl] using he
      have hOut : e ∉ Iic ((2 : ℝ)^j) :=
        mem_iInter.mp (mem_iInter.mp he'.2 j) (Nat.lt_succ_self j)
      have hLo : (2 : ℝ)^j < e := lt_of_not_ge hOut
      simp only [B, pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
  obtain ⟨z, hz, hzN⟩ := graphOfDomination (S := F) bbOne.1 (powerMeas (23/15))
    (projectionGraph hm (powerMeas _) hy) (Real.rpow_nonneg hB.le _) (by
      filter_upwards [hSupp] with e he
      have he₀ : 0 < 1 + e := hB.trans_le he
      simp only [Pi.one_apply, norm_one, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he₀.le _)]
      calc
        1 = B ^ (-(23/15 : ℝ)) * B ^ (23/15 : ℝ) := by
          rw [← Real.rpow_add hB, neg_add_cancel, Real.rpow_zero]
        _ ≤ B ^ (-(23/15 : ℝ)) * (1+e) ^ (23/15 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB.le he (by norm_num)) (by positivity))
  rw [graphUnique hz (graphOne F v)] at hzN
  exact hzN.trans (mul_le_mul_of_nonneg_left (response_projection_contract F hm y) (by positivity))

/-- For any strictly sublinear growth of the output ceiling in the
incident dyad, the exact uncovered outputs sum at the source order
of the literal return. Only the Hilbert isometry of the probe word
is needed in this part. -/
theorem response_uncovered_sublinear_series (hF : x.F = S.fock c.hbar)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (T : Unitary x.H x.H)
    (R : ℝ) {u y : x.H.E} (hy : Graph (x.F.energy.power (23/15)) u y) :
    let σ := (responseRetainedObservable c C R₀ patch).spectral S
    let D := fun j : ℕ => ((2 : ℝ)^j)^θ - 1
    let v := fun j => T (x.F.energy.P (responseIncidentDyad j) u)
    let e := fun j => σ.P (responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D j)) (v j)
    ∃ E : x.H.E, HasSum e E ∧
      (S.fock c.hbar).energy.graphBound (23/15) E
        ((2 : ℝ) ^ (23/15 : ℝ) * ‖y‖ / (1 - (2 : ℝ) ^ ((θ - 1) * (23/15)))) := by
  intro σ D v e
  let α : ℝ := 23 / 15
  let γ := (2 : ℝ)^((θ-1)*α)
  have hα : 0 ≤ α := by norm_num [α]
  have hγ₀ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ : γ < 1 := by
    dsimp [γ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (sub_neg.mpr hθ) (by norm_num [α]))
  apply response_graph_geometric_series _ (S.energyScale c.quantum).nonnegative hα hγ₀ hγ
  intro j
  let U := responseUncoveredHigh R ∩ Prod.fst ⁻¹' Iic (D j)
  have hU : MeasurableSet U :=
    (responseUncoveredHigh_measurable R).inter (measurable_fst measurableSet_Iic)
  have hCap : boundedEnergy x (D j) (e j) := by
    change x.F.energy.P (Iic (D j)) (σ.P U (v j)) = σ.P U (v j)
    rw [← energy_marginal S C R₀ patch hF measurableSet_Iic]
    change (σ.P (Prod.fst ⁻¹' Iic (D j)) * σ.P U) (v j) = _
    rw [← σ.inter _ _ (measurable_fst measurableSet_Iic) hU,
      inter_eq_right.mpr (fun _ hz => hz.2)]
  have hD : 0 ≤ D j := by
    dsimp [D]
    exact sub_nonneg.mpr (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hθ₀)
  obtain ⟨z, hz, hzN⟩ := response_wait_return_source_graph_of_cap hD hCap
  rw [hF] at hz
  have hNorm : ‖e j‖ ≤ ((2 : ℝ)^j / 2)^(-α) * ‖y‖ := by
    exact ((responseRetainedObservable c C R₀ patch).contract S hU (v j)).trans
      ((T.norm_map _).trans_le (response_incident_norm j u y hy))
  refine ⟨z, hz, hzN.trans ?_⟩
  change (1 + D j)^α * ‖e j‖ ≤ ((2 : ℝ)^α * ‖y‖) * γ^j
  refine (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq ?_
  let b : ℝ := (2 : ℝ)^j
  have hb : 0 < b := by dsimp [b]; positivity
  have hD' : 1 + D j = b^θ := by dsimp [D, b]; ring
  rw [hD', ← Real.rpow_mul hb.le, Real.div_rpow hb.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have hPow : b^(θ * α + -α) = γ^j := by
    rw [show θ*α + -α = (θ - 1)*α by ring]
    dsimp [b, γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = b^(θ * α) * b^(-α) * (2 : ℝ)^α * ‖y‖ := by ring
    _ = b^(θ * α + -α) * (2 : ℝ)^α * ‖y‖ := by rw [Real.rpow_add hb]
    _ = _ := by rw [hPow]; ring

end QG.Scalar.Fields
