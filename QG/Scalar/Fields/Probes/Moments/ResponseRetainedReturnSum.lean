import QG.Scalar.Fields.Probes.Moments.ResponseUncoveredReturn
import QG.Scalar.Fields.Occupation.SpatialEnergy

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

set_option autoImplicit false

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

private theorem projection_sq_hasSum {H : Hilbert} {Y : Type} {ι : Type*}
    [MeasurableSpace Y] [Countable ι] (σ : Spectral H Y) (D : ι → Set Y)
    (hD : ∀ i, MeasurableSet (D i)) (hApart : Pairwise (fun i j => Disjoint (D i) (D j)))
    (v : H.E) :
    HasSum (fun i => ‖σ.P (D i) v‖ ^ 2) (‖σ.P (⋃ i, D i) v‖ ^ 2) := by
  have h := ((spectral_hasSum σ D hD hApart v).mapL (innerSL ℂ v)).mapL Complex.reCLM
  have hProj (U : Set Y) (hU : MeasurableSet U) :
      (⟪v, σ.P U v⟫_ℂ).re = ‖σ.P U v‖ ^ 2 := by
    exact congrArg Complex.re ((fromSpectral σ).toEvents.expect hU v)
  simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, innerSL_apply_apply,
    hProj _ (hD _), hProj _ (MeasurableSet.iUnion hD)] using h

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (R : ℝ) (order : ResponseRetainedRow ≃ ℕ)

local notation "A" => responseRetainedObservable c C R₀ patch
local notation "σ" => SpinShellObservable.spectral A S
local notation "D" => responseRetainedEvent R order
local notation "row" => responseRetainedVector S C R₀ patch R order

/-- Exact Parseval identity for the retained projections on the original spectral column. -/
theorem responseRetained_norm_sq_hasSum (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    HasSum (fun i => ‖row v i‖ ^ 2)
      (‖x.F.energy.P (Ioi R) v - responseUncoveredVector S C R₀ patch R v‖ ^ 2) := by
  have hs := projection_sq_hasSum σ D (responseRetainedEvent_measurable R order)
    (responseRetainedEvent_apart R order) v
  have hVec := spectral_hasSum σ D (responseRetainedEvent_measurable R order)
    (responseRetainedEvent_apart R order) v
  rw [hVec.unique (responseRetained_high_split S C R₀ patch R order hF v)] at hs
  exact hs

/-- The shifted graph of the exact retained column is obtained by masking the
same graph value on the same events. Its row values retain their square norm. -/
theorem responseRetained_graph_sq (hF : x.F = S.fock c.hbar) {p : ℝ} {v y : x.H.E}
    (hy : Graph (x.F.energy.power p) v y) :
    (∀ i, Graph (x.F.energy.power p) (row v i) (row y i)) ∧
      Summable (fun i => ‖row y i‖ ^ 2) ∧
      (∑' i, ‖row y i‖ ^ 2) ≤ ‖y‖ ^ 2 := by
  have hs := projection_sq_hasSum σ D (responseRetainedEvent_measurable R order)
    (responseRetainedEvent_apart R order) y
  refine ⟨?_, hs.summable, ?_⟩
  · intro i
    rw [hF] at hy ⊢
    exact (A).energy_graph S (powerMeas p) (responseRetainedEvent_measurable R order i) hy
  · change (∑' i, ‖(σ).P (D i) y‖ ^ 2) ≤ ‖y‖ ^ 2
    rw [hs.tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((A).contract S (MeasurableSet.iUnion (responseRetainedEvent_measurable R order)) y) 2


/-- The exact signed inverse carries the same projections. A common source
graph bound on the signed inverse pays the returned square-sum without
requiring the returned rows to be supported in disjoint events. -/
theorem responseRetained_return_square_of_graph (hF : x.F = S.fock c.hbar)
    {p B : ℝ}
    (hReturn : ∀ (s : ℝ) (v y : x.H.E), Graph (x.F.energy.power p) v y →
      let out := (x.J.trans x.energyMap).symm (x.F.free s v)
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph S 2 out m ∧ ‖z‖ + ‖m‖ ≤ B * ‖y‖)
    (s : ℝ) {v y : x.H.E} (hy : Graph (x.F.energy.power p) v y) :
    let out := fun i => (x.J.trans x.energyMap).symm (x.F.free s (row v i))
    ∃ z m : ResponseRetainedRow → x.H.E,
      (∀ i, Graph ((S.fock c.hbar).energy.power (1/2)) (out i) (z i) ∧
        ResponseMomentGraph S 2 (out i) (m i)) ∧
      Summable (fun i => (‖z i‖ + ‖m i‖)^2) ∧
      (∑' i, (‖z i‖ + ‖m i‖)^2) ≤ (B * ‖y‖)^2 := by
  intro out
  obtain ⟨hRow, hSum, hNorm⟩ := responseRetained_graph_sq S C R₀ patch R order hF hy
  have hOut (i : ResponseRetainedRow) := hReturn s (row v i) (row y i) (hRow i)
  choose z m hz hm hBound using hOut
  have hLe (i : ResponseRetainedRow) : (‖z i‖ + ‖m i‖)^2 ≤ B^2 * ‖row y i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hBound i) 2
  have hMajor : Summable (fun i => B^2 * ‖row y i‖^2) := hSum.mul_left _
  have hSummable : Summable (fun i => (‖z i‖ + ‖m i‖)^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hLe hMajor
  refine ⟨z, m, fun i => ⟨hz i, hm i⟩, hSummable, ?_⟩
  calc
    _ ≤ ∑' i, B^2 * ‖row y i‖^2 := hSummable.tsum_le_tsum hLe hMajor
    _ = B^2 * ∑' i, ‖row y i‖^2 := tsum_mul_left
    _ ≤ B^2 * ‖y‖^2 := mul_le_mul_of_nonneg_left hNorm (sq_nonneg B)
    _ = (B * ‖y‖)^2 := (mul_pow _ _ _).symm

variable {f : Factors x}

/-- Assigned spectral transport supplies the two row graphs at some fixed
incoming graph order. Energy is commuted through the actual signed flight
before applying the literal inverse. -/
theorem responseRetained_signed_inverse_graph (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) :
    ∃ p ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ (s : ℝ) (v y : x.H.E), Graph (x.F.energy.power p) v y →
      let out := (x.J.trans x.energyMap).symm (x.F.free s v)
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) out z ∧
        ResponseMomentGraph S 2 out m ∧ ‖z‖ + ‖m‖ ≤ B * ‖y‖ := by
  let E := (S.fock c.hbar).energy
  have hU : GraphControl E (x.J.trans x.energyMap).symm := by
    change GraphControl (S.fock c.hbar).energy _
    rw [← hF]
    exact h.2.2.2.2
  obtain ⟨p, B, hp, hB, hApply⟩ := hU 1 zero_le_one
  let M := Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  refine ⟨p, hp, (1 + M) * B, by positivity, fun s v y hy => ?_⟩
  obtain ⟨hFree, hNorm⟩ := response_free_energyGraph p s hy
  have hFree' : Graph (E.power p) (x.F.free s v) (x.F.free s y) := by
    simpa only [E, ← hF] using hFree
  obtain ⟨z, hz, hzN⟩ := hApply ⟨_, hFree'.choose⟩
  rw [graphValue hFree' _, hNorm] at hzN
  obtain ⟨a, ha, haN⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hz
  obtain ⟨b, hb, hbN⟩ := response_momentGraph_of_energy S c.quantum 2
    (by simpa only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0)] using hz)
  refine ⟨a, b, ha, hb, (add_le_add haN hbN).trans ?_⟩
  change ‖z‖ + M * ‖z‖ ≤ (1 + M) * B * ‖y‖
  calc
    _ = (1 + M) * ‖z‖ := by ring
    _ ≤ (1 + M) * (B * ‖y‖) := mul_le_mul_of_nonneg_left hzN (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- The retained returned-row square-sum on the actual first signed probe,
on the full domain of the selected higher incident graph. Both signed dates
and all the original disjoint row events use the same constant. -/
theorem responsePostProbe_retained_return_square_of_higher_graph
    (w : Field x) (a : Shear c) (W : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S W) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hMap : GraphControl x.F.energy x.energyMap)
    (label : Label) {L : ℝ} (hL : 0 < L) :
    ∃ q ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ (R t s : ℝ) {u y : x.H.E},
      Graph (x.F.energy.power q) u y →
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
      let out := fun i => (x.J.trans x.energyMap).symm
        (x.F.free s (responseRetainedVector S C R₀ patch R order v i))
      ∃ z m : ResponseRetainedRow → x.H.E,
        (∀ i, Graph ((S.fock c.hbar).energy.power (1/2)) (out i) (z i) ∧
          ResponseMomentGraph S 2 (out i) (m i)) ∧
        Summable (fun i => (‖z i‖ + ‖m i‖)^2) ∧
        (∑' i, (‖z i‖ + ‖m i‖)^2) ≤ (K * ‖y‖)^2 := by
  obtain ⟨p, hp, B, hB, hReturn⟩ := responseRetained_signed_inverse_graph S hF h
  obtain ⟨q, hq, K, hK, hProbe⟩ :=
    response_post_probe_spectral_of_higher_graph w a S W hx hF h hMap label hL hp
  refine ⟨q, hq, B * K, by positivity, ?_⟩
  intro R t s u y hy v out
  obtain ⟨d, hd, hdN⟩ := hProbe t hy
  obtain ⟨z, m, hen, hs, hBd⟩ :=
    responseRetained_return_square_of_graph S C R₀ patch R order hF hReturn s hd
  refine ⟨z, m, hen, hs, hBd.trans ?_⟩
  rw [mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdN hB) 2


/-- At the original incident order, a common incident ceiling pays the exact
retained returned-row square-sum. The cap enters polynomially and the
bounds are uniform over both wait dates and the retained high threshold. -/
theorem responsePostProbe_retained_return_square_of_cap
    (w : Field x) (a : Shear c) (W : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S W) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hFactors : QG.Canonical.FactorBounds f)
    (label : Label) {L : ℝ} (hL : 0 < L) :
    ∃ loss ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ (R t s : ℝ) {cap : ℝ}, 0 ≤ cap →
      ∀ {u y : x.H.E}, boundedEnergy x cap u →
      Graph (x.F.energy.power (23/15)) u y →
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
      let out := fun i => (x.J.trans x.energyMap).symm
        (x.F.free s (responseRetainedVector S C R₀ patch R order v i))
      ∃ z m : ResponseRetainedRow → x.H.E,
        (∀ i, Graph ((S.fock c.hbar).energy.power (1/2)) (out i) (z i) ∧
          ResponseMomentGraph S 2 (out i) (m i)) ∧
        Summable (fun i => (‖z i‖ + ‖m i‖)^2) ∧
        (∑' i, (‖z i‖ + ‖m i‖)^2) ≤ (K * (1 + cap)^loss * ‖y‖)^2 := by
  obtain ⟨p, hp, B, hB, hReturn⟩ := responseRetained_signed_inverse_graph S hF h
  obtain ⟨loss, hLoss, K, hK, hProbe⟩ :=
    response_assigned_post_probe_spectral_of_cap w a S W hx hF h hFactors label hL hp
  refine ⟨loss, hLoss, B * K, by positivity, ?_⟩
  intro R t s cap hCap u y hu hy v out
  obtain ⟨d, hd, hdN⟩ := hProbe hCap t hu hy
  obtain ⟨z, m, hen, hs, hBd⟩ :=
    responseRetained_return_square_of_graph S C R₀ patch R order hF hReturn s hd
  refine ⟨z, m, hen, hs, hBd.trans ?_⟩
  have hLe : B * ‖d‖ ≤ B * K * (1 + cap)^loss * ‖y‖ := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdN hB
  exact pow_le_pow_left₀ (by positivity) hLe 2


open QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (clockGroup clockParticles goodClock carrierE)
open private ttWindow rest_eq from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private energy_marginal from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage

/-- A finite ordinary-energy ceiling for the exact tested row, retaining
the original clock price, ordinary dyad, and the total carrier charge. -/
def responseRetainedRowCeiling (c : Constants) (C : ℝ) (i : ResponseRetainedRow) : ℝ :=
  let a := r i.2.1
  let d : ℝ := 2 ^ i.2.2
  max 0 (c.mass * if i.1 = 2 then
    2 * d + 16 * (C * (a / Real.sqrt (Real.log a))) + a ^ (56 / 100 : ℝ)
    else C * d)

private theorem retained_row_energy_le (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (i : ResponseRetainedRow) {n : ℕ} (k : Shell n) (j : Spins n)
    (h : responseRetainedTest c C R₀ patch i k j) :
    (freeTotal c.hbar k).1 ≤ responseRetainedRowCeiling c C i := by
  let a := r i.2.1
  let d : ℝ := 2 ^ i.2.2
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hTotal := (div_eq_iff hm.ne').mp (freeTotal_div_mass c k)
  rw [mul_comm] at hTotal
  unfold responseRetainedRowCeiling
  dsimp only
  rw [hTotal]
  apply le_max_of_le_right
  apply mul_le_mul_of_nonneg_left _ hm.le
  unfold responseRetainedTest at h
  dsimp only at h
  by_cases hi : i.1 = 2
  · rw [ite_eq_left hi] at h ⊢
    obtain ⟨_, _, _, _, hClock, hRest, hTT, _⟩ := h
    obtain ⟨l, _, hWindow, hMax⟩ := hTT
    have hTop : frequency c (k l) ≤ C * (a / Real.sqrt (Real.log a)) := hWindow.2
    let I := clockParticles c a k j
    let T := I.filter (fun i => j i ≠ sc)
    let P := I.filter (fun i => j i = sc)
    have hC : T.card = 16 ∧ P.card ≤ 1 := hClock
    have hT : ∑ i ∈ T, frequency c (k i) ≤ 16 * (C * (a / Real.sqrt (Real.log a))) := by
      calc
        _ ≤ ∑ _ ∈ T, C * (a / Real.sqrt (Real.log a)) :=
          Finset.sum_le_sum fun m hm => (hMax m (Finset.mem_filter.mp hm).2).trans hTop
        _ = _ := by simp [nsmul_eq_mul, hC.1]
    have hP : ∑ i ∈ P, frequency c (k i) ≤ a ^ (56 / 100 : ℝ) := by
      calc
        _ ≤ ∑ _ ∈ P, a ^ (56 / 100 : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨hMem, hScalar⟩ := Finset.mem_filter.mp hm
          rcases (Finset.mem_filter.mp hMem).2 with hNotScalar | hFreq
          · exact (hNotScalar.1 hScalar).elim
          · exact hFreq.2.2
        _ = (P.card : ℝ) * a ^ (56 / 100 : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have hCard : (P.card : ℝ) ≤ 1 := by exact_mod_cast hC.2
          have ha : 0 ≤ a := by unfold a r; positivity
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hCard (Real.rpow_nonneg ha (56 / 100 : ℝ))
    have hCar : carrierE c a k j = (∑ i ∈ T, frequency c (k i)) +
        (∑ i ∈ P, frequency c (k i)) := by
      change (∑ i ∈ I, frequency c (k i)) = _
      exact (Finset.sum_filter_add_sum_filter_not I (fun m => j m ≠ sc)
        (fun m => frequency c (k m))).symm.trans (by simp only [P, T, not_not])
    have hRestTop : responseRestEnergy c a k j < 2 * d := hRest.2
    rw [rest_eq, hCar] at hRestTop
    change Body.energy c k ≤ 2 * d + 16 * (C * (a / Real.sqrt (Real.log a))) + a ^ (56 / 100 : ℝ)
    linarith only [hRestTop, hT, hP]
  · rw [ite_eq_right hi] at h ⊢
    exact h.2.2.2.1.2

/-- Every projected row is bounded by its own exact ordinary output ceiling. -/
theorem responseRetained_row_cap (hF : x.F = S.fock c.hbar) (v : x.H.E)
    (i : ResponseRetainedRow) :
    boundedEnergy x (responseRetainedRowCeiling c C i) (row v i) := by
  let J : Set (ℝ × (ResponseRetainedRow → Prop)) :=
    Prod.fst ⁻¹' Iic (responseRetainedRowCeiling c C i)
  have hJ : MeasurableSet J := measurable_fst measurableSet_Iic
  have hDiff : MeasurableSet (J ∩ D i) := hJ.inter (responseRetainedEvent_measurable R order i)
  change x.F.energy.P _ ((σ).P (D i) v) = _
  rw [← energy_marginal S C R₀ patch hF measurableSet_Iic]
  change ((σ).P J * (σ).P (D i)) v = _
  rw [← (σ).inter J (D i) hJ (responseRetainedEvent_measurable R order i)]
  apply S.ext
  intro n
  filter_upwards [(A).event S _ hDiff v n,
    (A).event S _ (responseRetainedEvent_measurable R order i) v n] with k hL hR
  funext j
  change S.wave n ((σ).P (J ∩ D i) v) k j = S.wave n ((σ).P (D i) v) k j
  rw [hL, hR]
  have hMem (h : (A).value k j ∈ D i) : (A).value k j ∈ J := by
    exact retained_row_energy_le C R₀ patch i k j (responseRetainedEvent_test R order i h).2
  by_cases h : (A).value k j ∈ D i
  · simp [h, hMem h]
  · simp [h]


open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-- Exact per-row returned graph prices without an incident ceiling, using the
ordinary output ceiling of each retained event separately. -/
theorem responseRetained_return_row_ceiling_price (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) :
    ∃ p ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (R s : ℝ) (v : x.H.E),
      let col := responseRetainedVector S C R₀ patch R order v
      let out := fun i => (x.J.trans x.energyMap).symm (x.F.free s (col i))
      ∃ z m : ResponseRetainedRow → x.H.E,
        ∀ i, Graph ((S.fock c.hbar).energy.power (1/2)) (out i) (z i) ∧
          ResponseMomentGraph S 2 (out i) (m i) ∧
          ‖z i‖ + ‖m i‖ ≤ B * (1 + responseRetainedRowCeiling c C i)^p * ‖col i‖ := by
  obtain ⟨p, hp, B, hB, hReturn⟩ := responseRetained_signed_inverse_graph S hF h
  refine ⟨p, hp, B, hB, ?_⟩
  intro R s v col out
  have hh (i : ResponseRetainedRow) :
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) (out i) z ∧
        ResponseMomentGraph S 2 (out i) m ∧
        ‖z‖ + ‖m‖ ≤ B * (1 + responseRetainedRowCeiling c C i)^p * ‖col i‖ := by
    have hNonneg : 0 ≤ responseRetainedRowCeiling c C i := le_max_left _ _
    obtain ⟨y, hy, hyN⟩ := reached_wait_capped_power x.F.energy
      (freeOrbit x.F c.quantum).positive hNonneg hp
      (responseRetained_row_cap S C R₀ patch R order hF v i)
    obtain ⟨z, m, hz, hm, hN⟩ := hReturn s _ y hy
    refine ⟨z, m, hz, hm, hN.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hyN hB
  choose z m hz hm hN using hh
  exact ⟨z, m, fun i => ⟨hz i, hm i, hN i⟩⟩

/-- Every finite catalogue of the exact retained returned rows can be
squared and summed on the literal first signed probe, for arbitrary incident
vectors and with no incident ceiling. The cost uses only the largest
ordinary *output* ceiling among the retained rows in that catalogue. -/
theorem responsePostProbe_retained_return_finite_square (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (w : Field x) (label : Label) (L : ℝ) :
    ∃ p ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (R t s : ℝ) (u : x.H.E)
      (I : Finset ResponseRetainedRow) {b : ℝ}, 0 ≤ b →
      (∀ i ∈ I, responseRetainedRowCeiling c C i ≤ b) →
      let v := x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u)))
      let out := fun i => (x.J.trans x.energyMap).symm
        (x.F.free s (responseRetainedVector S C R₀ patch R order v i))
      ∃ z m : ResponseRetainedRow → x.H.E,
        (∀ i, Graph ((S.fock c.hbar).energy.power (1/2)) (out i) (z i) ∧
          ResponseMomentGraph S 2 (out i) (m i)) ∧
        (∑ i ∈ I, (‖z i‖ + ‖m i‖)^2) ≤ (B * (1 + b)^p * ‖u‖)^2 := by
  obtain ⟨p, hp, B, hB, hReturn⟩ :=
    responseRetained_return_row_ceiling_price S C R₀ patch order hF h
  refine ⟨p, hp, B, hB, ?_⟩
  intro R t s u I b hb hCap v out
  let col := responseRetainedVector S C R₀ patch R order v
  obtain ⟨z, m, hMixed⟩ := hReturn R s v
  refine ⟨z, m, fun i => ⟨(hMixed i).1, (hMixed i).2.1⟩, ?_⟩
  have hN : ‖v‖ = ‖u‖ := by simp only [v, LinearIsometryEquiv.norm_map]
  let event := responseRetainedEvent R order
  have hRow : ∑ i ∈ I, ‖col i‖^2 ≤ ‖u‖^2 := by
    have hs := projection_sq_hasSum σ event (responseRetainedEvent_measurable R order)
      (responseRetainedEvent_apart R order) v
    change ∑ i ∈ I, ‖(σ).P (event i) v‖^2 ≤ _
    rw [← hN]
    refine (hs.summable.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans ?_
    rw [hs.tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((A).contract S (MeasurableSet.iUnion (responseRetainedEvent_measurable R order)) v) 2
  calc
    _ ≤ ∑ i ∈ I, (B * (1 + b)^p * ‖col i‖)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (by positivity)
      refine (hMixed i).2.2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      apply mul_le_mul_of_nonneg_left _ hB
      exact Real.rpow_le_rpow (by
        have hNonneg : 0 ≤ responseRetainedRowCeiling c C i := le_max_left _ _
        positivity) (add_le_add_right (hCap i hi) 1) hp
    _ = (B * (1 + b)^p)^2 * ∑ i ∈ I, ‖col i‖^2 := by
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow (B * (1 + b)^p) ‖u‖ 2]
      exact mul_le_mul_of_nonneg_left hRow (sq_nonneg _)


/-- At a fixed carrying index the ordinary dyads can all be assembled before
applying the carrying projection. The square identity uses exactly these
dyads and is valid for the countable family. -/
theorem responseCarrying_norm_sq_hasSum (v : x.H.E) (j : ℕ) :
    HasSum (fun d : ℤ => ‖row v (2, j, d)‖^2)
      (‖∑' d : ℤ, row v (2, j, d)‖^2) := by
  have hApart : Pairwise (fun d e : ℤ => Disjoint (D (2, j, d)) (D (2, j, e))) :=
    fun _ _ h => responseRetainedEvent_apart R order (fun he => h (congrArg Prod.snd (congrArg Prod.snd he)))
  rw [(responseCarrying_hasSum S C R₀ patch R order v j).tsum_eq]
  exact projection_sq_hasSum σ (fun d => D (2, j, d))
    (fun d => responseRetainedEvent_measurable R order (2, j, d)) hApart v

/-- Aggregate the countably many dyads at each original price before
projecting and applying that index's lowering isometry. -/
theorem responseCarrying_aggregate_before_lowering (v : x.H.E) (J : Finset ℕ)
    (P : ℕ → Op x.H) (hP : ∀ j, ‖P j‖ ≤ 1)
    (V : ℕ → Unitary x.H x.H) (price : ℕ → ℝ) :
    (∑ j ∈ J, (price j)^2 * ‖V j (P j (∑' d : ℤ, row v (2, j, d)))‖^2) ≤
      ∑ j ∈ J, (price j)^2 * (∑' d : ℤ, ‖row v (2, j, d)‖^2) := by
  apply Finset.sum_le_sum
  intro j _
  rw [(V j).norm_map, (responseCarrying_norm_sq_hasSum S C R₀ patch R order v j).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [one_mul] using (P j).le_of_opNorm_le (hP j) (∑' d : ℤ, row v (2, j, d))

end QG.Scalar.Fields
