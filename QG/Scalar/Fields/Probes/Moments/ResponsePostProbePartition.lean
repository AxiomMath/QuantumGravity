import QG.Scalar.Fields.Probes.Moments.ResponseBoundedPostProbe
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWaitReturn
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

/-! Exact spectral projection of the bounded branch on the actual probed
column, with the retained rows propagated through the upper signed wait. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Scattering
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {f : Factors x}
variable {ι : Type*} {X Y : Type} [Countable ι] [MeasurableSpace X] [MeasurableSpace Y]

private theorem response_shell_projection_contract (S : Sectors x.H) (A : ShellObservable X)
    {U : Set X} (hU : MeasurableSet U) (v : x.H.E) : ‖(A.spectral S).P U v‖ ≤ ‖v‖ := by
  rw [← boundedInd _ hU, ← one_mul ‖v‖]
  exact ((A.spectral S).bounded (ind U)).le_of_opNorm_le
    (boundedNorm _ (indBB hU) zero_le_one fun r => by by_cases hr : r ∈ U <;> simp [ind, hr]) v

/-- Disjoint row projections of one vector leave exactly the complementary
shell projection, computed in the original sectors. -/
theorem response_shell_partition_residual (S : Sectors x.H) (A : ShellObservable X)
    (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (apart : Pairwise (fun i j => Disjoint (D i) (D j))) (v : x.H.E) :
    v - ∑' i, (A.spectral S).P (D i) v = (A.spectral S).P (⋃ i, D i)ᶜ v := by
  rw [(spectral_hasSum (A.spectral S) D hD apart v).tsum_eq]
  have h₁ : ((A.spectral S).P (⋃ i, D i) + (A.spectral S).P (⋃ i, D i)ᶜ) v = v := by
    rw [← boundedInd _ (MeasurableSet.iUnion hD), ← boundedInd _ (MeasurableSet.iUnion hD).compl]
    change (A.spectral S).bounded (ind (⋃ i, D i)) v +
      (A.spectral S).bounded (ind (⋃ i, D i)ᶜ) v = v
    have hSymbol : ind (⋃ i, D i) + ind (⋃ i, D i)ᶜ = (1 : X → ℂ) := by
      let U : Set X := ⋃ i, D i
      change ind U + ind Uᶜ = _
      funext a
      by_cases ha : a ∈ U <;> simp [ind, ha]
    rw [← boundedAdd _ (indBB (MeasurableSet.iUnion hD)) (indBB (MeasurableSet.iUnion hD).compl),
      hSymbol, boundedOne]
  change (A.spectral S).P (⋃ i, D i) v + (A.spectral S).P (⋃ i, D i)ᶜ v = v at h₁
  exact (sub_eq_iff_eq_add.mpr (h₁.symm.trans (add_comm _ _)))

/-- The discarded projection belongs to a fixed ordinary-energy band
exactly when the entering wave vanishes on all uncovered shells above it. -/
theorem response_shell_partition_residual_cap_iff (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (A : ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (apart : Pairwise (fun i j => Disjoint (D i) (D j))) (R : ℝ) (v : x.H.E) :
    boundedEnergy x R (v - ∑' i, (A.spectral S).P (D i) v) ↔
      ∀ n, ∀ᵐ k ∂volume, R < (freeTotal c.hbar k).1 →
        A.value n k ∉ ⋃ i, D i → S.wave n v k = 0 := by
  classical
  let U : Set X := ⋃ i, D i
  let w := (A.spectral S).P Uᶜ v
  have hU : MeasurableSet U := MeasurableSet.iUnion hD
  rw [response_shell_partition_residual S A D hD apart v]
  change x.F.energy.P (Iic R) w = w ↔ _
  have hWave (n : ℕ) : ∀ᵐ k ∂volume, S.wave n w k =
      if A.value n k ∈ U then 0 else S.wave n v k := by
    filter_upwards [A.spectral_event S Uᶜ hU.compl n v] with k hk
    change S.wave n w k = _ at hk
    by_cases hu : A.value n k ∈ U <;> simp [hk, hu]
  have hLow (n : ℕ) : ∀ᵐ k ∂volume, S.wave n (x.F.energy.P (Iic R) w) k =
      ind (Iic R) (freeTotal c.hbar k).1 • S.wave n w k := by
    rw [hF, ← boundedInd _ measurableSet_Iic]
    exact (S.energy_graph (indBB measurableSet_Iic).1 _ _).mp
      (graphBounded (S.fock c.hbar).energy (indBB measurableSet_Iic) w) n
  constructor
  · intro h n
    filter_upwards [hWave n, hLow n] with k hw hl hRk hMiss
    rw [h] at hl
    have hOut : (freeTotal c.hbar k).1 ∉ Iic R := not_le.mpr hRk
    rw [ite_eq_right hMiss] at hw
    exact hw.symm.trans (by simpa only [ind, indicator_of_notMem hOut, zero_smul] using hl)
  · intro h
    apply S.ext
    intro n
    filter_upwards [hWave n, hLow n, h n] with k hw hl hm
    rw [hl]
    by_cases hk : (freeTotal c.hbar k).1 ∈ Iic R
    · simp [ind, hk]
    · have hRk : R < (freeTotal c.hbar k).1 := lt_of_not_ge hk
      rw [show ind (Iic R) (freeTotal c.hbar k).1 = 0 from indicator_of_notMem hk 1, zero_smul]
      by_cases hu : A.value n k ∈ U
      · rw [ite_eq_left hu] at hw
        exact hw.symm
      · rw [ite_eq_right hu] at hw
        exact (hw.trans (hm hRk hu)).symm

/-- A discarded shell projection preserves every ordinary shifted energy
graph of the original spectral vector, with contraction on the graph value. -/
theorem response_shell_partition_residual_graph (S : Sectors x.H) (A : ShellObservable X)
    (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (apart : Pairwise (fun i j => Disjoint (D i) (D j)))
    {q : ℝ} {v z : x.H.E} (hz : Graph ((S.fock c.hbar).energy.power q) v z) :
    (S.fock c.hbar).energy.graphBound q (v - ∑' i, (A.spectral S).P (D i) v) ‖z‖ := by
  let U := (⋃ i, D i)ᶜ
  let P := (A.spectral S).P U
  have hU : MeasurableSet U := (MeasurableSet.iUnion hD).compl
  rw [response_shell_partition_residual S A D hD apart v]
  refine ⟨P z, ?_, ?_⟩
  · apply (S.energy_graph (powerMeas q) _ _).mpr
    intro n
    have hWave (a : x.H.E) : ∀ᵐ k ∂volume, S.wave n (P a) k =
        ind U (A.value n k) • S.wave n a k := by
      change ∀ᵐ k ∂volume, S.wave n ((A.spectral S).P U a) k =
        ind U (A.value n k) • S.wave n a k
      rw [← boundedInd _ hU]
      exact A.spectral_bounded S (indBB hU) n a
    filter_upwards [hWave v, hWave z, ((S.energy_graph (powerMeas q) _ _).mp hz) n]
      with k hv hz' hk
    rw [hv, hz', hk, smul_comm (ind U (A.value n k)) _ _]
  · exact response_shell_projection_contract S A hU z

/-- On a bounded original incident band, the actual probe's discarded
shell projection has the full higher spectral estimate, whether or not the
retained shell events exhaust the high energy half-line. -/
theorem response_post_probe_partition_residual_graph_of_cap
    (field : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) (label : Label)
    {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p)
    (A : ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (apart : Pairwise (fun i j => Disjoint (D i) (D j))) :
    ∃ loss ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {cap : ℝ}, 0 ≤ cap →
      ∀ (t : ℝ) {u y : x.H.E}, boundedEnergy x cap u →
      Graph (x.F.energy.power (23 / 15)) u y →
      let v := x.energyMap (field.W (responseProbe L (amplitude c.hbar label))
        (x.wait t (x.F.scaling L u)))
      x.F.energy.graphBound p (v - ∑' i, (A.spectral S).P (D i) v) (C * (1 + cap) ^ loss * ‖y‖) := by
  obtain ⟨loss, hLoss, C, hC, hProbe⟩ :=
    response_assigned_post_probe_spectral_of_cap field a S B hx hF h hFactors label hL hp
  refine ⟨loss, hLoss, C, hC, ?_⟩
  intro cap hCap t u y hu hy v
  obtain ⟨z, hz, hzN⟩ := hProbe hCap t hu hy
  change Graph (x.F.energy.power p) v z at hz
  rw [hF] at hz ⊢
  obtain ⟨d, hd, hdN⟩ := response_shell_partition_residual_graph S A D hD apart hz
  exact ⟨d, hd, hdN.trans hzN⟩

/-- On the actual spectral input, shell coverage only has to hold on the
nonzero wave. It identifies the sum of the original row projections with
the whole physical spectral half-line above the chosen bounded branch. -/
theorem response_shell_partition_above_cap (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (A : ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (apart : Pairwise (fun i j => Disjoint (D i) (D j))) (R : ℝ) (v : x.H.E)
    (cover : ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
      ((A.value n k ∈ ⋃ i, D i) ↔ R < (freeTotal c.hbar k).1)) :
    HasSum (fun i => (A.spectral S).P (D i) v) (x.F.energy.P (Ioi R) v) := by
  have hEq : (A.spectral S).P (⋃ i, D i) v = x.F.energy.P (Ioi R) v := by
    apply S.ext
    intro n
    have hHigh : ∀ᵐ k ∂volume, S.wave n (x.F.energy.P (Ioi R) v) k =
        ind (Ioi R) (freeTotal c.hbar k).1 • S.wave n v k := by
      rw [hF, ← boundedInd _ measurableSet_Ioi]
      exact (S.energy_graph (indBB measurableSet_Ioi).1 _ _).mp
        (graphBounded (S.fock c.hbar).energy (indBB measurableSet_Ioi) v) n
    filter_upwards [A.spectral_event S _ (MeasurableSet.iUnion hD) n v, hHigh, cover n]
      with k hs hh hc
    rw [hs, hh]
    by_cases hv : S.wave n v k = 0
    · simp [hv]
    · by_cases hr : R < (freeTotal c.hbar k).1
      · simp [hr, (hc hv).mpr hr, ind]
      · have hh' : A.value n k ∉ ⋃ i, D i := fun h => hr ((hc hv).mp h)
        simp [hr, hh', ind]
  rw [← hEq]
  exact spectral_hasSum (A.spectral S) D hD apart v

/-- The exact signed cut conjugation with the installed lower radial pair
omitted. Its difference from the signed wait is controlled at Hilbert price. -/
def response_wait_without_lower {packets : Packets x} {collision : CollisionData}
    (D : QG.Canonical.RadialProduct.Data packets collision f) (t : ℝ) : Unitary x.H x.H :=
  let U := (((((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans
    f.binding).trans f.placement).trans f.regular).trans D.pulse.apply).trans D.upper.fit.map)
  let V := D.upper.frame.swap.trans (D.upper.insert.run 1)
  let W := U.trans V
  (W.trans (lowerClock_freeUnitary x t)).trans W.symm

/-- Synthesize the retained upper-wait rows of the exact marked input.
The low component is the physical spectral projection of that same probed
vector. Its cutoff and the exact signed lower-pair correction supply both
error terms at incident Hilbert price. -/
theorem response_post_probe_wait_mixed_of_shell_partition
    (field : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    {packets : Packets x} {collision : CollisionData}
    (radial : QG.Canonical.RadialProduct.Data packets collision f)
    {out : Bool} (hEnd : radial.EndGraphBounds out) (label : Label) (L : ℝ)
    {R : ℝ} (hR : 0 ≤ R)
    (A : ShellObservable X) (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i))
    (apart : Pairwise (fun i j => Disjoint (D i) (D j))) :
    ∃ C ≥ (0 : ℝ), ∀ (t s : ℝ) (u : x.H.E),
      let b := field.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u))
      let v := x.energyMap b
      let row := fun i => (A.spectral S).P (D i) v
      let w := fun i => response_wait_without_lower radial s ((x.J.trans x.energyMap).symm (row i))
      (∀ n, ∀ᵐ k ∂volume, R < (freeTotal c.hbar k).1 →
        A.value n k ∉ ⋃ i, D i → S.wave n v k = 0) →
      ∀ (A' : ι → ShellObservable Y) (D' : ι → Set Y), (∀ i, MeasurableSet (D' i)) →
      (∀ i, ((A' i).spectral S).P (D' i) (w i) = w i) →
      ∀ {N : ℝ}, 0 ≤ N →
      (∀ (I : Finset ι) n (k : Shell n), ∑ i ∈ I, ‖ind (D' i) ((A' i).value n k)‖^2 ≤ N) →
      ∀ (price : ι → ℝ), (∀ i, 1 ≤ price i) → Summable (fun i => (price i * ‖row i‖)^2) →
      (∀ i, ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (w i) z ∧
        ResponseMomentGraph S 2 (w i) m ∧ ‖z‖ ≤ price i * ‖w i‖ ∧ ‖m‖ ≤ price i * ‖w i‖) →
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm (x.wait s b)) z ∧
        ResponseMomentGraph S 2 (x.J.symm (x.wait s b)) m ∧
        ‖z‖ + ‖m‖ ≤ 2 * Real.sqrt N * Real.sqrt (∑' i, (price i * ‖row i‖)^2) + C * ‖u‖ := by
  let E := x.F.energy
  let T := x.J.trans x.energyMap
  let M := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  obtain ⟨q, K, hq, hK, hInverse⟩ := h.2.2.2.2 1 zero_le_one
  have hComparison : ∃ J > (0 : ℝ), ∀ (s : ℝ) (a : x.H.E), E.graphBound 1
      (x.J.symm (x.wait s (x.J a)) - response_wait_without_lower radial s a) (J * ‖a‖) := by
    have hFree (s : ℝ) (a : x.H.E) : lowerClock_freeUnitary x s a = x.F.free s a := rfl
    simpa only [E, response_wait_without_lower, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_trans, hFree]
      using response_assigned_wait_lower_difference_of_end_graphs h radial hEnd (a := 1) zero_le_one
  obtain ⟨J, hJ, hLower⟩ := hComparison
  let F := K * (1 + R) ^ q
  have hF₀ : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨M * (F + J), by positivity, ?_⟩
  intro t s u b v row w cover A' D' hD' hRowsSupport N hN hOverlap price hPrice hSquare hRows
  let low := (A.spectral S).P (⋃ i, D i)ᶜ v
  let high := (A.spectral S).P (⋃ i, D i) v
  let G := (lowerClock_freeUnitary x s).trans T.symm
  let W := T.symm.trans (response_wait_without_lower radial s)
  have hRowSum : HasSum row high := spectral_hasSum (A.spectral S) D hD apart v
  have hResidual : v - ∑' i, row i = low := response_shell_partition_residual S A D hD apart v
  have hPartition : low + high = v := by
    rw [← hResidual, hRowSum.tsum_eq, sub_add_cancel]
  have hwSum : HasSum w (W high) := hRowSum.map W W.continuous
  have hNorm (i : ι) : ‖w i‖ = ‖row i‖ := W.norm_map _
  have hSquare' : Summable (fun i => (price i * ‖w i‖)^2) := by simpa only [hNorm] using hSquare
  obtain ⟨_, z, m, hz, hm, hMixed⟩ :=
    response_retained_moment_series S A' D' hD' hN hOverlap w hRowsSupport price hPrice hSquare' hRows
  have hLowCap : boundedEnergy x R low := by
    rw [← hResidual]
    exact (response_shell_partition_residual_cap_iff S hF A D hD apart R v).mpr cover
  obtain ⟨a, ha, haN⟩ := reached_wait_capped_power E (freeOrbit x.F c.quantum).positive hR hq hLowCap
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph q s ha
  obtain ⟨d₁, hd₁, hd₁N⟩ := closing_apply_graphControl hInverse hFree
  rw [hFreeN] at hd₁N
  have hd₁' : Graph (E.power 1) (G low) d₁ := hd₁
  have hHighWait : x.J.symm (x.wait s (x.J (T.symm high))) = G high := by
    rw [response_cut_wait_spectral x s, ← show T = x.J.trans x.energyMap from rfl, T.apply_symm_apply]
    rfl
  obtain ⟨d₂, hd₂, hd₂N⟩ := hLower s (T.symm high)
  rw [hHighWait] at hd₂
  rw [T.symm.norm_map] at hd₂N
  change Graph (E.power 1) (G high - W high) d₂ at hd₂
  have hWait : G v = x.J.symm (x.wait s b) := by
    change x.J.symm (x.energyMap.symm (x.F.free s (x.energyMap b))) = x.J.symm (x.wait s b)
    rw [← energyMap_wait, LinearIsometryEquiv.symm_apply_apply]
  have hDifference : x.J.symm (x.wait s b) - ∑' i, w i = G low + (G high - W high) := by
    rw [hwSum.tsum_eq, ← hWait, ← hPartition, map_add]
    abel
  have hError : Graph ((S.fock c.hbar).energy.power 1) (x.J.symm (x.wait s b) - ∑' i, w i)
      (d₁ + d₂) := by
    rw [hDifference, ← hF]
    exact graph_add hd₁' hd₂
  have hVNorm : ‖v‖ = ‖u‖ := by simp only [v, b, LinearIsometryEquiv.norm_map]
  have hLowN : ‖low‖ ≤ ‖u‖ :=
    (response_shell_projection_contract S A (MeasurableSet.iUnion hD).compl v).trans_eq hVNorm
  have hHighN : ‖high‖ ≤ ‖u‖ :=
    (response_shell_projection_contract S A (MeasurableSet.iUnion hD) v).trans_eq hVNorm
  have hErrorN : ‖d₁ + d₂‖ ≤ (F + J) * ‖u‖ := by
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hd₁N.trans ?_) (hd₂N.trans ?_))
    · exact ((mul_le_mul_of_nonneg_left haN hK.le).trans_eq
        (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_left hLowN hF₀)
    · exact mul_le_mul_of_nonneg_left hHighN hJ.le
  obtain ⟨z', m', hz', hm', hNorm'⟩ := response_raised_moment_add_error S c.quantum hz hm hError
  refine ⟨z', m', hz', hm', hNorm'.trans (add_le_add ?_ ?_)⟩
  · simpa only [hNorm] using hMixed
  · exact (mul_le_mul_of_nonneg_left hErrorN (by positivity : 0 ≤ M)).trans_eq
      (mul_assoc _ _ _).symm

end QG.Scalar.Fields
