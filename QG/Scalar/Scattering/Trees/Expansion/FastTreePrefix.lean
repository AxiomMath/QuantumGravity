import QG.Scalar.Scattering.DatedPackets.DatedColourSeparation
import QG.Scalar.Scattering.DatedPackets.DatedGapEntries
import QG.Scalar.Scattering.DatedPackets.DatedFlightInvariant

/-! Exact finite prefixes of each chronological colour on a whole
annular input space, in both directions and with spectators. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition

open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice
open private config_total from QG.Boson.Removal.Extension
open private floor_config floor_wave from QG.Scalar.Scattering.DatedPackets.DatedLegFloor
open private datedGap_cut_config from QG.Scalar.Scattering.DatedPackets.DatedGapBlock
open private clusterPowerOutside_measurable clusterPowerLegCut clusterPowerLegCut_commute
  from QG.Scalar.Scattering.Clustering.ClusterPowerDense

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {i : Fin 2} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℕ → Op x.H} {G : Spectrum x.H}

/-- On a fixed low count and energy window, an input leg floor makes
the finite colour prefix eventually identical to the colour operator. -/
theorem fastTreePrefix_exact (hU : w.DatedWindow C R ρ S U) (hl : w.DatedLimit x S i U G)
    (m : ℕ) :
    ∃ E > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ M in atTop, ∀ v ∈ orderedLow S m,
      boundedEnergy x E v → datedLegFloor S r v = v →
      (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U n) v =
        datedColourApply G v := by
  obtain ⟨L, hL, hlim⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hl m)).exists
  refine ⟨c.hbar * (1/L), mul_pos c.quantum (one_div_pos.mpr (zero_lt_one.trans_le hL)), ?_⟩
  intro r hr
  let s (n : ℕ) := (2 : ℝ) ^ (w.d + n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  have hs (n : ℕ) : 0 < s n := pow_pos (by norm_num) _
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (6 / r) (by norm_num : (1 : ℝ) < 2)
  have hTail {n : ℕ} (hn : n₀ ≤ n) : 6 / s n ≤ r := by
    have hpow : (2 : ℝ) ^ n₀ ≤ s n :=
      pow_le_pow_right₀ (by norm_num) (hn.trans (Nat.le_add_left n w.d))
    exact (div_le_iff₀ (hs n)).mpr
      (by simpa only [mul_comm r] using (div_le_iff₀ hr).mp (hn₀.le.trans hpow))
  let I := (Finset.range n₀).filter (fun n => Nat.sqrt (w.d + n) % 2 = i.val)
  have hSub {M : ℕ} (hM : w.d + n₀ + 1 ≤ M) :
      I ⊆ wickVertexDyadic_colourBlockPrefix w.d i M := by
    intro n hn
    obtain ⟨hn, hc⟩ := Finset.mem_filter.mp hn
    refine wickVertexDyadic_mem_colourBlockPrefix.mpr ⟨?_, hc⟩
    exact (Nat.sqrt_le_self _).trans_lt (by have := Finset.mem_range.mp hn; omega)
  filter_upwards [eventually_ge_atTop (w.d + n₀ + 1)] with M hM v hv hE hFloor
  have hVanish (n : ℕ) (hn : n₀ ≤ n) : w.datedShell S U n v = 0 := by
    have hB : MeasurableSet {k : Space3 | ‖k‖ ≤ r} :=
      measurableSet_Iic.preimage continuous_norm.measurable
    have hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24 * s n * ℓ n)) (6 / s n)} ⊆
        {k : Space3 | ‖k‖ ≤ r} := fun _ hk => hk.2.trans (hTail hn)
    have hZero : (w.datedShell S U n).comp (datedLegFloor S r) = 0 :=
      (wickVertexDyadic_projectedShell_largerVacuum C c R ρ (hs n)
        (colour_length (w.stage n).1 (w.stage n).2).1 (w.I n) (w.meets n)
        S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) ((2*w.C₁+1)*((1 : ℕ)+1 : ℝ))
        (w.C₁/s n) (w.C₂/(s n)^2) (U n) (hU n) hB hAnn).1
    simpa only [ContinuousLinearMap.comp_apply, hFloor, zero_apply] using
      DFunLike.congr_fun hZero v
  have hConstant {j : ℕ} (hj : w.d + n₀ + 1 ≤ j) :
      (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i j, w.datedShell S U n) v =
        ∑ n ∈ I, w.datedShell S U n v := by
    rw [sum_apply]
    symm
    refine Finset.sum_subset (hSub hj) fun n hnj hnI => hVanish n ?_
    by_contra! hn
    exact hnI (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,
      (wickVertexDyadic_mem_colourBlockPrefix.mp hnj).2⟩)
  rw [hConstant hM]
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hlim v hv hE)
    ((eventually_ge_atTop (w.d + n₀ + 1)).mono (fun _ hj => (hConstant hj).symm))

private theorem fastTreePrefix_cuts_commute (S : Sectors x.H) (r T : ℝ) (u : x.H.E) :
    datedLegFloor S r (datedFlightLegCut S T u) = datedFlightLegCut S T (datedLegFloor S r u) := by
  apply S.ext
  intro n
  let B := sharpBandCount _ (clusterPowerOutside_measurable T)
  filter_upwards [floor_wave S r n (datedFlightLegCut S T u), floor_wave S r n u,
    B.spectral_event S {0} (measurableSet_singleton 0) n (datedLegFloor S r u),
    B.spectral_event S {0} (measurableSet_singleton 0) n u] with k hF hU hB hV
  change S.wave n (datedFlightLegCut S T (datedLegFloor S r u)) k = _ at hB
  change S.wave n (datedFlightLegCut S T u) k = _ at hV
  rw [hF, hB, hU, hV]
  by_cases hf : ∀ j, r < ‖k j‖ <;> simp [hf]

private theorem fastTreePrefix_lift (S : Sectors x.H) {r T : ℝ} {Q : Op x.H}
    (hConfig : ∀ a : realFrameSpace, ∃ b : realFrameSpace,
      Q (S.expVec (configuration a)) = S.expVec (configuration b) ∧
      ∀ n, datedFlightLegCut S T (orderedPower S n b) = orderedPower S n b ∧
        datedLegFloor S r (orderedPower S n b) = orderedPower S n b)
    (p q m : ℕ) (A B : Op x.H)
    (hBase : ∀ v, datedFlightLegCut S T v = v → datedLegFloor S r v = v →
      orderedCount S q v = v → orderedCount S p (A v) = orderedCount S p (B v)) :
    (orderedBlock S p q A m).comp Q = (orderedBlock S p q B m).comp Q := by
  apply onTotal (config_total S)
  intro b
  apply eqByTotal (config_total S)
  intro a
  obtain ⟨b', hb, hbFix⟩ := hConfig b
  simp only [ContinuousLinearMap.comp_apply, hb, orderedBlock_pair]
  have hq : orderedCount S q (orderedPower S q b') = orderedPower S q b' := by
    rw [orderedPower, orderedCount_count, ite_eq_left rfl]
  have hBase' := hBase _ (hbFix q).1 (hbFix q).2 hq
  have h := congrArg (fun u : x.H.E => ⟪orderedPower S p a, u⟫_ℂ) hBase'
  have hp : orderedCount S p (orderedPower S p a) = orderedPower S p a := by
    rw [orderedPower, orderedCount_count, ite_eq_left rfl]
  rw [← (orderedCount S p).adjoint_inner_left, ← (orderedCount S p).adjoint_inner_left,
    orderedCount_adjoint, hp] at h
  rw [h]

/-- On a common low-energy window and an input leg floor, both adjacent
blocks of a colour agree with the corresponding lifts of its finite prefix. -/
theorem fastTreePrefix_blocks (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hU : w.DatedWindow C R ρ S U) (hl : w.DatedLimit x S i U G)
    {K : ℕ} {E : ℝ} {B : Op x.H} (hB : DatedGapModel x S G K E B) (hE : 0 < E) :
    ∃ E' > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ M in atTop, ∀ m ≤ K, ∀ v,
      boundedEnergy x E' v → datedLegFloor S r v = v →
      let P := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U n
      (orderedCount S (1+m) v = v →
        orderedCount S (2+m) (datedColourApply G v) = datedGapBlock S m P v) ∧
      (orderedCount S (2+m) v = v →
        orderedCount S (1+m) (datedColourApply G v) = (datedGapBlock S m P).adjoint v) := by
  obtain ⟨E₀, hE₀, hExact⟩ := fastTreePrefix_exact hU hl (2+K)
  let E' := min E E₀ / 2
  have hE' : 0 < E' := half_pos (lt_min hE hE₀)
  have hEsmall : E' ≤ E := (half_le_self (lt_min hE hE₀).le).trans (min_le_left _ _)
  let T := E' / c.hbar
  have hT : 0 < T := div_pos hE' c.quantum
  have hRadius : c.hbar * T = E' := by
    dsimp only [T]
    rw [mul_comm, div_mul_cancel₀ _ c.quantum.ne']
  refine ⟨E', hE', ?_⟩
  intro r hr
  filter_upwards [hExact r hr] with M hM m hm v hv hFloor
  dsimp only
  let P : Op x.H := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U n
  let Q : Op x.H := (datedLegFloor S r).comp (datedFlightLegCut S T)
  obtain ⟨_, hUpperIdem, _, _, hEnergyFix, hFixEnergy⟩ := datedFlight_leg_cut p S hF hT.le
  have hFloorIdem := (datedLegFloor_projection p S hF r).2.1
  have hQv : Q v = v := by
    simp only [Q, ContinuousLinearMap.comp_apply, hEnergyFix v (hRadius.symm ▸ hv), hFloor]
  have hConfig (a : realFrameSpace) : ∃ b : realFrameSpace,
      Q (S.expVec (configuration a)) = S.expVec (configuration b) ∧
      ∀ n, datedFlightLegCut S T (orderedPower S n b) = orderedPower S n b ∧
        datedLegFloor S r (orderedPower S n b) = orderedPower S n b := by
    obtain ⟨a', _, _, _, ha, _⟩ := datedGap_cut_config p S hF T a
    obtain ⟨b, hb, _⟩ := floor_config p S hF r a'
    refine ⟨b, by simp only [Q, ContinuousLinearMap.comp_apply, ha, hb], fun n => ?_⟩
    have hUpper : datedFlightLegCut S T (S.expVec (configuration b)) =
        S.expVec (configuration b) := by
      rw [← hb, ← fastTreePrefix_cuts_commute, ← ha, hUpperIdem]
    have hLower : datedLegFloor S r (S.expVec (configuration b)) =
        S.expVec (configuration b) := by rw [← hb, hFloorIdem]
    exact ⟨by
      rw [orderedPower, datedFlightLegCut, clusterPowerLegCut_commute]
      exact congrArg (orderedCount S n) hUpper,
      by rw [orderedPower, datedLegFloor_count, hLower]⟩
  have hPadj : P.adjoint = P := by
    change star P = P
    dsimp only [P]
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hSelf : IsSelfAdjoint (w.datedShell S U n) := by
      apply wickVertexDyadic_projectedShell_selfAdjoint
      change star (U n + star (U n)) = U n + star (U n)
      rw [star_add, star_star, add_comm]
    exact hSelf.star_eq
  have hBaseEnergy {n : ℕ} (hn : n ≤ 2) {u : x.H.E}
      (hu : datedFlightLegCut S T u = u) (hCount : orderedCount S n u = u) :
      boundedEnergy x E u ∧ boundedEnergy x E₀ u := by
    have hCap := hFixEnergy n u (orderedLow_of_count S le_rfl hCount) hu
    have hBound : (n : ℝ) * (c.hbar * T) ≤ min E E₀ := by
      rw [hRadius]
      calc
        _ ≤ 2 * E' := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hE'.le
        _ = _ := by dsimp only [E']; ring
    exact ⟨boundedEnergy_mono (hBound.trans (min_le_left _ _)) hCap,
      boundedEnergy_mono (hBound.trans (min_le_right _ _)) hCap⟩
  have hBaseEq {n : ℕ} (hn : n ≤ 2) {u : x.H.E}
      (hUpper : datedFlightLegCut S T u = u) (hLower : datedLegFloor S r u = u)
      (hCount : orderedCount S n u = u) : B u = P u := by
    have hLow := orderedLow_of_count S (hn.trans (by omega : 2 ≤ 2+K)) hCount
    obtain ⟨huE, huE₀⟩ := hBaseEnergy hn hUpper hCount
    exact (datedColourApply_eq (hB.graph u hLow huE)).symm.trans (hM u hLow huE₀ hLower).symm
  have hUp : (datedGapBlock S m B).comp Q = (datedGapBlock S m P).comp Q :=
    fastTreePrefix_lift S hConfig 2 1 m B P (fun u hu hl hc =>
      congrArg (orderedCount S 2) (hBaseEq (by decide) hu hl hc))
  have hBaseDown (u : x.H.E) (hu : datedFlightLegCut S T u = u) (hl : datedLegFloor S r u = u)
      (hc : orderedCount S 2 u = u) : orderedCount S 1 (B.adjoint u) = orderedCount S 1 (P.adjoint u) := by
    have huE := (hBaseEnergy (by decide : 2 ≤ 2) hu hc).1
    have hDown := hB.down 0 (Nat.zero_le K) u huE hc
    simpa only [Nat.add_zero, datedGap_block_zero_adjoint, hc, hPadj, hBaseEq (by decide) hu hl hc]
      using hDown.symm
  have hAdj (A : Op x.H) : (datedGapBlock S m A).adjoint = orderedBlock S 1 2 A.adjoint m := by
    simp only [datedGapBlock, orderedBlock, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, orderedTensorMap_adjoint, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_assoc]
  have hDown : (datedGapBlock S m B).adjoint.comp Q = (datedGapBlock S m P).adjoint.comp Q := by
    rw [hAdj, hAdj]
    exact fastTreePrefix_lift S hConfig 1 2 m B.adjoint P.adjoint hBaseDown
  have hvE := boundedEnergy_mono hEsmall hv
  change (orderedCount S (1+m) v = v →
      orderedCount S (2+m) (datedColourApply G v) = datedGapBlock S m P v) ∧
    (orderedCount S (2+m) v = v →
      orderedCount S (1+m) (datedColourApply G v) = (datedGapBlock S m P).adjoint v)
  constructor
  · intro hCount
    have hLow := orderedLow_of_count S (show 1+m ≤ 2+K by omega) hCount
    rw [datedColourApply_eq (hB.graph v hLow hvE), hB.up m hm v hvE hCount]
    simpa only [ContinuousLinearMap.comp_apply, hQv] using DFunLike.congr_fun hUp v
  · intro hCount
    have hLow := orderedLow_of_count S (show 2+m ≤ 2+K by omega) hCount
    rw [datedColourApply_eq (hB.graph v hLow hvE), hB.down m hm v hvE hCount]
    simpa only [ContinuousLinearMap.comp_apply, hQv] using DFunLike.congr_fun hDown v

end QG.Scalar.Scattering
