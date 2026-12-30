import QG.Scalar.Scattering.Trees.Expansion.FastTreePrefix
import QG.Scalar.Scattering.DatedPackets.DatedGapModel
import QG.Scalar.Scattering.DatedPackets.DatedColourPairFloor

/-! Finite spectator-block replacements for chronological colour coefficients. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private datedColour_iterate_floor eventually_datedEnergyWindow
  from QG.Scalar.Scattering.DatedPackets.DatedColourPairFloor

/-- Sum of the two directions of the finite prefix, lifted with each
spectator count through `K`. -/
def fastTreeColourBlock {H : Hilbert} (S : Sectors H) (K : ℕ) (P : Op H) : Op H :=
  ∑ m ∈ Finset.range (K+1), (datedGapBlock S m P + (datedGapBlock S m P).adjoint)

/-- The physical Taylor coefficient formed with the bounded prefix blocks. -/
def fastTreeColourTerm {H : Hilbert} (c : Constants) (S : Sectors H)
    (K k : ℕ) (P : Op H) : Op H :=
  (((((-1 : ℝ)/c.hbar : ℝ) : ℂ)*Complex.I)^k / (k.factorial : ℂ)) •
    (fastTreeColourBlock S K P)^k

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {i : Fin 2}
    {U : ℕ → Op x.H} {G : Spectrum x.H}

private theorem fastTreeColour_countEnergy (hF : x.F = S.fock c.hbar)
    {E : ℝ} {v : x.H.E} (hv : boundedEnergy x E v) (b : ℕ) :
    boundedEnergy x E (orderedCount S b v) := by
  have hNum : orderedCount S b = x.F.number.P {(b : ℝ)} := by
    simp only [hF, orderedCount, Sectors.fock]
  rw [hNum]
  change (x.F.energy.P (Iic E) * x.F.number.P {(b : ℝ)}) v = _
  rw [(energy_number_commute x measurableSet_Iic (measurableSet_singleton (b : ℝ))).eq,
    mul_apply_eq_comp, show x.F.energy.P (Iic E) v = v from hv]

private theorem fastTreeColour_blockAdjoint {H : Hilbert} (S : Sectors H)
    (m : ℕ) (P : Op H) :
    (datedGapBlock S m P).adjoint = orderedBlock S 1 2 P.adjoint m := by
  simp only [datedGapBlock, orderedBlock, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, orderedTensorMap_adjoint, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.comp_assoc]

private theorem fastTreeColour_column {K b : ℕ} {P : Op x.H} {u y : x.H.E}
    (hb : b ≤ K) (hu : orderedCount S b u = u) (ha : DatedColourAdjacent S u y)
    (hBlocks : ∀ m ≤ K,
      (orderedCount S (1+m) u = u → orderedCount S (2+m) y = datedGapBlock S m P u) ∧
      (orderedCount S (2+m) u = u → orderedCount S (1+m) y = (datedGapBlock S m P).adjoint u)) :
    y = fastTreeColourBlock S K P u := by
  have hCount (a : ℕ) : orderedCount S a (fastTreeColourBlock S K P u) = orderedCount S a y := by
    let adjacent (m : ℕ) := (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m)
    have hEntry (r s m : ℕ) (T : Op x.H)
        (h : b = s+m → orderedCount S (r+m) y = orderedBlock S r s T m u) :
        orderedCount S a (orderedBlock S r s T m u) =
          if a = r+m ∧ b = s+m then orderedCount S a y else 0 := by
      by_cases hInput : b = s+m
      · subst b
        rw [← h rfl, orderedCount_count]
        by_cases he : a = r+m <;> simp [he]
      · have hZero : orderedCount S (s+m) u = 0 := by
          rw [← hu, orderedCount_count, ite_eq_right (Ne.symm hInput)]
        rw [← orderedBlock_input S r s T m, hZero, map_zero, map_zero]
        simp [hInput]
    have hPair (m : ℕ) (hm : m ≤ K) :
        orderedCount S a ((datedGapBlock S m P + (datedGapBlock S m P).adjoint) u) =
          if adjacent m then orderedCount S a y else 0 := by
      rw [add_apply, map_add, fastTreeColour_blockAdjoint, datedGapBlock]
      rw [hEntry 2 1 m P (fun h => (hBlocks m hm).1 (h ▸ hu))]
      rw [hEntry 1 2 m P.adjoint (fun h => by
        simpa only [fastTreeColour_blockAdjoint] using (hBlocks m hm).2 (h ▸ hu))]
      by_cases hUp : a = 2+m ∧ b = 1+m
      · simp [adjacent, hUp]
      · simp [adjacent, hUp]
    simp only [fastTreeColourBlock, sum_apply, map_sum]
    rw [Finset.sum_congr rfl (fun m hm => hPair m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))]
    by_cases hAdj : ∃ m, adjacent m
    · obtain ⟨m, hm⟩ := hAdj
      have hmK : m ∈ Finset.range (K+1) := by
        apply Finset.mem_range.mpr
        rcases hm with h | h <;> omega
      rw [Finset.sum_eq_single_of_mem m hmK]
      · exact ite_eq_left hm
      · intro l _ hl
        apply ite_eq_right
        intro h
        rcases hm with hUp | hDown <;> rcases h with hUp' | hDown' <;> omega
    · have hZero : orderedCount S a y = 0 := by
        by_contra hn
        obtain ⟨b', hb', m, hm⟩ := ha a hn
        have he : b' = b := by
          by_contra hne
          apply hb'
          rw [← hu, orderedCount_count, ite_eq_right hne]
        exact hAdj ⟨m, by simpa only [adjacent, he] using hm⟩
      simp [hZero]
  exact (wickVertexDyadic_numberSector_sum S y).unique
    ((wickVertexDyadic_numberSector_sum S (fastTreeColourBlock S K P u)).congr_fun (fun a => (hCount a).symm))

private theorem fastTreeColour_step (p : Packets x) (hs : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : w.DatedWindow C (ramp c) (profile c) S U) (hl : w.DatedLimit x S i U G)
    (hG : DatedColourStep x S G) (K : ℕ) :
    ∃ E > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ v ∈ orderedLow S K,
      boundedEnergy x E v → datedLegFloor S r v = v →
      datedColourApply G v =
        fastTreeColourBlock S K
          (∑ l ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U l) v := by
  obtain ⟨E₀, hE₀, B, hB⟩ := datedGap_model p hs hF hU hl hG K
  obtain ⟨E₁, hE₁, hBlocks⟩ := fastTreePrefix_blocks p hF hU hl hB hE₀
  obtain ⟨L, hL, hStep⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hG K (1/2) (by norm_num))).exists
  let E := min E₀ (min E₁ (c.hbar * (1/L)))
  refine ⟨E, lt_min hE₀ (lt_min hE₁ (mul_pos c.quantum
    (one_div_pos.mpr (zero_lt_one.trans_le hL)))), ?_⟩
  intro r hr
  filter_upwards [hBlocks r hr] with M hM v hv hEnergy hFloor
  let P : Op x.H := ∑ l ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U l
  have hGraph {z : x.H.E} (hz : z ∈ orderedLow S K) (he : boundedEnergy x E z) :
      datedColourApply G z = B z :=
    datedColourApply_eq (hB.graph z (orderedLow_mono S (by omega : K ≤ 2+K) hz)
      (boundedEnergy_mono (min_le_left _ _) he))
  change datedColourApply G v = fastTreeColourBlock S K P v
  rw [hGraph hv hEnergy, ← orderedLow_sum S hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hbK : b ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  let u := orderedCount S b v
  have hu : orderedCount S b u = u := by
    change orderedCount S b (orderedCount S b v) = orderedCount S b v
    rw [orderedCount_count, ite_eq_left rfl]
  have huLow := orderedLow_of_count S hbK hu
  have huEnergy := fastTreeColour_countEnergy hF hEnergy b
  have huFloor : datedLegFloor S r u = u := by
    change datedLegFloor S r (orderedCount S b v) = orderedCount S b v
    rw [datedLegFloor_count, hFloor]
  have hAdjacent := (hStep u huLow
    (boundedEnergy_mono ((min_le_right E₀ _).trans (min_le_right E₁ _)) huEnergy)).2.2.2.2
  rw [← hGraph huLow huEnergy]
  exact fastTreeColour_column hbK hu hAdjacent (fun m hm => hM m hm u
    (boundedEnergy_mono ((min_le_right E₀ _).trans (min_le_left E₁ _)) huEnergy) huFloor)

/-- Energy can be chosen before the input leg floor. Once that floor is
given, separation supplies a common positive floor on the output. -/
private theorem fastTreeColour_iterateWindow
    (hU : w.DatedWindow C (ramp c) (profile c) S U) (hl : w.DatedLimit x S i U G)
    (hG : DatedColourStep x S G) (n k : ℕ) {E : ℝ} (hE : 0 < E) :
    ∃ E₀ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ v ∈ orderedLow S n,
      boundedEnergy x E₀ v → datedLegFloor S r v = v →
      let y := (datedColourApply G)^[k] v
      y ∈ orderedLow S (n+k) ∧ boundedEnergy x E y ∧ datedLegFloor S r₀ y = y := by
  have hHalf : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨E₁, hE₁, hFloor⟩ := datedColour_iterate_floor hG hU hl n k hHalf
  obtain ⟨L, hL, hIter⟩ := ((eventually_datedEnergyWindow (c := c) hE).and
    (hG.iterate n k hHalf)).exists
  refine ⟨min E₁ (c.hbar * (1/L)), lt_min hE₁
    (mul_pos c.quantum (one_div_pos.mpr (zero_lt_one.trans_le hL.1))), ?_⟩
  intro r hr
  have hDecay : Tendsto (fun R : ℝ => R ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    rw [show (-1+(1/2 : ℝ)) = -(1/2 : ℝ) by norm_num]
    exact tendsto_rpow_neg_atTop hHalf
  obtain ⟨R, hR, hSmall, hFloorR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((hDecay.eventually_le_const hr).and hFloor)).exists
  refine ⟨1/R, one_div_pos.mpr (zero_lt_one.trans_le hR), ?_⟩
  intro v hv he hf
  obtain ⟨_, hLow, hEnergy, _, _⟩ := hIter v hv (boundedEnergy_mono (min_le_right _ _) he)
  exact ⟨hLow, boundedEnergy_mono hL.2 hEnergy,
    hFloorR v hv (boundedEnergy_mono (min_le_left _ _) he) (datedLegFloor_mono hSmall hf)⟩

private theorem fastTreeColour_power
    (hU : w.DatedWindow C (ramp c) (profile c) S U) (hl : w.DatedLimit x S i U G)
    (hG : DatedColourStep x S G) {K : ℕ} {E : ℝ} (hE : 0 < E) (A : ℕ → Op x.H)
    (hStep : ∀ r > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ v ∈ orderedLow S K,
      boundedEnergy x E v → datedLegFloor S r v = v → datedColourApply G v = A M v)
    (n k : ℕ) (hk : n+k ≤ K) :
    ∃ E₀ > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ v ∈ orderedLow S n,
      boundedEnergy x E₀ v → datedLegFloor S r v = v →
      (datedColourApply G)^[k] v = (A M ^ k) v := by
  induction k with
  | zero =>
    refine ⟨E, hE, fun r hr => Eventually.of_forall fun M v _ _ _ => ?_⟩
    simp
  | succ k ih =>
    have hk' : n+k ≤ K := by omega
    obtain ⟨E₀, hE₀, hEq⟩ := ih hk'
    obtain ⟨E₁, hE₁, hWindow⟩ := fastTreeColour_iterateWindow hU hl hG n k hE
    refine ⟨min E₀ E₁, lt_min hE₀ hE₁, ?_⟩
    intro r hr
    obtain ⟨r₁, hr₁, hOut⟩ := hWindow r hr
    filter_upwards [hEq r hr, hStep r₁ hr₁] with M hEqM hStepM v hv he hf
    obtain ⟨hLow, hEnergy, hFloor⟩ := hOut v hv (boundedEnergy_mono (min_le_right _ _) he) hf
    rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp,
      ← hEqM v hv (boundedEnergy_mono (min_le_left _ _) he) hf]
    exact hStepM _ (orderedLow_mono S hk' hLow) hEnergy hFloor

private theorem fastTreeColour_term
    (p : Packets x) (hs : Scheduled W j₀ w) (hF : x.F = S.fock c.hbar)
    (hU : w.DatedWindow C (ramp c) (profile c) S U) (hl : w.DatedLimit x S i U G)
    (hG : DatedColourStep x S G) (n k K : ℕ) (hk : n+k ≤ K) :
    ∃ E > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ v ∈ orderedLow S n,
      boundedEnergy x E v → datedLegFloor S r v = v →
      datedColourTerm c G k v = fastTreeColourTerm c S K k
        (∑ l ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U l) v := by
  obtain ⟨E₀, hE₀, hStep⟩ := fastTreeColour_step p hs hF hU hl hG K
  let A (M : ℕ) := fastTreeColourBlock S K
    (∑ l ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S U l)
  obtain ⟨E, hE, hPow⟩ := fastTreeColour_power hU hl hG hE₀ A hStep n k hk
  refine ⟨E, hE, ?_⟩
  intro r hr
  filter_upwards [hPow r hr] with M hPowM v hv he hf
  rw [datedColourTerm, fastTreeColourTerm, smul_apply, hPowM v hv he hf]

/-- The two chronological colour coefficients equal their finite
spectator-block replacements on a common low-energy window and leg floor. -/
theorem fastTreeColour_pair
    (p : Packets x) (hs : Scheduled W j₀ w) (hF : x.F = S.fock c.hbar)
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hl : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    (hG : ∀ i, DatedColourStep x S (Γ i)) (n b a K : ℕ) (hk : n+b+a ≤ K) :
    ∃ E > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ v ∈ orderedLow S n,
      boundedEnergy x E v → datedLegFloor S r v = v →
      let P := fun i => ∑ l ∈ wickVertexDyadic_colourBlockPrefix w.d i M, w.datedShell S (U i) l
      datedColourPair c Γ b a v =
        fastTreeColourTerm c S K a (P 1) (fastTreeColourTerm c S K b (P 0) v) := by
  obtain ⟨E₀, hE₀, hFirst⟩ := fastTreeColour_term p hs hF (hU 0) (hl 0) (hG 0) n b K
    (by omega : n+b ≤ K)
  obtain ⟨E₁, hE₁, hSecond⟩ := fastTreeColour_term p hs hF (hU 1) (hl 1) (hG 1) (n+b) a K hk
  obtain ⟨E₂, hE₂, hWindow⟩ := fastTreeColour_iterateWindow (hU 0) (hl 0) (hG 0) n b hE₁
  refine ⟨min E₀ E₂, lt_min hE₀ hE₂, ?_⟩
  intro r hr
  obtain ⟨r₁, hr₁, hOut⟩ := hWindow r hr
  filter_upwards [hFirst r hr, hSecond r₁ hr₁] with M hFirstM hSecondM v hv he hf
  obtain ⟨hLow, hEnergy, hFloor⟩ := hOut v hv (boundedEnergy_mono (min_le_right _ _) he) hf
  let u := datedColourTerm c (Γ 0) b v
  have huLow : u ∈ orderedLow S (n+b) := (orderedLow S (n+b)).smul_mem _ hLow
  have huEnergy : boundedEnergy x E₁ u := by
    unfold u datedColourTerm boundedEnergy
    rw [map_smul, show _ = _ from hEnergy]
  have huFloor : datedLegFloor S r₁ u = u := by
    unfold u datedColourTerm
    rw [map_smul, hFloor]
  dsimp only
  rw [datedColourPair, hSecondM u huLow huEnergy huFloor]
  dsimp only [u]
  rw [hFirstM v hv (boundedEnergy_mono (min_le_left _ _) he) hf]

end QG.Scalar.Scattering
