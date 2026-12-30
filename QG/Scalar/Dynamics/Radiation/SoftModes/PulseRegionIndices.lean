import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionVelocity

/-! One finite contact used for every longer square-block prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private pulseRegion_unused_symbols from QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionVelocity
open private idealColourContact_selfAdjoint
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks

variable {c : Constants} {N : ℕ} {H : Hilbert}
    {P : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H} {L : ℝ} {q : ℕ}

def pulseIndices (w : SplittingWindows N c) (L : ℝ) (q : ℕ) (i : Fin 2) : Finset ℕ :=
  (Finset.range ⌊pulseWidth L⌋₊).filter fun n =>
    Nat.sqrt (w.d+n) % 2 = i.val ∧ (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty

theorem pulseIndices_card (w : SplittingWindows N c) (hL : 1 ≤ L) (q : ℕ) (i : Fin 2) :
    ((pulseIndices w L q i).card : ℝ) ≤ pulseWidth L := by
  have h : (pulseIndices w L q i).card ≤ ⌊pulseWidth L⌋₊ := by
    unfold pulseIndices
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (zero_le_one.trans (pulseWidth_one hL)))

theorem pulseIndices_prefix (w : SplittingWindows N c)
    (hL : 1 ≤ L) (hSize : 6 * pulseWidth L^q ≤ L) (i : Fin 2) :
    ∀ᶠ M in atTop,
      let J := wickVertexDyadic_colourBlockPrefix w.d i M
      pulseIndices w L q i ⊆ J ∧
        ∀ n ∈ J, n ∉ pulseIndices w L q i →
          ¬ (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty := by
  filter_upwards [eventually_gt_atTop (w.d + ⌊pulseWidth L⌋₊)] with M hM
  intro J
  constructor
  · intro n hn
    obtain ⟨hn,hc,_⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp hn
    exact wickVertexDyadic_mem_colourBlockPrefix.mpr
      ⟨(Nat.sqrt_le_self (w.d+n)).trans_lt (by omega),hc⟩
  · intro n hn hnot he
    have h := (pulseRegion_shell w hL hSize he).1
    apply hnot
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,(wickVertexDyadic_mem_colourBlockPrefix.mp hn).2,he⟩
    exact Nat.lt_iff_add_one_le.mpr (Nat.le_floor (by simpa using h))

theorem pulseContactBlock_self (hB : PulseContacts P R ρ w S B) (J : Finset ℕ) :
    IsSelfAdjoint (pulseContactBlock S B J) := by
  unfold IsSelfAdjoint pulseContactBlock
  rw [star_sum]
  exact Finset.sum_congr rfl fun n _ => (wickVertexDyadic_physicalSymmetry_selfAdjoint S _
    (idealColourContact_selfAdjoint _ _ _ (hB n))).star_eq

/-- The same scalar and velocity are used by both the classical
polynomial path and the Fock estimate at the two independent cutoffs. -/
theorem pulseContactBlock_stable (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    (hρ₁ : ∀ t ≥ 1, ρ t = 0) (hB : PulseContacts P R ρ w S B)
    {I J : Finset ℕ} (hIJ : I ⊆ J)
    (hUnused : ∀ n ∈ J, n ∉ I → ¬ (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty)
    {X : Amp} (hX : Amplitude X) (hs : ∀ k ∉ pulseRegion L q, X k = 0) :
    let A := pulseContactBlock S B I
    let A' := pulseContactBlock S B J
    idealColourSymbol S A X X = idealColourSymbol S A' X X ∧
      idealColourVelocity S c A hX =ᵐ[volume] idealColourVelocity S c A' hX ∧
      pulseQuadraticCost w L X I = pulseQuadraticCost w L X J := by
  intro A A'
  have h (n : ℕ) (hn : n ∈ J) (hn' : n ∉ I) :=
    pulseRegion_unused_symbols hρ₀ hρ₁ hB hX hs (hUnused n hn hn')
  refine ⟨?_,?_,?_⟩
  · unfold A A' pulseContactBlock
    rw [idealColourSymbol_sum_blocks,idealColourSymbol_sum_blocks]
    exact Finset.sum_subset hIJ fun n hn hn' => (h n hn hn').1
  · refine (pulseVelocity_sum S c B I hX).trans
      (EventuallyEq.trans ?_ (pulseVelocity_sum S c B J hX).symm)
    have hu (n : ℕ) : ∀ᵐ k ∂volume, n ∈ J → n ∉ I →
        idealColourVelocity S c (wickVertexDyadic_physicalSymmetry S (B n)) hX k = 0 := by
      by_cases hh : n ∈ J ∧ n ∉ I
      · filter_upwards [(h n hh.1 hh.2).2] with k hk _ _
        exact hk
      · exact ae_of_all _ fun _ hn hi => (hh ⟨hn,hi⟩).elim
    filter_upwards [ae_all_iff.mpr hu] with k hk
    rw [Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_subset hIJ hk
  · exact Finset.sum_subset hIJ fun n hn hi => by
      simp [pulseShellCost,pulseRegion_unused hs (hUnused n hn hi)]

end QG.Scalar.Dynamics.Radiation
