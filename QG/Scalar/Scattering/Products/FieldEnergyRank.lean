import QG.Scalar.Scattering.Products.FieldPhaseSymmetry

/-! Permutation-invariant order statistics for the finite orbit of a field phase. -/

noncomputable section

open Finset MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

private def energyRankSets {ι : Type*} [Fintype ι] (j : Fin (Fintype.card ι)) :
    Finset (Finset ι) :=
  Finset.univ.powersetCard (j.val + 1)

private theorem energyRankSets_nonempty {ι : Type*} [Fintype ι] (j : Fin (Fintype.card ι)) :
    (energyRankSets j).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by simpa only [Finset.card_univ] using Nat.succ_le_of_lt j.isLt)

private theorem energyRankSets_card {ι : Type*} [Fintype ι] {j : Fin (Fintype.card ι)}
    (s : ↥(energyRankSets j)) : s.val.card = j.val + 1 :=
  (Finset.mem_powersetCard.mp s.property).2

private theorem energyRankSet_nonempty {ι : Type*} [Fintype ι] {j : Fin (Fintype.card ι)}
    (s : ↥(energyRankSets j)) : s.val.Nonempty :=
  Finset.card_pos.mp (by rw [energyRankSets_card s]; omega)

private def energyOrderStat {ι : Type*} [Fintype ι] (j : Fin (Fintype.card ι))
    (e : ι → ℝ) : ℝ :=
  (energyRankSets j).attach.inf' (energyRankSets_nonempty j).attach
    (fun s => s.val.sup' (energyRankSet_nonempty s) e)

private def energyBelow {ι : Type*} [Fintype ι] (e : ι → ℝ) (x : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => e i ≤ x)

private theorem mem_energyBelow {ι : Type*} [Fintype ι] {e : ι → ℝ} {x : ℝ} {i : ι} :
    i ∈ energyBelow e x ↔ e i ≤ x := by
  simp [energyBelow]

private theorem energyOrderStat_le_iff {ι : Type*} [Fintype ι] (j : Fin (Fintype.card ι))
    (e : ι → ℝ) (x : ℝ) :
    energyOrderStat j e ≤ x ↔ j.val + 1 ≤ (energyBelow e x).card := by
  rw [energyOrderStat, Finset.inf'_le_iff]
  constructor
  · rintro ⟨s, _, hs⟩
    have hsub : s.val ⊆ energyBelow e x := fun i hi =>
      mem_energyBelow.mpr ((Finset.sup'_le_iff (energyRankSet_nonempty s) e).mp hs i hi)
    rw [← energyRankSets_card s]
    exact Finset.card_le_card hsub
  · intro h
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq h
    let S : ↥(energyRankSets j) := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩⟩
    refine ⟨S, Finset.mem_attach _ _, ?_⟩
    rw [Finset.sup'_le_iff]
    intro i hi
    exact mem_energyBelow.mp (hs (show i ∈ s from hi))

private theorem energyOrderStat_attained {ι : Type*} [Fintype ι] (j : Fin (Fintype.card ι))
    (e : ι → ℝ) : ∃ i, energyOrderStat j e = e i := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' (energyRankSets_nonempty j).attach
    (fun s => s.val.sup' (energyRankSet_nonempty s) e)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (energyRankSet_nonempty s) e
  exact ⟨i, hs.trans hi⟩

private theorem energyOrderStat_at_value {ι : Type*} [Fintype ι] (j : Fin (Fintype.card ι))
    (e : ι → ℝ) (i : ι) (hj : j.val + 1 = (energyBelow e (e i)).card) :
    energyOrderStat j e = e i := by
  refine le_antisymm ((energyOrderStat_le_iff j e _).mpr hj.le) (le_of_not_gt fun h => ?_)
  have hsub : energyBelow e (energyOrderStat j e) ⊆ energyBelow e (e i) := fun a ha =>
    mem_energyBelow.mpr ((mem_energyBelow.mp ha).trans h.le)
  have hstrict := (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨i, mem_energyBelow.mpr le_rfl, fun hi => h.not_ge (mem_energyBelow.mp hi)⟩
  have hcard := Finset.card_lt_card hstrict
  have hjle := (energyOrderStat_le_iff j e _).mp le_rfl
  omega

private theorem measurable_energyBelow_card {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {e : ι → X → ℝ} (he : ∀ i, Measurable (e i)) {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun q => (energyBelow (fun i => e i q) (f q)).card) := by
  classical
  let F (i : ι) : X → ℕ := {q | e i q ≤ f q}.indicator (fun _ => 1)
  have hsum : (fun q => (energyBelow (fun i => e i q) (f q)).card) =
      fun q => ∑ i, F i q := by
    funext q
    simp [F, Set.indicator_apply, energyBelow]
  rw [hsum]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (measurableSet_le (he i) hf)

/-- The finite orbit of a positive partition admits a measurable, Bose-invariant
enumeration. The selector uses the last rank at a repeated energy. -/
theorem fieldEnergyRank (c : Constants) {k g : ℕ} {π : SignedPhasePartition k}
    (hp : FieldBlocks g π) :
    ∃ (N : ℕ) (E : Fin N → Shell k → ℝ) (r : Shell k → Fin N),
      (∀ j, Measurable (E j)) ∧
      (∀ j (σ : Equiv.Perm (Fin k)) q, E j (q ∘ σ) = E j q) ∧
      (∀ j q, ∃ ρ : SignedPhasePartition k, FieldBlocks g ρ ∧ E j q = signedPhaseEnergy c ρ q) ∧
      (∀ j, MeasurableSet {q | r q = j}) ∧
      (∀ q, E (r q) q = signedPhaseEnergy c π q) := by
  let P := Equiv.Perm (Fin k)
  let N := Fintype.card P
  let F (σ : P) (q : Shell k) := signedPhaseEnergy c π (q ∘ σ)
  let E (j : Fin N) (q : Shell k) := energyOrderStat j (fun σ => F σ q)
  let m (q : Shell k) := (energyBelow (fun σ => F σ q) (F 1 q)).card
  have hF (σ : P) : Measurable (F σ) := (signedPhaseEnergy_continuous c π).measurable.comp
    (Boson.shell_perm_preserving σ).measurable
  have hm : Measurable m := measurable_energyBelow_card hF (hF 1)
  have hm_pos (q : Shell k) : 0 < m q :=
    Finset.card_pos.mpr ⟨1, mem_energyBelow.mpr le_rfl⟩
  have hm_le (q : Shell k) : m q ≤ N := by
    simpa only [m, N, energyBelow, Finset.card_univ] using
      (Finset.card_filter_le (Finset.univ : Finset P) (fun σ => F σ q ≤ F 1 q))
  let r (q : Shell k) : Fin N := ⟨m q - 1, by
    have := hm_pos q
    have := hm_le q
    omega⟩
  have hr (q : Shell k) : (r q).val + 1 = m q := by
    change m q - 1 + 1 = m q
    have := hm_pos q
    omega
  refine ⟨N, E, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply measurable_of_Iic
    intro x
    have he : E j ⁻¹' Iic x =
        {q | j.val + 1 ≤ (energyBelow (fun σ => F σ q) x).card} := by
      ext q
      exact energyOrderStat_le_iff j _ _
    rw [he]
    exact measurableSet_le measurable_const (measurable_energyBelow_card hF measurable_const)
  · intro j σ q
    apply eq_of_forall_ge_iff
    intro x
    change energyOrderStat j (fun τ : P => F τ (q ∘ σ)) ≤ x ↔
      energyOrderStat j (fun τ : P => F τ q) ≤ x
    rw [energyOrderStat_le_iff, energyOrderStat_le_iff]
    have hc : (energyBelow (fun τ : P => F τ (q ∘ σ)) x).card =
        (energyBelow (fun τ : P => F τ q) x).card := by
      apply Finset.card_equiv (Equiv.mulLeft (σ : P))
      intro τ
      rw [mem_energyBelow, mem_energyBelow]
      rfl
    rw [hc]
  · intro j q
    obtain ⟨σ, hσ⟩ := energyOrderStat_attained j (fun σ : P => F σ q)
    refine ⟨signedPhaseRelabel σ.symm π, hp.relabel σ.symm, hσ.trans ?_⟩
    have hq : (q ∘ σ) ∘ σ.symm = q := by
      funext i
      exact congrArg q ((σ : Equiv.Perm (Fin k)).apply_symm_apply i)
    simpa only [hq] using (signedPhaseEnergy_relabel c σ.symm π (q ∘ σ)).symm
  · intro j
    have he : {q | r q = j} = m ⁻¹' {j.val + 1} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← hr q]
      constructor
      · intro h
        rw [h]
      · intro h
        exact Fin.ext (by omega)
    rw [he]
    exact hm (measurableSet_singleton _)
  · intro q
    have h := energyOrderStat_at_value (r q) (fun σ : P => F σ q) 1 (hr q)
    exact h

end QG.Scalar.Scattering
