import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector
import QG.Scalar.Scattering.PhaseSpace.Timelike

/-! Continuity, homogeneity and almost-everywhere positivity of the split phase gap. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Scattering
open ScalarModel

/-- The free energy minus the signed group energy, in frequency units. -/
def splitGap (c : Constants) {n : ℕ} (p : SignedPhasePartition n) (k : Shell n) : ℝ :=
  ((freeTotal c.hbar k).1 - signedPhaseEnergy c p k) / c.hbar

/-- A signed partition with a block containing at least two legs. -/
def IsSplitPartition {n : ℕ} (p : SignedPhasePartition n) : Prop :=
  IsSignedPhasePartition p ∧ ∃ a ∈ p, 2 ≤ a.1.card

theorem splitGap_continuous (c : Constants) {n : ℕ} (p : SignedPhasePartition n) :
    Continuous (splitGap c p) := by
  have hfree : Continuous (fun k : Shell n => (freeTotal c.hbar k).1) := by
    simp_rw [Boson.freeTotal_time]
    fun_prop
  exact (hfree.sub (signedPhaseEnergy_continuous c p)).div_const c.hbar

theorem splitGap_smul (c : Constants) {n : ℕ} (p : SignedPhasePartition n)
    (r : ℝ) (hr : 0 < r) (k : Shell n) :
    splitGap c p (r • k) = r * splitGap c p k := by
  have hfree : (freeTotal c.hbar (r • k)).1 = r * (freeTotal c.hbar k).1 := by
    rw [Boson.freeTotal_time, Boson.freeTotal_time, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
    ring
  have hphase : signedPhaseEnergy c p (r • k) = r * signedPhaseEnergy c p k := by
    unfold signedPhaseEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_comm c.hbar r, ← Finset.smul_sum, norm_smul,
      Real.norm_of_nonneg hr.le]
    ring
  rw [splitGap, splitGap, hfree, hphase, ← mul_sub, mul_div_assoc]

private theorem ae_timelike_block (c : Constants) {n : ℕ} (s : Finset (Fin n))
    (hs : 2 ≤ s.card) :
    ∀ᵐ k : Shell n ∂volume, ‖∑ i ∈ s, c.hbar • k i‖ < ∑ i ∈ s, c.hbar * ‖k i‖ := by
  let : Fintype {i : Fin n // i ∈ s} := Subtype.fintype (· ∈ s)
  let e : {i : Fin n // i ∈ s} ≃ Fin s.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Space3) (· ∈ s)
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin s.card => Space3) e
  have hsplit := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => Space3) (· ∈ s)
  have hreindex := volume_measurePreserving_piCongrLeft (fun _ : Fin s.card => Space3) e
  have h := hsplit.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae
    (hreindex.quasiMeasurePreserving.ae (ae_timelike_freeTotal c hs)))
  filter_upwards [h] with k hk
  change ‖(freeTotal c.hbar (reindex (split k).1)).2‖ <
    (freeTotal c.hbar (reindex (split k).1)).1 at hk
  have hsum {E : Type} [AddCommMonoid E] (g : Space3 → E) :
      (∑ j, g (reindex (split k).1 j)) = ∑ i ∈ s, g (k i) := by
    rw [← e.sum_comp, Finset.sum_subtype s (fun _ => Iff.rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change g (reindex (split k).1 (e i)) = g ((split k).1 i)
    exact congrArg g (@MeasurableEquiv.piCongrLeft_apply_apply _ _ e
      (fun _ => Space3) (fun _ => inferInstance) (split k).1 i)
  rw [Boson.freeTotal_space, Boson.freeTotal_time, hsum (c.hbar • ·),
    hsum (fun z => c.hbar * ‖z‖)] at hk
  exact hk

theorem splitGap_pos (c : Constants) {n : ℕ} {p : SignedPhasePartition n}
    (hp : IsSplitPartition p) : ∀ᵐ k ∂volume, 0 < splitGap c p k := by
  classical
  obtain ⟨a, ha, haCard⟩ := hp.2
  have hcover : p.biUnion Prod.fst = Finset.univ := by
    refine Finset.eq_univ_of_forall ?_
    intro i
    obtain ⟨b, hb, _⟩ := hp.1.2.1 i
    exact Finset.mem_biUnion.mpr ⟨b, hb.1, hb.2⟩
  have hdisjoint : Set.PairwiseDisjoint (↑p : Set (Finset (Fin n) × Bool)) Prod.fst := by
    intro b hb d hd hbd
    refine Finset.disjoint_left.mpr fun i hbi hdi => ?_
    obtain ⟨x, _, hx⟩ := hp.1.2.1 i
    exact hbd ((hx b ⟨hb, hbi⟩).trans (hx d ⟨hd, hdi⟩).symm)
  filter_upwards [ae_timelike_block c a.1 haCard] with k hk
  let spatial (b : Finset (Fin n) × Bool) : ℝ := ‖∑ i ∈ b.1, c.hbar • k i‖
  let energy (b : Finset (Fin n) × Bool) : ℝ := ∑ i ∈ b.1, c.hbar * ‖k i‖
  have hsign (b : Finset (Fin n) × Bool) :
      (if b.2 then (-1 : ℝ) else 1) * spatial b ≤ spatial b := by
    cases b.2 <;> simp [spatial, norm_nonneg]
  have hblock (b : Finset (Fin n) × Bool) : spatial b ≤ energy b := by
    unfold spatial energy
    calc
      ‖∑ i ∈ b.1, c.hbar • k i‖ ≤ ∑ i ∈ b.1, ‖c.hbar • k i‖ := norm_sum_le _ _
      _ = ∑ i ∈ b.1, c.hbar * ‖k i‖ := Finset.sum_congr rfl fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg c.quantum.le]
  have henergy : signedPhaseEnergy c p k < (freeTotal c.hbar k).1 := calc
    signedPhaseEnergy c p k ≤ ∑ b ∈ p, spatial b := Finset.sum_le_sum fun b _ => hsign b
    _ < ∑ b ∈ p, energy b := Finset.sum_lt_sum (fun b _ => hblock b) ⟨a, ha, hk⟩
    _ = (freeTotal c.hbar k).1 := by
      unfold energy
      rw [← Finset.sum_biUnion hdisjoint, hcover, Boson.freeTotal_time]
  exact div_pos (sub_pos.mpr henergy) c.quantum

end QG.Scalar.Scattering
