import QG.Scalar.Scattering.Shifts.HardShiftDomain

/-! Linearity and exact free-phase conjugation on the canonical
hard-shift sections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private incoming_eq_boostedRestPair from QG.Scalar.Scattering.Shifts.HardShiftNull
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction

theorem hardShiftSample_add (c : Constants) (k : Shell 3) (i : Fin 2) (a : Spins 2)
    (u v : Sector 2) (z : Sample) :
    sample c k i a (u + v) z = sample c k i a u z + sample c k i a v z := by
  unfold sample
  split_ifs <;> simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_zero]

theorem hardShiftSample_smul (c : Constants) (k : Shell 3) (i : Fin 2) (a : Spins 2)
    (u : Sector 2) (b : ℂ) (z : Sample) :
    sample c k i a (b • u) z = b * sample c k i a u z := by
  unfold sample
  split_ifs with hz
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [mul_zero]

set_option maxHeartbeats 900000 in
theorem hardShiftMarked_add_ae (c : Constants) {B : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {u v : Sector 2} (hu : Domain (hardShiftData c hB hsmall) u)
    (hv : Domain (hardShiftData c hB hsmall) v) :
    Canonical.HardShift.marked (hardShiftData c hB hsmall) (u + v) =ᵐ[volume]
      Canonical.HardShift.marked (hardShiftData c hB hsmall) u +
        Canonical.HardShift.marked (hardShiftData c hB hsmall) v := by
  let d := hardShiftData c hB hsmall
  have hw : (volume : Measure (Shell 3)) ≪ sectorMeasure 3 := by
    unfold sectorMeasure
    apply withDensity_absolutelyContinuous'
    · exact (show Measurable (fun p : Shell 3 => ENNReal.ofReal (onShell p)) by
          unfold onShell legMeasure
          fun_prop).aemeasurable
    · filter_upwards [ae_shell_leg_ne_zero 3] with p hp
      apply (ENNReal.ofReal_pos.mpr _).ne'
      exact Finset.prod_pos fun j _ => by unfold legMeasure; positivity [norm_pos_iff.mpr (hp j)]
  filter_upwards [hw.ae_le hu.2.1, hw.ae_le hv.2.1] with k hU hV
  funext a
  simp only [Pi.add_apply, Canonical.HardShift.marked]
  split_ifs with hk
  · have eqI (i : Fin 2) :
        (∫ z, sample c k i (fun j => a j.castSucc) (u + v) z ∂sampleMeasure) =
          (∫ z, sample c k i (fun j => a j.castSucc) u z ∂sampleMeasure) +
          ∫ z, sample c k i (fun j => a j.castSucc) v z ∂sampleMeasure := by
      simp_rw [hardShiftSample_add]
      exact integral_add (hU hk.1 hk.2 i _) (hV hk.1 hk.2 i _)
    simp only [eqI, mul_add, Finset.sum_add_distrib]
  · rw [add_zero]

theorem hardShiftMarked_smul (c : Constants) {B : ℝ} (d : Canonical.HardShift.Data c B)
    (u : Sector 2) (b : ℂ) :
    Canonical.HardShift.marked d (b • u) = b • Canonical.HardShift.marked d u := by
  ext k a
  simp only [Pi.smul_apply, smul_eq_mul, Canonical.HardShift.marked]
  split_ifs
  · simp_rw [hardShiftSample_smul, integral_const_mul, mul_left_comm _ b, ← Finset.mul_sum]
    ac_rfl
  · rw [mul_zero]

def hardShiftFreeMultiply (c : Constants) {n : ℕ} (t : ℝ) (u : Sector n) : Sector n :=
  fun k a => forward c.hbar t (total k).1 * u k a

theorem hardShiftSample_freeMultiply (c : Constants) (k : Shell 3) (i : Fin 2) (a : Spins 2)
    (t : ℝ) (u : Sector 2) (z : Sample) :
    sample c k i a (hardShiftFreeMultiply c t u) z =
      forward c.hbar t (shifted c k i z.1).1 * sample c k i a u z := by
  unfold sample
  split_ifs with hz
  · have hS := hardShift_cone_of_future hz.2
    have he := total_boostedRestPair _ hS z.2
    have ht : total (incoming c k i z.1 z.2) = shifted c k i z.1 := by
      rw [incoming_eq_boostedRestPair c k i z.1 z.2 hz.2, he]
    simp only [hardShiftFreeMultiply, ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [mul_zero]

private theorem hardShiftFreePhase_eq_forward (c : Constants) (k : Shell 3) (i : Fin 2)
    (t : ℝ) (z : Sample) : hardShiftFreePhase c t k i z =
      forward c.hbar (-t) (energy k) * forward c.hbar t (shifted c k i z.1).1 := by
  unfold hardShiftFreePhase forward cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hardShiftFreeMarked_eq_conjugate (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (t : ℝ) (u : Sector 2) :
    hardShiftFreeMarked c B c.mass t u =
      hardShiftFreeMultiply c (-t) (Canonical.HardShift.marked (hardShiftData c hB hsmall)
        (hardShiftFreeMultiply c t u)) := by
  ext k a
  let d := hardShiftData c hB hsmall
  by_cases h : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0
  · have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell h.1)
    have hp : arguments k ∈ positiveWindow := ⟨he,h.1.2,norm_pos_iff.mpr (h.1.1 2)⟩
    have houter := (hardShiftMask_support c hB ⟨subset_tsupport _ h.2,hp⟩).1
    have hE : energy k ≤ c.mass := by change energy k < B/2 at houter; linarith
    have h₁ : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass :=
      ⟨h.1,h.2,hE⟩
    have h₂ : massShell k ∧ d.mask (arguments k) ≠ 0 := h
    change hardShiftFreeMarked c B c.mass t u k a =
      forward c.hbar (-t) (energy k) *
        Canonical.HardShift.marked d (hardShiftFreeMultiply c t u) k a
    rw [hardShiftFreeMarked, ite_eq_left h₁, Canonical.HardShift.marked, ite_eq_left h₂]
    change _ = forward c.hbar (-t) (energy k) * (((-c.vertex * hardShiftMask c B
      (arguments k) / (2 * radius k) : ℝ) : ℂ) *
        (∑ i : Fin 2, (soft k i (a 2) : ℂ) *
          ∫ z, sample c k i (fun j => a j.castSucc) (hardShiftFreeMultiply c t u) z ∂sampleMeasure))
    simp_rw [hardShiftFreePhase_eq_forward, mul_assoc, ← hardShiftSample_freeMultiply,
      integral_const_mul, mul_left_comm _ (forward c.hbar (-t) (energy k)), ← Finset.mul_sum]
    ac_rfl
  · have h₁ : ¬ (massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass) :=
      fun hk => h ⟨hk.1,hk.2.1⟩
    have h₂ : ¬ (massShell k ∧ d.mask (arguments k) ≠ 0) := h
    unfold hardShiftFreeMultiply
    rw [hardShiftFreeMarked, ite_eq_right h₁, Canonical.HardShift.marked, ite_eq_right h₂, mul_zero]

end QG.Scalar.Scattering
