import QG.Scalar.Scattering.LateTime.Groups.LateGroupSum

/-! Composition and finite-mode lifting of uniform passes. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lateMany_mul_pow lateMany_mul_inv_pow
  from QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

private theorem latePassMap_small (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 1 ∧ C*s ≤ 1 := by
  have hpos : 0 < C+1 := by positivity
  filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr hpos)] with s hs
  have h : (C+1)*s ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp (by simpa only [one_div] using hs.2)
  refine ⟨hs.1, ?_, ?_⟩
  · calc
      _ = 1*s := (one_mul _).symm
      _ ≤ (C+1)*s := mul_le_mul_of_nonneg_right (by linarith) hs.1.le
      _ ≤ _ := h
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.1.le).trans h

section General

variable {X Y Z ι κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {P : LateFamily X} {Q : LateFamily Y} {R : LateFamily Z}
  {T : ι → X →L[ℂ] Y} {V : ι → Y →L[ℂ] Z}

/-- Compose passes with a common index. Choose the intermediate variation
exponent before invoking the first pass at that exponent. -/
theorem LatePass.comp (hV : LatePass Q R V) (hT : LatePass P Q T)
    (hp : LateMonotone P) : LatePass P R (fun i => (V i).comp (T i)) := by
  obtain ⟨C, hC, hVA⟩ := hV.bounded
  obtain ⟨D, hD, hTA⟩ := hT.bounded
  refine ⟨⟨C*D, mul_nonneg hC hD, ?_⟩, ?_⟩
  · intro i
    exact (opNorm_comp_le (V i) (T i)).trans
      (mul_le_mul (hVA i) (hTA i) (norm_nonneg _) hC)
  · intro F hF
    obtain ⟨M, hM, hVact⟩ := hV.act F hF
    obtain ⟨E, hE, hTact⟩ := hT.act M hM
    refine ⟨E, hE, ?_⟩
    intro p k
    obtain ⟨qT, hqT⟩ := hTact p (k+1)
    obtain ⟨qV, hqV⟩ := hVact qT (k+1)
    refine ⟨qV, ?_⟩
    intro b
    obtain ⟨lV, hlV⟩ := hqV b
    obtain ⟨lT, hlT⟩ := hqT lV
    refine ⟨max lT lV, ?_⟩
    intro H hH
    filter_upwards [hlT H ((le_max_left _ _).trans hH), hlV H ((le_max_right _ _).trans hH),
      latePassMap_small (C+1) (add_nonneg hC zero_le_one)] with s hTs hVs hs
    intro t ht i u hu
    have hvar : |t| *s^(max lT lV) ≤ |t| *s^lT :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs.1.le hs.2.1 (le_max_left _ _)) (abs_nonneg _)
    obtain ⟨v, hv, hvQ⟩ := hTs t ht i u (hp hu le_rfl le_rfl hvar)
    obtain ⟨w, hw, hwR⟩ := hVs t ht i v hvQ
    refine ⟨w, ?_, hwR⟩
    change ‖V i (T i u) - w‖ ≤ s^k
    calc
      _ = ‖V i (T i u - v) + (V i v - w)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖V i (T i u - v)‖ + ‖V i v - w‖ := norm_add_le _ _
      _ ≤ C*s^(k+1) + s^(k+1) := add_le_add
        (((V i).le_of_opNorm_le (hVA i) _).trans (mul_le_mul_of_nonneg_left hv hC)) hw
      _ = (C+1)*s^(k+1) := by ring
      _ ≤ _ := lateMany_mul_pow hs.1.le hs.2.2 k

/-- Pull a uniform pass back along a map of indices. -/
theorem LatePass.reindex (h : LatePass P Q T) (g : κ → ι) :
    LatePass P Q (fun j => T (g j)) := by
  obtain ⟨C, hC, hT⟩ := h.bounded
  refine ⟨⟨C, hC, fun j => hT (g j)⟩, ?_⟩
  intro F hF
  obtain ⟨E, hE, hact⟩ := h.act F hF
  refine ⟨E, hE, ?_⟩
  intro p k
  obtain ⟨q, hq⟩ := hact p k
  refine ⟨q, ?_⟩
  intro b
  obtain ⟨l, hl⟩ := hq b
  refine ⟨l, ?_⟩
  intro H hH
  exact (hl H hH).mono fun _ hs t ht j u hu => hs t ht (g j) u hu

end General

private theorem latePassMap_profile_sum {Y α : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {Q : LateFamily Y} (hq : LateLinear Q) {t E D L : ℝ} (s : Finset α) {v : α → Y}
    (hv : ∀ i ∈ s, Q t E D L (v i)) :
    Q t E (∑ _ ∈ s, D) (∑ _ ∈ s, L) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (hq.zero (t := t) (E := E))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hq.add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

section Group

variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {c : Constants} {m n : ℕ}
  {P : LateFamily X} {Q : LateFamily Y}

/-- Regard one output mode as a finite sum with just that term. -/
theorem LatePass.toGroupSum {T : ι → X →L[ℂ] LowerClockCartesianL2 m n}
    (h : LatePass P (lateGroupModes c m n) T) : LatePass P (LateGroupSum c m n) T := by
  refine ⟨h.bounded, ?_⟩
  intro F hF
  obtain ⟨E, hE, hact⟩ := h.act F hF
  refine ⟨E, hE, ?_⟩
  intro p k
  obtain ⟨q, hq⟩ := hact p k
  refine ⟨q, ?_⟩
  intro b
  obtain ⟨l, hl⟩ := hq b
  refine ⟨l, ?_⟩
  intro H hH
  filter_upwards [hl H hH, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
    with s hs hs₀ t ht i u hu
  obtain ⟨v, hv, hm⟩ := hs t ht i u hu
  have hpos : 0 < s := hs₀
  exact ⟨v, hv, LateGroupSum.single (inv_nonneg.mpr (pow_nonneg hpos.le _))
    (mul_nonneg (abs_nonneg _) (pow_nonneg hpos.le _)) hm⟩

/-- Apply a mode pass to every partition. One extra power absorbs the fixed
cardinality in both the error and the output profile bounds. -/
theorem LatePass.ofGroupModes {T : ι → LowerClockCartesianL2 m n →L[ℂ] Y}
    (h : LatePass (lateGroupModes c m n) Q T) (hq : LateLinear Q) :
    LatePass (LateGroupSum c m n) Q T := by
  let Partition := SignedPhasePartition (2+m+n)
  let N : ℝ := Fintype.card Partition
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨h.bounded, ?_⟩
  intro F hF
  obtain ⟨E, hE, hact⟩ := h.act F hF
  refine ⟨E, hE, ?_⟩
  intro p k
  obtain ⟨q, hq'⟩ := hact p (k+1)
  refine ⟨q+1, ?_⟩
  intro b
  obtain ⟨l, hl⟩ := hq' (b+1)
  refine ⟨l, ?_⟩
  intro H hH
  filter_upwards [hl H hH, latePassMap_small N hN] with s hs hsmall
  intro t ht i u hu
  have hD : 0 ≤ (s^q)⁻¹ := inv_nonneg.mpr (pow_nonneg hsmall.1.le _)
  have hL (a : ℕ) : 0 ≤ |t| * s^a := mul_nonneg (abs_nonneg _) (pow_nonneg hsmall.1.le _)
  obtain ⟨v, huv, hv⟩ := hu.decompose (hL l)
  have hpart (π : Partition) :
      ∃ w, ‖T i (v π) - w‖ ≤ s^(k+1) ∧ Q t F (s^q)⁻¹ (|t| *s^(b+1)) w := by
    rcases hv π with hz | hm
    · refine ⟨0, ?_, hq.mono hq.zero le_rfl hD (hL (b+1))⟩
      simpa only [hz, map_zero, sub_zero, norm_zero] using pow_nonneg hsmall.1.le (k+1)
    · exact hs t ht i (v π) hm
  choose w hw hwQ using hpart
  have hsum : Q t F (N * (s^q)⁻¹) (N * (|t| * s^(b+1))) (∑ π, w π) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N] using
      latePassMap_profile_sum hq Finset.univ (fun π _ => hwQ π)
  refine ⟨∑ π, w π, ?_, hq.mono hsum le_rfl ?_ ?_⟩
  · rw [huv, map_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ π, ‖T i (v π) - w π‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Partition, s^(k+1) := Finset.sum_le_sum fun π _ => hw π
      _ = N*s^(k+1) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      _ ≤ _ := lateMany_mul_pow hsmall.1.le hsmall.2.2 k
  · exact lateMany_mul_inv_pow hsmall.1 hsmall.2.2 q
  · rw [mul_left_comm N]
    exact mul_le_mul_of_nonneg_left (lateMany_mul_pow hsmall.1.le hsmall.2.2 b) (abs_nonneg _)

end Group

end QG.Scalar.Scattering
