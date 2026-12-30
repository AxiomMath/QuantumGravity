import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMatrixRows

/-! A creation in the selected span increases the selected occupation by one. -/

noncomputable section

open Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Oscillator Recognition

open private hitOccColumns hitOccCut hitCreator hit_cut_commutes hit_raise_q_exact
  from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
open private hit_cut_idem from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl
open private hit_lower_equal hit_mode_sum hit_sum_amplitude from QG.Scalar.Laboratory.Newton.Probes.NewtonHitMatrixRows
open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

set_option autoImplicit false

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem hit_column_insert (n k : ℕ) (i : Fin d) :
    let P := hitOccCut e he ho
    let C := hitCreator e he ho n i
    P k * C = C * (if k = 0 then 0 else P (k-1)) := by
  let T := hitOccColumns e he ho
  let P := hitOccCut e he ho
  let C := hitCreator e he ho n i
  apply onTotal (wickOccupation_total T)
  rintro ⟨a,w⟩
  change P k (C (T.V a w)) = C ((if k = 0 then 0 else P (k-1)) (T.V a w))
  have hC := relativeEntry_countMiddle_apply T n i (fun _ => 1) a w
  change C (T.V a w) = _ at hC
  rw [hC]
  cases k with
  | zero =>
    simp only [ite_true, zero_apply, map_zero]
    split
    · rw [map_smul, newton_hit_occupation_cut_apply, level_add_step]
      simp
    · exact map_zero _
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    rw [newton_hit_occupation_cut_apply]
    change _ = C (if level a ≤ k then T.V a w else 0)
    by_cases hn : level a ≤ n
    · rw [ite_eq_left hn, map_smul, newton_hit_occupation_cut_apply, level_add_step]
      by_cases hk : level a ≤ k
      · rw [ite_eq_left hk, ite_eq_left (Nat.succ_le_succ hk), hC, ite_eq_left hn]
      · rw [ite_eq_right hk, ite_eq_right (show ¬ level a + 1 ≤ k + 1 by omega), smul_zero, map_zero]
    · rw [ite_eq_right hn, map_zero]
      by_cases hk : level a ≤ k
      · rw [ite_eq_left hk, hC, ite_eq_right hn]
      · rw [ite_eq_right hk, map_zero]

private theorem hit_insert_generator (n k : ℕ) (i : Fin d) :
    let P := hitOccCut e he ho
    let L := newtonHitLower (n+1) (he i)
    P k * L.adjoint = L.adjoint * (if k = 0 then 0 else P (k-1)) := by
  let P := hitOccCut e he ho
  let Q := newtonHitQ n
  change P k * (newtonHitLower (n+1) (he i)).adjoint =
    (newtonHitLower (n+1) (he i)).adjoint * (if k = 0 then 0 else P (k-1))
  have hQ : Commute (if k = 0 then 0 else P (k-1)) Q := by
    split
    · exact Commute.zero_left Q
    · exact hit_cut_commutes e he ho _ n
  rw [hit_raise_q_exact e he ho, ← mul_assoc, hit_column_insert e he ho, mul_assoc, hQ.eq, ← mul_assoc]

/-- Creation in the selected span carries the input tail above `k-1`
into the output tail above `k`. For `k = 0` every input is allowed. -/
theorem newton_hit_insert (n k : ℕ) {f : Amp} (hf : Amplitude f)
    (h : ampLp f ∈ Submodule.span ℂ (range fun i => ampLp (e i))) :
    let R := fun j => 1 - newton_hit_occupation_cut completedSectors e he ho j
    (1 - R k) * (newtonHitLower (n+1) hf).adjoint * (if k = 0 then 1 else R (k-1)) = 0 := by
  let P := hitOccCut e he ho
  let B : Op completedHilbert := if k = 0 then 0 else P (k-1)
  let G : Op completedHilbert := if k = 0 then 1 else 1 - P (k-1)
  change (1 - (1 - P k)) * (newtonHitLower (n+1) hf).adjoint * G = 0
  have hBG : B * G = 0 := by
    dsimp only [B, G]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false, mul_sub, mul_one]
      rw [show P (k-1) * P (k-1) = P (k-1) from hit_cut_idem completedSectors e he ho (k-1),
        sub_self]
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  let u (i : Fin d) := z i • e i
  have hu (i : Fin d) : Amplitude (u i) := amplitude_smul _ (he i)
  have hsum := hit_mode_sum Finset.univ u hu (n+1)
  have hLp (i : Fin d) : ampLp (u i) = z i • ampLp (e i) := ampLp_smul (z i) (he i)
  have ha : ampLp (∑ i, u i) = ampLp f := by
    simpa only [hsum.1, hLp] using hz
  have hL : newtonHitLower (n+1) hf = ∑ i, conj (z i) • newtonHitLower (n+1) (he i) := by
    rw [hit_lower_equal (n+1) hf (hit_sum_amplitude _ _ hu) ha.symm, hsum.2]
    exact Finset.sum_congr rfl fun i _ => newtonHitLower_smul (n+1) (z i) (he i)
  rw [sub_sub_cancel, hL, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  simp only [map_smulₛₗ, starRingEnd_apply, star_star, mul_smul_comm, smul_mul_assoc]
  rw [hit_insert_generator e he ho n k i, mul_assoc]
  change z i • ((newtonHitLower (n+1) (he i)).adjoint * (B * G)) = 0
  rw [hBG, mul_zero, smul_zero]

end QG.Scalar.Laboratory
