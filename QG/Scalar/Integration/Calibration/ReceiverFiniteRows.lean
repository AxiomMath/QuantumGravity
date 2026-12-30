import QG.Scalar.Integration.Calibration.ReceiverGuardAperture

/-! The signed receiver row trace on its finite native dyadic aperture. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

private theorem exists_receiverDyadicCeiling (center : ℝ) : ∃ n : ℕ, 16 * center < r n :=
  pow_unbounded_of_one_lt _ (by norm_num : (1 : ℝ) < 2)

/-- Keep precisely the active native radii in the closed multiplicative
aperture. The preliminary finite range includes every such radius. -/
def receiverDyadicAperture (s : Schedule) (center : ℝ) : Finset ℕ :=
  (Finset.range (Nat.find (exists_receiverDyadicCeiling center))).filter
    (fun j => s.floor ≤ j ∧ center / 16 ≤ r j ∧ r j ≤ 16 * center)

theorem mem_receiverDyadicAperture {center : ℝ} {j : ℕ} :
    j ∈ receiverDyadicAperture s center ↔
      s.floor ≤ j ∧ center / 16 ≤ r j ∧ r j ≤ 16 * center := by
  rw [receiverDyadicAperture, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  by_contra hn
  have hmono : r (Nat.find (exists_receiverDyadicCeiling center)) ≤ r j :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_not_gt hn)
  exact (Nat.find_spec (exists_receiverDyadicCeiling center)).not_ge (hmono.trans hj.2.2)

/-- The ratio of aperture endpoints is `2^8`, so even with both
endpoints included there are at most nine native dyadic rows. -/
theorem receiverDyadicAperture_card_le (s : Schedule) (center : ℝ) :
    (receiverDyadicAperture s center).card ≤ 9 := by
  let A := receiverDyadicAperture s center
  change A.card ≤ 9
  by_cases hA : A.Nonempty
  · let j₀ := A.min' hA
    have hj₀ : j₀ ∈ A := Finset.min'_mem _ _
    have hlo := (mem_receiverDyadicAperture.mp hj₀).2.1
    have hsub : A ⊆ Finset.Icc j₀ (j₀ + 8) := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le A j hj, ?_⟩
      have hhi := (mem_receiverDyadicAperture.mp hj).2.2
      have htop : r j ≤ r (j₀ + 8) := by
        have he : r (j₀ + 8) = 256 * r j₀ := by norm_num [r, pow_add, mul_comm]
        rw [he]
        linarith only [hlo, hhi]
      by_contra hn
      exact htop.not_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_of_not_ge hn))
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
    decide

/-- The same rows with their original signed readings and unit weights.
Each excluded row is bounded in absolute value before summing over the
entered columns. -/
theorem receiverGuard_finiteRows (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Windows b) (P G : Op x.H) (hGuard : GuardInput S b P G)
    {L a : ℝ} (hL : 0 < L) (ha : 0 < a) (v : ℕ → x.H.E)
    (hInt : ∀ i, Integrable ({t : ℝ | t / L ∉ Icc (a / 2) (2 * a)}.indicator (fun t => t / L))
      (x.F.energy.law (v i)))
    (hPrice : Summable (fun i => receiverOffScalePrice x L a (v i))) :
    let center := L * a / c.mass
    let y (i : ℕ) := G (b.guardOp (P (v i)))
    let F (i j : ℕ) := if s.floor ≤ j ∧ (r j < center / 16 ∨ 16 * center < r j)
      then corrected h j (y i) else 0
    let K := (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2) * (65 / 64 : ℝ) ^ 16
    Summable (fun q : ℕ × ℕ => |F q.1 q.2|) ∧
      (∑' i, ∑' j, |F i j|) ≤ K * (∑' i, receiverOffScalePrice x L a (v i)) ∧
      (∑' j, ∑' i, if s.floor ≤ j then corrected h j (y i) else 0) =
        (∑ j ∈ receiverDyadicAperture s center, ∑' i, corrected h j (y i)) + (∑' i, ∑' j, F i j) ∧
      |∑' i, ∑' j, F i j| ≤ K * (∑' i, receiverOffScalePrice x L a (v i)) := by
  intro center y F K
  let A := receiverDyadicAperture s center
  let k (j : ℕ) := ∑' i, corrected h j (y i)
  let keep (j : ℕ) := if j ∈ A then k j else 0
  let outside (j : ℕ) := ∑' i, F i j
  have hGuardRows (i : ℕ) : Summable (fun j => |F i j|) ∧
      (∑' j, |F i j|) ≤ K * receiverOffScalePrice x L a (v i) := by
    obtain ⟨hs, hb⟩ := receiverGuard_excludedRows S hF h P G hGuard hL ha (v i) (hInt i)
    exact ⟨hs, hb.trans_eq (mul_assoc _ _ _).symm⟩
  have hOuterAbs : Summable (fun i => ∑' j, |F i j|) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
      (fun i => (hGuardRows i).2) (hPrice.mul_left K)
  have hAbs : Summable (fun q : ℕ × ℕ => |F q.1 q.2|) :=
    (summable_prod_of_nonneg (fun q : ℕ × ℕ => abs_nonneg (F q.1 q.2))).mpr
      ⟨fun i => (hGuardRows i).1, hOuterAbs⟩
  have hSigned : Summable (fun q : ℕ × ℕ => F q.1 q.2) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  have hCost : (∑' i, ∑' j, |F i j|) ≤ K * (∑' i, receiverOffScalePrice x L a (v i)) :=
    (hOuterAbs.tsum_le_tsum (fun i => (hGuardRows i).2) (hPrice.mul_left K)).trans_eq
      tsum_mul_left
  have hKeep : Summable keep :=
    summable_of_ne_finset_zero (s := A) fun j hj => ite_eq_right hj
  have hKeepSum : (∑' j, keep j) = ∑ j ∈ A, k j := by
    rw [tsum_eq_sum (s := A) (fun j hj => show keep j = 0 from ite_eq_right hj)]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left hj
  have hOutside : Summable outside := hSigned.prod_symm.prod
  have hSplit (j : ℕ) :
      (∑' i, if s.floor ≤ j then corrected h j (y i) else 0) = keep j + outside j := by
    by_cases hf : s.floor ≤ j
    · by_cases ha : r j < center / 16 ∨ 16 * center < r j
      · have hj : j ∉ A := fun hj => by
          obtain ⟨_, hlo, hhi⟩ := mem_receiverDyadicAperture.mp hj
          exact ha.elim (fun hlt => hlt.not_ge hlo) (fun hlt => hlt.not_ge hhi)
        simp only [keep, ite_eq_right hj, outside, F, hf, ha, and_self, ite_true, zero_add]
      · have hj : j ∈ A := mem_receiverDyadicAperture.mpr
          ⟨hf, le_of_not_gt fun hlt => ha (Or.inl hlt),
            le_of_not_gt fun hlt => ha (Or.inr hlt)⟩
        simp only [keep, ite_eq_left hj, k, outside, F, hf, ha, and_false, ite_false,
          tsum_zero, add_zero, ite_true]
    · have hj : j ∉ A := fun hj => hf (mem_receiverDyadicAperture.mp hj).1
      simp only [keep, ite_eq_right hj, outside, F, hf, false_and, ite_false, tsum_zero, add_zero]
  refine ⟨hAbs, hCost, ?_, ?_⟩
  · simp_rw [hSplit]
    rw [hKeep.tsum_add hOutside, hKeepSum]
    exact congrArg (fun z => (∑ j ∈ A, k j) + z) (Summable.tsum_comm (f := F) hSigned)
  · have hNorm (i : ℕ) : |∑' j, F i j| ≤ ∑' j, |F i j| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (show Summable (fun j => ‖F i j‖) by simpa only [Real.norm_eq_abs] using (hGuardRows i).1)
    have hOuterNorm : Summable (fun i => |∑' j, F i j|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hNorm hOuterAbs
    have hTotal : |∑' i, ∑' j, F i j| ≤ ∑' i, |∑' j, F i j| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (show Summable (fun i => ‖∑' j, F i j‖) by simpa only [Real.norm_eq_abs] using hOuterNorm)
    exact (hTotal.trans (hOuterNorm.tsum_le_tsum hNorm hOuterAbs)).trans hCost

end QG.Scalar.Integration
