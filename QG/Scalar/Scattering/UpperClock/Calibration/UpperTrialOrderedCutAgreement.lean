import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedTransfer

/-! Local equality below the free compression ceiling is preserved by
the ordered products at their actual successive transfer prices. -/

noncomputable section
open Set
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert} {S : Spectrum H}

private theorem trialCutAgreement_cast {b e : ℝ} (h : b ≤ e) :
    S.P (Iic e) * S.P (Iic b) = S.P (Iic b) := by
  rw [← S.inter _ _ measurableSet_Iic measurableSet_Iic,
    inter_eq_right.mpr (Iic_subset_Iic.mpr h)]

/-- Both realizations agree on each original free test whose input
and full transfer fit below the common ceiling. -/
def TrialCutAgreement (S : Spectrum H) (A B : Op H) (cap w : ℝ) : Prop :=
  ∀ b, b+w ≤ cap → A*S.P (Iic b) = B*S.P (Iic b)

namespace TrialCutAgreement

variable {A A' B B' : Op H} {cap u v : ℝ}

theorem eq_refl (A : Op H) (cap u : ℝ) : TrialCutAgreement S A A cap u :=
  fun _ _ => rfl

theorem mono (h : TrialCutAgreement S A B cap u) (huv : u ≤ v) :
    TrialCutAgreement S A B cap v :=
  fun b hb => h b ((add_le_add_right huv b).trans hb)

theorem compressed (hA : TrialTransferUp S A u) (hu : 0 ≤ u) (cap : ℝ) :
    TrialCutAgreement S (S.P (Iic cap)*A*S.P (Iic cap)) A cap u := by
  intro b hb
  rw [mul_assoc (S.P (Iic cap)*A), trialCutAgreement_cast ((le_add_of_nonneg_right hu).trans hb)]
  exact hA.enlarge b cap hb

theorem mul (hA : TrialCutAgreement S A A' cap u) (hB : TrialCutAgreement S B B' cap v)
    (hu : 0 ≤ u) (hB' : TrialTransferUp S B' v) :
    TrialCutAgreement S (A*B) (A'*B') cap (v+u) := by
  intro b hb
  have hb₁ : b+v ≤ cap := (le_add_of_nonneg_right hu).trans (by linarith only [hb])
  have hb₂ : b+v+u ≤ cap := by linarith only [hb]
  let P := S.P (Iic b)
  let Q := S.P (Iic (b+v))
  have hY : Q*(B'*P) = B'*P := by rw [← mul_assoc, hB' b]
  change (A*B)*P = (A'*B')*P
  calc
    _ = A*(B'*P) := by rw [mul_assoc, hB b hb₁]
    _ = (A*Q)*(B'*P) := by rw [mul_assoc, hY]
    _ = (A'*Q)*(B'*P) := by rw [hA (b+v) hb₂]
    _ = _ := by rw [mul_assoc, hY, ← mul_assoc]

theorem add (hA : TrialCutAgreement S A A' cap u) (hB : TrialCutAgreement S B B' cap u) :
    TrialCutAgreement S (A+B) (A'+B') cap u := by
  intro b hb
  rw [add_mul, add_mul, hA b hb, hB b hb]

theorem sub (hA : TrialCutAgreement S A A' cap u) (hB : TrialCutAgreement S B B' cap u) :
    TrialCutAgreement S (A-B) (A'-B') cap u := by
  intro b hb
  rw [sub_mul, sub_mul, hA b hb, hB b hb]

theorem smulReal (hA : TrialCutAgreement S A A' cap u) (r : ℝ) :
    TrialCutAgreement S (r • A) (r • A') cap u := by
  intro b hb
  rw [smul_mul_assoc, smul_mul_assoc, hA b hb]

theorem pow (hA : TrialCutAgreement S A A' cap u) (hu : 0 ≤ u)
    (hA' : TrialTransferUp S A' u) (n : ℕ) :
    TrialCutAgreement S (A^n) (A'^n) cap ((n : ℝ)*u) := by
  induction n with
  | zero => simp only [pow_zero]; exact eq_refl _ _ _
  | succ n ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul]
    exact hA.mul ih hu (hA'.pow n)

theorem aeval (hA : TrialCutAgreement S A A' cap u) (hu : 0 ≤ u)
    (hA' : TrialTransferUp S A' u) (p : ℝ[X]) :
    TrialCutAgreement S (Polynomial.aeval A p) (Polynomial.aeval A' p) cap
      ((p.natDegree : ℝ)*u) := by
  intro b hb
  simp only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : (n : ℝ) ≤ p.natDegree := by exact_mod_cast Finset.mem_range_succ_iff.mp hn
  have hb' : b + (n : ℝ)*u ≤ cap :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hn' hu) b).trans hb
  rw [hA.pow hu hA' n b hb']

end TrialCutAgreement

end QG.Scalar.Scattering
