import QG.Scalar.Laboratory.Controls.LabFrameInsertion

/-! Insertion of a joint scalar amplitude on the original forty high legs. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

open private QG.Scalar.Laboratory.insertionFactor QG.Scalar.Laboratory.addSlot_ordered QG.Scalar.Laboratory.fixesHigh QG.Scalar.Laboratory.exists_tailPerm QG.Scalar.Laboratory.tailPerm
  QG.Scalar.Laboratory.tailPerm_high QG.Scalar.Laboratory.tailPerm_low QG.Scalar.Laboratory.labelRadius_unique QG.Scalar.Laboratory.labelRadius_high QG.Scalar.Laboratory.card_fixesHigh
  from QG.Scalar.Laboratory.Controls.LabFrameInsertion

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {c : Constants} {j m : ℕ}

private def scalarHead (g : Forty → ℂ) : Sector 40 :=
  fun p a => if a = (fun _ => sc) then g p else 0

private theorem scalarHead_ordered {g : Forty → ℂ} (hg : MemLp g 2 volume) :
    ScalarModel.Ordered (scalarHead g) := by
  refine ⟨fun a => ?_, ae_of_all _ fun p a l => ?_⟩
  · by_cases ha : a = (fun _ => sc)
    · simpa only [scalarHead, ite_eq_left ha] using hg
    · simpa only [scalarHead, ite_eq_right ha] using
        (MemLp.zero' : MemLp (fun _ : Forty => (0 : ℂ)) 2 volume)
  · have hTT (i k : Axis) : scalarHead g p (Function.update a l (tt i k)) = 0 := by
      apply ite_eq_right
      intro h
      have hl := congrFun h l
      simp [tt, sc] at hl
    simp [Screen, hTT]

def scalarInsertionSector (g : Forty → ℂ) (u : Sector m) : Sector (40 + m) :=
  (QG.Scalar.Laboratory.insertionFactor m : ℂ) • symmetrize (addSlot (scalarHead g) u)

/-- The joint scalar insertion has the Bose symmetry, screen law and
sector square integrability of the original Fock carrier. -/
theorem scalarInsertionSector_valid {g : Forty → ℂ} (hg : MemLp g 2 volume)
    {u : Sector m} (hu : SymmetricSector u) : SymmetricSector (scalarInsertionSector g u) := by
  have hs := Scattering.ordered_symmetrize (QG.Scalar.Laboratory.addSlot_ordered
    (scalarHead_ordered hg) ⟨hu.1, hu.2.2⟩)
  let z : ℂ := QG.Scalar.Laboratory.insertionFactor m
  refine ⟨fun a => (hs.1 a).const_smul z, fun π => ?_, ?_⟩
  · filter_upwards [hs.2.1 π] with k hk a
    simp only [scalarInsertionSector, Pi.smul_apply, hk]
  · filter_upwards [hs.2.2] with k hk a l
    exact screen_smul z (hk a l)

private theorem scalarInsertion_term_fixesHigh (hj : 2 ≤ j) {g : Forty → ℂ}
    (hg : ∀ p, g p ≠ 0 → highSupport c j p)
    {u : Sector m} {p : Forty} {k : Shell m} {a : Spins m}
    (hp : highSupport c j p) (hk : ∀ i, c.length * ‖k i‖ < 1)
    {σ : Equiv.Perm (Fin (40 + m))}
    (h : addSlot (scalarHead g) u (Fin.append p k ∘ σ)
      (Fin.append (fun _ => sc) a ∘ σ) ≠ 0) : QG.Scalar.Laboratory.fixesHigh σ := by
  have hHead := (mul_ne_zero_iff.mp h).1
  have hG : g (fun i => (Fin.append p k ∘ σ) (Fin.castAdd m i)) ≠ 0 := by
    intro hz
    apply hHead
    unfold scalarHead
    rw [hz]
    split_ifs <;> rfl
  intro i
  have hi := hg _ hG i
  rw [Function.comp_apply] at hi
  generalize hy : σ (Fin.castAdd m i) = t at hi ⊢
  cases t using Fin.addCases with
  | left l =>
    simp only [Fin.append_left] at hi
    rw [QG.Scalar.Laboratory.labelRadius_unique hj hi (hp l)]
  | right l =>
    simp only [Fin.append_right] at hi
    exact (not_lt_of_ge (QG.Scalar.Laboratory.labelRadius_high hj hi).le (hk l)).elim

private theorem scalarInsertion_tail_term (g : Forty → ℂ) {u : Sector m}
    (hu : SymmetricSector u) (p : Forty) :
    ∀ᵐ k : Shell m ∂volume, ∀ a : Spins m, ∀ σ : Equiv.Perm (Fin (40 + m)),
      QG.Scalar.Laboratory.fixesHigh σ →
      addSlot (scalarHead g) u (Fin.append p k ∘ σ)
        (Fin.append (fun _ => sc) a ∘ σ) = g p * u k a := by
  filter_upwards [ae_all_iff.mpr hu.2.1] with k hk a σ hσ
  obtain ⟨τ, rfl⟩ := QG.Scalar.Laboratory.exists_tailPerm hσ
  have hLow (α : Type) (p' : Fin 40 → α) (k' : Fin m → α) :
      (fun i => (Fin.append p' k' ∘ QG.Scalar.Laboratory.tailPerm τ) (Fin.natAdd 40 i)) = k' ∘ τ := by
    funext i
    simp only [Function.comp_apply, QG.Scalar.Laboratory.tailPerm_low, Fin.append_right]
  have hHigh := QG.Scalar.Laboratory.tailPerm_high τ
  unfold QG.Scalar.Laboratory.fixesHigh at hHigh
  unfold addSlot
  rw [hLow Space3 p k, hLow Component (fun _ => sc) a, hk τ a]
  simp only [scalarHead, Function.comp_apply, hHigh, Fin.append_left, ite_true]

/-- The ordered high mark extracts the full joint scalar with the same
square-root normalization as the original product insertion. -/
theorem scalarInsertionSector_marked (hj : 2 ≤ j)
    {g : Forty → ℂ} (hg : ∀ p, g p ≠ 0 → highSupport c j p)
    {u : Sector m} (hu : SymmetricSector u) (p : Forty) (hp : highSupport c j p) :
    ∀ᵐ k : Shell m ∂volume, (∀ i, c.length * ‖k i‖ < 1) →
      ∀ a : Spins m, (QG.Scalar.Laboratory.insertionFactor m : ℂ) *
        scalarInsertionSector g u (Fin.append p k) (Fin.append (fun _ => sc) a) =
        g p * u k a := by
  filter_upwards [scalarInsertion_tail_term g hu p] with k hk hLow a
  let r := g p * u k a
  have hTerm (σ : Equiv.Perm (Fin (40 + m))) :
      addSlot (scalarHead g) u (Fin.append p k ∘ σ)
        (Fin.append (fun _ => sc) a ∘ σ) = if QG.Scalar.Laboratory.fixesHigh σ then r else 0 := by
    split_ifs with hσ
    · exact hk a σ hσ
    · by_contra h
      exact hσ (scalarInsertion_term_fixesHigh hj hg hp hLow h)
  have hN : (↑((40 + m).factorial) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (40 + m)
  have hM : (↑m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hSq : (QG.Scalar.Laboratory.insertionFactor m : ℂ) ^ 2 = (↑((40 + m).factorial) : ℂ) / ↑m.factorial := by
    rw [← Complex.ofReal_pow, QG.Scalar.Laboratory.insertionFactor, Real.sq_sqrt (by positivity), Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
  change (QG.Scalar.Laboratory.insertionFactor m : ℂ) * _ = r
  simp only [scalarInsertionSector, Pi.smul_apply, smul_eq_mul, symmetrize, hTerm]
  rw [← Finset.sum_filter, Finset.sum_const, QG.Scalar.Laboratory.card_fixesHigh, nsmul_eq_mul, ← mul_assoc,
    ← pow_two, hSq]
  field_simp

end QG.Scalar.Measurements.Laboratory
