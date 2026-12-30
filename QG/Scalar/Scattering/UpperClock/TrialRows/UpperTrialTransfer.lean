import QG.Spectral.Calculus

/-! Transfer of bounded trial words through sharp upper energy cuts.
A polynomial may be evaluated after compression when the largest
intermediate transfer fits below the compression ceiling. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {H : Hilbert} (S : Spectrum H)

private theorem trialEnergyCut_mul {d e : ℝ} (h : d ≤ e) :
    S.P (Iic e) * S.P (Iic d) = S.P (Iic d) := by
  rw [← S.inter _ _ measurableSet_Iic measurableSet_Iic,
    inter_eq_right.mpr (Iic_subset_Iic.mpr h)]

/-- The output of a trial row on E ≤ b has energy at most b+w. -/
def TrialTransferUp (A : Op H) (w : ℝ) : Prop :=
  ∀ b, S.P (Iic (b+w)) * A * S.P (Iic b) = A * S.P (Iic b)

namespace TrialTransferUp

variable {S} {A B : Op H} {u w : ℝ}

theorem enlarge (hA : TrialTransferUp S A w) (b e : ℝ) (h : b+w ≤ e) :
    S.P (Iic e) * A * S.P (Iic b) = A * S.P (Iic b) := by
  calc
    _ = S.P (Iic e) * (A * S.P (Iic b)) := by rw [mul_assoc]
    _ = S.P (Iic e) * (S.P (Iic (b+w)) * A * S.P (Iic b)) := by rw [hA b]
    _ = A * S.P (Iic b) := by
      rw [← mul_assoc, ← mul_assoc, trialEnergyCut_mul S h]
      exact hA b

theorem mul (hA : TrialTransferUp S A u) (hB : TrialTransferUp S B w) :
    TrialTransferUp S (A*B) (w+u) := by
  intro b
  let X := S.P (Iic b)
  let Y := S.P (Iic (b+w))
  let Z := S.P (Iic (b+w+u))
  have ha : Z*A*Y = A*Y := hA (b+w)
  have hb : Y*B*X = B*X := hB b
  rw [← add_assoc]
  change Z * (A*B) * X = (A*B) * X
  calc
    _ = Z*A*(B*X) := by noncomm_ring
    _ = (Z*A*Y)*(B*X) := by rw [mul_assoc (Z*A), ← mul_assoc Y, hb]
    _ = (A*B)*X := by rw [ha, mul_assoc A, ← mul_assoc Y, hb, ← mul_assoc]

theorem pow (hA : TrialTransferUp S A w) (n : ℕ) :
    TrialTransferUp S (A^n) ((n : ℝ)*w) := by
  induction n with
  | zero =>
      intro b
      simpa only [pow_zero, Nat.cast_zero, zero_mul, add_zero, mul_one, one_mul] using
        trialEnergyCut_mul S (le_refl b)
  | succ n ih =>
      rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
      exact hA.mul ih

theorem lower_of_selfAdjoint (hA : TrialTransferUp S A w) (hs : IsSelfAdjoint A) (b : ℝ) :
    S.P (Iic b) * A * S.P (Iic (b+w)) = S.P (Iic b) * A := by
  have h₁ := (S.symm (Iic b) measurableSet_Iic).star_eq
  have h₂ := (S.symm (Iic (b+w)) measurableSet_Iic).star_eq
  simpa only [star_mul, h₁, h₂, hs.star_eq, mul_assoc] using
    congrArg star (hA b)

/-- Internal upper truncations cancel in each word up to its exact total
transfer. This holds for all vectors in the original free lower test. -/
theorem compressed_pow (hA : TrialTransferUp S A w) (hw : 0 ≤ w) (b L : ℝ)
    (n : ℕ) (hL : b + (n : ℝ)*w ≤ L) :
    (S.P (Iic L) * A * S.P (Iic L))^n * S.P (Iic b) = A^n * S.P (Iic b) := by
  induction n with
  | zero => simp only [pow_zero]
  | succ n ih =>
      have hL' : b + (n : ℝ)*w ≤ L := by
        rw [Nat.cast_succ, add_mul, one_mul] at hL
        linarith
      let P := S.P (Iic L)
      let Q := S.P (Iic b)
      let C := P*A*P
      have h₁ : P*A^n*Q = A^n*Q := (hA.pow n).enlarge b L hL'
      have h₂ : P*A^(n+1)*Q = A^(n+1)*Q := (hA.pow (n+1)).enlarge b L hL
      change C^(n+1) * Q = A^(n+1) * Q
      calc
        _ = C*(C^n*Q) := by rw [pow_succ', mul_assoc]
        _ = P*A*(P*A^n*Q) := by rw [ih hL']; dsimp [C]; noncomm_ring
        _ = P*A^(n+1)*Q := by rw [h₁, pow_succ']; noncomm_ring
        _ = _ := h₂

/-- The bounded saturation polynomial agrees with the uncompressed one
on the tested incoming columns, term by term at its own degree. -/
theorem compressed_polynomial (hA : TrialTransferUp S A w) (hw : 0 ≤ w)
    (b L : ℝ) (I : Finset ℕ) (α : ℕ → ℂ) (hL : ∀ n ∈ I, b + (n : ℝ)*w ≤ L) :
    (∑ n ∈ I, α n • (S.P (Iic L) * A * S.P (Iic L))^n) * S.P (Iic b) =
      (∑ n ∈ I, α n • A^n) * S.P (Iic b) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [smul_mul_assoc, hA.compressed_pow hw b L n (hL n hn)]

end TrialTransferUp

end QG.Scalar.Scattering
