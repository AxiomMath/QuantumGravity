import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPrice
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitContactSum
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare

/-! On a total-count square the cosine contacts are finite sums of the
original spectator-number operators. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

open private countOuterRow from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private hitContactBlock hit_contact_left_zero from QG.Scalar.Laboratory.Newton.Probes.NewtonHitContactSum

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem hit_cosine_form_tsum {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (ħ : ℝ) (r cap : ℕ) (F : ℕ → ℝ)
    (x y : completedHilbert.E) (hx : newtonHitQ r x = x) :
    (∑' m, wickVertexCubeTranslatedForm C l completedSectors ħ m cap F x y) =
      ∑ m ∈ Finset.range (r-1), wickVertexCubeTranslatedForm C l completedSectors ħ m cap F x y := by
  apply tsum_eq_sum
  intro m hm
  have h : ¬m + 1 < r := by
    simp only [Finset.mem_range] at hm
    omega
  change (∫ b, hitContactBlock C l ħ cap F x y (m+1) m b) / ((2 * Real.pi)^3 : ℝ) = 0
  have hzero (b : Space3) : hitContactBlock C l ħ cap F x y (m+1) m b = 0 := by
    unfold hitContactBlock
    rw [hit_contact_left_zero C l r (m+1) h hx b, inner_zero_left]
  simp only [hzero, integral_zero, zero_div]

/-- The normalized contact for each cosine has a bounded operator on the
full Fock space, compressed on both sides by the same total number cut.
One common operator norm controls every cosine index of the cube triple. -/
theorem newton_hit_cosine_operators {N : ℕ} (C : WickVertexCubeFamily N)
    (d : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) {ħ : ℝ} (hħ : ħ ≠ 0) (r cap : ℕ)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) :
    let l := wickVertexCubeCoefficientLabels d i b
    ∃ B : (Fin 9 → ℕ) → Op completedHilbert, ∃ K : ℝ, 0 ≤ K ∧
      (∀ n, ‖B n‖ ≤ K) ∧
      ∀ n x y, ⟪x, B n y⟫_ℂ = ∑' m, wickVertexCubeTranslatedForm C (l n) completedSectors
        ħ m cap F (newtonHitQ r x) (newtonHitQ r y) := by
  intro l
  let Q := newtonHitQ r
  let M (j : Fin 3) := (Real.sqrt 2 / Real.sqrt ((2 : ℝ)^d j * (1 / (N : ℝ))))^3
  let K := ∑ m ∈ Finset.range (r-1), relativeEntry_wickShellSeriesCost m cap (M 0) (M 2)
  have hSup (n : Fin 9 → ℕ) (j : Fin 3) (a : Component) :
      ∀ᵐ k ∂volume, ‖C.mode (l n j) k a‖ ≤ M j :=
    ae_of_all _ fun k => wickVertexDyadic_modeSup C (l n j) k a
  have hBlock (m : ℕ) (n : Fin 9 → ℕ) : ∃ T : Op completedHilbert,
      ‖T‖ ≤ relativeEntry_wickShellSeriesCost m cap (M 0) (M 2) ∧
      ∀ x y, ⟪x, T y⟫_ℂ = wickVertexCubeTranslatedForm C (l n) completedSectors ħ m cap F x y :=
    relativeEntry_wickShellSeries_cutBound completedSectors hħ m cap
      (wickVertexCubeColumns C (l n) completedSectors) (wickVertexCubeSlot (l n) 1) F hF
      (C.amplitude (l n 0)) (C.amplitude (l n 2)) (hSup n 0) (hSup n 2)
  choose T hT hPair using hBlock
  let A (n : Fin 9 → ℕ) : Op completedHilbert := ∑ m ∈ Finset.range (r-1), T m n
  let B (n : Fin 9 → ℕ) : Op completedHilbert := Q * A n * Q
  have hK : 0 ≤ K := Finset.sum_nonneg fun m _ => relativeEntry_wickShellSeriesCost_nonneg m cap _ _
  have hQ : ‖Q‖ ≤ 1 := newtonHitQ_le r
  refine ⟨B,K,hK,?_,?_⟩
  · intro n
    calc
      ‖B n‖ ≤ ‖Q * A n‖ * ‖Q‖ := norm_mul_le _ _
      _ ≤ ‖Q * A n‖ := mul_le_of_le_one_right (norm_nonneg _) hQ
      _ ≤ ‖Q‖ * ‖A n‖ := norm_mul_le _ _
      _ ≤ ‖A n‖ := mul_le_of_le_one_left (norm_nonneg _) hQ
      _ ≤ K := (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hT m n)
  · intro n x y
    have hx : Q (Q x) = Q x := DFunLike.congr_fun (newtonHitQ_mul (le_refl r)).1 x
    have hAdj : Q.adjoint = Q := newtonHitQ_adj r
    change ⟪x, Q (A n (Q y))⟫_ℂ = _
    have hMove : ⟪x, Q (A n (Q y))⟫_ℂ = ⟪Q x, A n (Q y)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hAdj]
    rw [hMove, hit_cosine_form_tsum C (l n) ħ r cap F (Q x) (Q y) hx]
    simp only [A,sum_apply,inner_sum,hPair]

end QG.Scalar.Laboratory
