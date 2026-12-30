import QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph
import QG.Scalar.Laboratory.Resets.JoinedNumberGraph
import QG.Scalar.Laboratory.Resets.JoinedHermiteColumns

/-! Spectator-independent transport of the first number graph. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Witness Spectral
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private cCore cWeight num numberGraph_core_transfer from QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph

variable {n m : ℕ}

private theorem occupation_firstGraph (d : Occupation m) :
    Graph (num m) (cBasis m d) ((powerWeight 1 d : ℂ) • cBasis m d) := by
  have h := numberOp_poly one_pos (coordinateId m) 1 (unitPoly one_pos (coordinateId m) d)
  rwa [weight_unitPoly, map_smul, ← occupationBasis_apply] at h

variable (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
variable (hBasis : ∀ a d, J.pair (cBasis n a) (cBasis m d) =
    cBasis (n + m) (joinOccupation a d))

include hBasis in
private theorem firstGraph_pair_occupation {x w : (oscillatorSpace n).E}
    (h : Graph (num n) x w) (d : Occupation m) :
    Graph (num (n + m)) (J.pair x (cBasis m d))
      (J.pair (w + ((level d : ℕ) : ℂ) • x) (cBasis m d)) := by
  have hG := joinedNumberGraph_pair J hBasis h (occupation_firstGraph d)
  let T := pairWith J (cBasis m d)
  let S := pairWith (Records.swapLegs J) x
  have he : ((powerWeight 1 d : ℂ) • cBasis m d - cBasis m d) =
      ((level d : ℕ) : ℂ) • cBasis m d := by
    rw [powerWeight, pow_one, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul,
      add_sub_cancel_left, Complex.ofReal_natCast]
  rw [he] at hG
  have hS := S.map_smul ((level d : ℕ) : ℂ) (cBasis m d)
  have hT := T.map_smul ((level d : ℕ) : ℂ) x
  have hA := T.map_add w (((level d : ℕ) : ℂ) • x)
  change J.pair x (((level d : ℕ) : ℂ) • cBasis m d) =
    ((level d : ℕ) : ℂ) • J.pair x (cBasis m d) at hS
  change J.pair (((level d : ℕ) : ℂ) • x) (cBasis m d) =
    ((level d : ℕ) : ℂ) • J.pair x (cBasis m d) at hT
  change J.pair (w + ((level d : ℕ) : ℂ) • x) (cBasis m d) =
    J.pair w (cBasis m d) + J.pair (((level d : ℕ) : ℂ) • x) (cBasis m d) at hA
  rw [hA, hT, ← hS]
  exact hG

private theorem firstGraph_sum {k : Type*} [Fintype k]
    (x w : k → (oscillatorSpace n).E) (h : ∀ i, Graph (num n) (x i) (w i)) :
    Graph (num n) (∑ i, x i) (∑ i, w i) := by
  apply (numberOp_graph one_pos (coordinateId n) 1 _ _).mpr
  intro a
  simp only [HilbertBasis.repr_apply_apply, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [HilbertBasis.repr_apply_apply] using
    (numberOp_graph one_pos (coordinateId n) 1 _ _).mp (h i) a

private theorem normSq_columns {k : Type*} [Fintype k]
    (u : k → (oscillatorSpace n).E) (v : k → (oscillatorSpace m).E) (hv : Orthonormal ℂ v) :
    ‖∑ j, J.pair (u j) (v j)‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
  classical
  have hh : ⟪∑ j, J.pair (u j) (v j), ∑ j, J.pair (u j) (v j)⟫_ℂ =
      ∑ j, ⟪u j, u j⟫_ℂ := by
    simp only [sum_inner, inner_sum, J.inner, orthonormal_iff_ite.mp hv, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hh]
  change (∑ j, ⟪u j, u j⟫_ℂ).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (u j)).symm

private theorem shifted_number_norms (p : CorePoly n) (k : ℕ) :
    ‖cCore n (cWeight n p)‖ ≤ ‖cCore n (cWeight n p) + (k : ℂ) • cCore n p‖ ∧
      ‖(k : ℂ) • cCore n p‖ ≤ ‖cCore n (cWeight n p) + (k : ℂ) • cCore n p‖ := by
  let a : Occupation n → ℝ := powerWeight 1
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have he : cCore n (weight one_pos (coordinateId n) (fun d => a d + (k : ℝ)) p) =
      cCore n (cWeight n p) + (k : ℂ) • cCore n p := by
    simpa only [Complex.ofReal_natCast, a] using weight_shift one_pos (coordinateId n) a (k : ℝ) p
  rw [← he]
  constructor
  · exact weight_norm_le one_pos (coordinateId n) (fun d => by
      rw [abs_of_nonneg (powerWeight_pos 1 d).le]
      exact le_add_of_nonneg_right hk) p
  · have hle := weight_norm_scaled_le one_pos (coordinateId n) (s := (k : ℝ)) (t := 1)
      (a := fun _ => 1) (b := fun d => a d + (k : ℝ)) zero_le_one (fun d => by
        simp only [mul_one, abs_of_nonneg hk, one_mul]
        exact le_add_of_nonneg_left (powerWeight_pos 1 d).le) p
    simpa only [weight_one, Module.End.one_apply, abs_of_nonneg hk, norm_smul,
      ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg hk, one_mul] using hle

include hBasis in
/-- A maximal first-number graph bound on the fixed head extends to every
appended coordinate space with one extra unit in the norm constant.
Both amplifying unitary and split are the actual ones on the pair. -/
theorem resetAmplified_firstNumberGraph
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (V : Unitary (oscillatorSpace (n + m)) (oscillatorSpace (n + m)))
    (hPair : ∀ u v, V (J.pair u v) = J.pair (U u) v)
    {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (U x) y ∧ ‖y‖ ≤ A * ‖w‖) :
    ∀ {x w}, Graph (num (n + m)) x w →
      ∃ y, Graph (num (n + m)) (V x) y ∧ ‖y‖ ≤ (A + 1) * ‖w‖ := by
  apply numberGraph_core_transfer V
  intro p
  obtain ⟨s, q, hq, -⟩ := joinedHermite_columns J hBasis p
  let v (j : s) := cBasis m j
  let x (j : s) := cCore n (q j)
  let w (j : s) := cCore n (cWeight n (q j))
  let k (j : s) : ℂ := ((level j.1 : ℕ) : ℂ)
  let a (j : s) := w j + k j • x j
  have hx : cCore (n + m) p = ∑ j : s, J.pair (x j) (v j) := hq
  have hv : Orthonormal ℂ v := (cBasis m).orthonormal.comp Subtype.val Subtype.val_injective
  have hG (j : s) : Graph (num n) (x j) (w j) := numberOp_poly one_pos (coordinateId n) 1 (q j)
  choose y hy hyNorm using fun j => hU (hG j)
  let z (j : s) := y j + k j • U (x j)
  have hw : cCore (n + m) (cWeight (n + m) p) = ∑ j : s, J.pair (a j) (v j) := by
    apply graphUnique (numberOp_poly one_pos (coordinateId (n + m)) 1 p)
    rw [hx]
    exact firstGraph_sum _ _ (fun j => firstGraph_pair_occupation J hBasis (hG j) j.1)
  refine ⟨∑ j : s, J.pair (z j) (v j), ?_, ?_⟩
  · rw [hx, map_sum]
    simp only [hPair]
    exact firstGraph_sum _ _ (fun j => firstGraph_pair_occupation J hBasis (hy j) j.1)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
  rw [hw, mul_pow, normSq_columns J z v hv, normSq_columns J a v hv, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  obtain ⟨h₁, h₂⟩ := shifted_number_norms (q j) (level j.1)
  have htail : ‖k j • U (x j)‖ = ‖k j • x j‖ := by rw [← map_smul, U.norm_map]
  calc
    _ ≤ ‖y j‖ + ‖k j • U (x j)‖ := norm_add_le _ _
    _ ≤ A * ‖a j‖ + ‖a j‖ := add_le_add
      ((hyNorm j).trans (mul_le_mul_of_nonneg_left h₁ hA)) (htail.le.trans h₂)
    _ = _ := by ring

/-- The first `1+N` graph constant is chosen on the fixed head before any
field or memory spectators are appended. -/
theorem resetFixedHead_firstNumberGraph {T : ResetSchwartzOp n}
    (hT : ResetSchwartzPreservesLadders T) (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (hU : ∀ f, (T f).toLp 2 MeasureTheory.volume = U (f.toLp 2 MeasureTheory.volume)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (m : ℕ)
      (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
      (_ : J.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n + m))
      (_ : ∀ (q p : Coord n) (r s : Coord m),
        J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
          J.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 r s)) =
            unitaryOp (H := oscillatorSpace (n + m))
              (weylCoord 1 (joinCoord q r) (joinCoord p s)))
      (V : Unitary (oscillatorSpace (n + m)) (oscillatorSpace (n + m)))
      (_ : ∀ u v, V (J.pair u v) = J.pair (U u) v)
      {x w}, Graph (numberOp one_pos (coordinateId (n + m)) 1) x w →
        ∃ y, Graph (numberOp one_pos (coordinateId (n + m)) 1) (V x) y ∧ ‖y‖ ≤ A * ‖w‖ := by
  obtain ⟨C, hC, hHead⟩ := resetHead_firstNumberGraph hT U hU
  exact ⟨C + 1, by linarith, fun m J hV hW V hPair _ _ hw =>
    resetAmplified_firstNumberGraph J (joinedHermite_pair J hV hW) U V hPair (by linarith) hHead hw⟩

end QG.Scalar.Laboratory
