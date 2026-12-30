import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryWeyl
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryLowering
import QG.Scalar.Measurements.NullFaces.Operators.FaceStoneInvariantTests

/-! The native copied Stone generator on the occupation basis. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition

open private occupationCoefficient from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private faceAuxiliaryOccupationBasis_exp from QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryOccupation

variable {H : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

/-- Remove one occupation in the specified slot, with natural subtraction. -/
def faceAuxiliaryPrevious {I : Type*} (a : I → ℕ) (i : I) : I → ℕ :=
  fun j => if j = i then a i - 1 else a j

theorem faceAuxiliaryPrevious_self {I : Type*} (a : I → ℕ) (i : I) :
    faceAuxiliaryPrevious a i i = a i - 1 := by
  unfold faceAuxiliaryPrevious
  split <;> simp_all

theorem faceAuxiliaryPrevious_of_ne {I : Type*} (a : I → ℕ) {i j : I} (h : j ≠ i) :
    faceAuxiliaryPrevious a i j = a j := by
  unfold faceAuxiliaryPrevious
  split <;> simp_all

private theorem faceAuxiliary_factorial_sqrt (n : ℕ) :
    (Real.sqrt (n + 1).factorial : ℂ) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) * (Real.sqrt n.factorial : ℂ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity), Complex.ofReal_mul]

private theorem faceAuxiliary_occupation_succ (c : ℂ) (n : ℕ) :
    (Real.sqrt (n + 1 : ℝ) : ℂ) * occupationCoefficient c (n + 1) = c * occupationCoefficient c n := by
  have hn : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [occupationCoefficient, faceAuxiliary_factorial_sqrt, pow_succ]
  field_simp [hn]

private theorem faceAuxiliary_occupation_deriv (c z : ℂ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => occupationCoefficient ((t : ℂ) * z + c) n)
      (z * (Real.sqrt (n : ℝ) : ℂ) * occupationCoefficient c (n - 1)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  cases n with
  | zero => simpa [occupationCoefficient] using (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  | succ n =>
    have h : HasDerivAt (fun t : ℝ => ((t : ℂ) * z + c) ^ (n + 1) / (Real.sqrt (n + 1).factorial : ℂ))
        (((n : ℂ) + 1) * c ^ n * z / (Real.sqrt (n + 1).factorial : ℂ)) 0 := by
      simpa using ((((ht.mul_const z).add_const c).pow (n + 1)).div_const
        (Real.sqrt (n + 1).factorial : ℂ))
    simp only [occupationCoefficient, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hn : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    have hsq : (Real.sqrt (n + 1 : ℝ) : ℂ) ^ 2 = (n : ℂ) + 1 := by
      norm_cast
      exact Real.sq_sqrt (by positivity)
    have hval : z * (Real.sqrt (n + 1 : ℝ) : ℂ) * (c ^ n / (Real.sqrt n.factorial : ℂ)) =
        ((n : ℂ) + 1) * c ^ n * z / (Real.sqrt (n + 1).factorial : ℂ) := by
      rw [faceAuxiliary_factorial_sqrt, ← hsq]
      field_simp [hn]
    rwa [hval]

private def auxOccupationProduct (c : s → ℂ) (a : s → ℕ) : ℂ :=
  ∏ j, occupationCoefficient (c j) (a j)

private theorem auxOccupationProduct_update (c : s → ℂ) (a : s → ℕ) (i : s) (v : ℂ) :
    auxOccupationProduct (Function.update c i v) a =
      occupationCoefficient v (a i) * ∏ j ∈ Finset.univ.erase i, occupationCoefficient (c j) (a j) := by
  rw [auxOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem auxOccupationProduct_lower (c : s → ℂ) (a : s → ℕ) (i : s) :
    auxOccupationProduct c (faceAuxiliaryPrevious a i) =
      occupationCoefficient (c i) (a i - 1) *
        ∏ j ∈ Finset.univ.erase i, occupationCoefficient (c j) (a j) := by
  rw [auxOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), faceAuxiliaryPrevious_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [faceAuxiliaryPrevious_of_ne a (Finset.ne_of_mem_erase hj)]

private theorem auxOccupationProduct_raise (c : s → ℂ) (a : s → ℕ) (i : s) :
    (Real.sqrt (a i + 1 : ℝ) : ℂ) * auxOccupationProduct c (a + faceAuxiliaryStep i) =
      c i * auxOccupationProduct c a := by
  have h : a + faceAuxiliaryStep i = Function.update a i (a i + 1) := by
    funext j
    by_cases hj : j = i <;> simp [faceAuxiliaryStep, hj]
  rw [h, auxOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    ← mul_assoc, faceAuxiliary_occupation_succ, mul_assoc]
  congr 1
  rw [auxOccupationProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem auxOccupationProduct_deriv (c : s → ℂ) (a : s → ℕ) (i : s) (z : ℂ) :
    HasDerivAt (fun t : ℝ => auxOccupationProduct (Function.update c i ((t : ℂ) * z + c i)) a)
      (z * (Real.sqrt (a i : ℝ) : ℂ) * auxOccupationProduct c (faceAuxiliaryPrevious a i)) 0 := by
  simp_rw [auxOccupationProduct_update, auxOccupationProduct_lower, ← mul_assoc]
  exact (faceAuxiliary_occupation_deriv (c i) z (a i)).mul_const _

private theorem auxOccupationProduct_conj (c : s → ℂ) (a : s → ℕ) :
    conj (auxOccupationProduct c a) = auxOccupationProduct (fun j => conj (c j)) a := by
  simp only [auxOccupationProduct, occupationCoefficient, map_prod, map_div₀, map_pow,
    Complex.conj_ofReal]

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

private theorem faceAuxiliary_exp_basis (c : s → ℂ) (a : s → ℕ) :
    ⟪faceSelectedExp F u s c, (faceAuxiliaryOccupationBasis F hu hOrtho) a⟫_ℂ =
      auxOccupationProduct (fun j => conj (c j)) a := by
  rw [← inner_conj_symm, ← (faceAuxiliaryOccupationBasis F hu hOrtho).repr_apply_apply,
    faceAuxiliaryOccupationBasis_exp]
  exact auxOccupationProduct_conj c a

set_option maxHeartbeats 600000 in
/-- The native graph is the sum of the raising and lowering columns on
each selected occupation vector, with the Stone convention `exp(itA)`. -/
theorem faceAuxiliarySpectrum_basis_graph (i : s) (z : ℂ) (a : s → ℕ) :
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    Graph (faceAuxiliarySpectrum F hu i z).operator (b a)
      ((-Complex.I) • ((z * (Real.sqrt (a i + 1 : ℝ) : ℂ)) • b (a + faceAuxiliaryStep i) -
        (conj z * (Real.sqrt (a i : ℝ) : ℂ)) • b (faceAuxiliaryPrevious a i))) := by
  intro b
  let U := faceAuxiliaryWeyl F hu i z
  apply faceStone_graph_of_invariant_tests (faceAuxiliarySpectrum F hu i z)
    (faceAuxiliarySpectrum_stone F hu i z) (faceAuxiliaryWeyl_group F hu i z)
    (faceAuxiliaryWeyl_continuous F hu i z) (faceSelectedExp F u s) (faceSelectedExp_total F u s)
  · intro t c
    exact ⟨_, _, faceAuxiliaryWeyl_exp F hu i z hOrtho t c⟩
  intro c
  have hs (t : ℝ) : ⟪faceSelectedExp F u s c, U t (b a)⟫_ℂ =
      Complex.exp (-(t : ℂ) ^ 2 * (z * conj z) / 2 + (t : ℂ) * z * conj (c i)) *
      auxOccupationProduct (Function.update (fun j => conj (c j)) i
        ((t : ℂ) * (-conj z) + conj (c i))) a := by
    have hz : U 0 (faceSelectedExp F u s c) = faceSelectedExp F u s c := by
      change faceAuxiliaryWeyl F hu i z 0 (faceSelectedExp F u s c) = _
      rw [(faceAuxiliarySpectrum_stone F hu i z).1]
      change (faceAuxiliarySpectrum F hu i z).bounded (wave 0) _ = _
      rw [waveZero, boundedOne]
    have he : ⟪faceSelectedExp F u s c, U t (b a)⟫_ℂ = ⟪U (-t) (faceSelectedExp F u s c), b a⟫_ℂ := by
      have hGroup (r q : ℝ) (x : (faceSelectedFock F u s).E) :
          U r (U q x) = U (r + q) x := faceAuxiliaryWeyl_group F hu i z r q x
      rw [← (U t).inner_map_map (U (-t) (faceSelectedExp F u s c)) (b a), hGroup, add_neg_cancel, hz]
    rw [he]
    change ⟪faceAuxiliaryWeyl F hu i z (-t) (faceSelectedExp F u s c), b a⟫_ℂ = _
    rw [faceAuxiliaryWeyl_exp F hu i z hOrtho, inner_smul_left, faceAuxiliary_exp_basis]
    have hUpd : (fun j => conj ((Function.update c i ((↑(-t) : ℂ) * z + c i)) j)) =
        Function.update (fun j => conj (c j)) i ((t : ℂ) * (-conj z) + conj (c i)) := by
      funext j
      by_cases hj : j = i <;> simp [hj, mul_neg, neg_mul]
    rw [hUpd, ← Complex.exp_conj]
    congr 2
    push_cast
    simp only [map_sub, map_div₀, map_mul, map_pow, map_neg, Complex.conj_ofReal,
      Complex.conj_conj, map_ofNat]
    ring
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hPhase := ((((ht.neg.pow 2).neg.mul_const (z * conj z)).div_const 2).add
      ((ht.mul_const z).mul_const (conj (c i)))).cexp
  have hPhase' : HasDerivAt (fun t : ℝ =>
      Complex.exp (-(t : ℂ) ^ 2 * (z * conj z) / 2 + (t : ℂ) * z * conj (c i)))
      (z * conj (c i)) 0 := by
    simpa [neg_sq] using hPhase
  rw [show (fun t => ⟪faceSelectedExp F u s c, U t (b a)⟫_ℂ) = _ from funext hs]
  have hDeriv := hPhase'.mul (auxOccupationProduct_deriv (fun j => conj (c j)) a i (-conj z))
  convert hDeriv using 1
  dsimp only [b]
  simp only [inner_smul_right, inner_sub_right, ← smul_assoc, smul_eq_mul, mul_neg,
    Complex.ofReal_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_mul, zero_div, zero_add, Complex.exp_zero,
    one_mul, Function.update_eq_self, neg_mul]
  rw [faceAuxiliary_exp_basis F hu hOrtho c (a + faceAuxiliaryStep i),
    faceAuxiliary_exp_basis F hu hOrtho c (faceAuxiliaryPrevious a i),
    mul_assoc z, auxOccupationProduct_raise]
  rw [show Complex.I * Complex.I = -1 by simpa only [pow_two] using Complex.I_sq]
  ring

end QG.Scalar.Laboratory
