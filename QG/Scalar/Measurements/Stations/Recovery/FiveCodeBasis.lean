import QG.Scalar.Measurements.Stations.Recovery.PauliCoordinates

/-! The two parity columns of the common positive stabilizer space. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

def fiveParity (i : Shares.String 5) : Bit :=
  ⟨(∑ a : Fin 5, (i a).val) % 2, Nat.mod_lt _ (by decide)⟩

/-- The graph sign of the cycle on the five bit positions. -/
def fiveSign (i : Shares.String 5) : ℤ :=
  if (∑ a : Fin 5, (i a).val * (i (a+1)).val) % 2 = 0 then 1 else -1

def fiveCoefficient (b : Bit) (i : Shares.String 5) : ℤ :=
  if fiveParity i = b then fiveSign i else 0

private def fiveFlip (a : Fin 4) (i : Shares.String 5) : Shares.String 5 :=
  pauliColumnWord (stabilizers a) i

private def fiveStabilizerSign (a : Fin 4) (i : Shares.String 5) : ℤ :=
  ∏ j : Fin 5, if stabilizers a j = 2 ∧ i j = 1 then -1 else 1

private theorem stabilizer_phase_int (a : Fin 4) (i : Shares.String 5) :
    pauliWordPhase (stabilizers a) i = (fiveStabilizerSign a i : ℂ) := by
  simp only [pauliWordPhase, fiveStabilizerSign, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro j _
  have h : ∀ p : Fin 4, p ≠ 3 → ∀ u : Bit,
      pauliRowPhase p u = ((if p = 2 ∧ u = 1 then -1 else 1 : ℤ) : ℂ) := by
    intro p hp u
    fin_cases p <;> fin_cases u <;> first | contradiction | norm_num [pauliRowPhase, pauliColumn, pauli]
  exact h (stabilizers a j) (by fin_cases a <;> fin_cases j <;> decide) (i j)

private theorem five_coeff_fixed : ∀ (a : Fin 4) (b : Bit) (i : Shares.String 5),
    fiveStabilizerSign a i * fiveCoefficient b (fiveFlip a i) = fiveCoefficient b i := by
  decide +kernel

private theorem five_sign_transport : ∀ (a : Fin 4) (i : Shares.String 5),
    fiveSign (fiveFlip a i) = fiveSign i * fiveStabilizerSign a i := by
  decide +kernel

private theorem five_coeff_gram : ∀ b d : Bit,
    (∑ i : Shares.String 5, fiveCoefficient b i * fiveCoefficient d i) =
      if b = d then 16 else 0 := by
  decide +kernel

private theorem five_sign_squared (i : Shares.String 5) : (fiveSign i : ℂ)^2 = 1 := by
  unfold fiveSign
  split <;> norm_num

def fiveCodeword (b : Bit) : (Register (Shares.String 5)).E :=
  WithLp.toLp 2 fun i => (fiveCoefficient b i : ℂ)/4

theorem fiveCodeword_apply (b : Bit) (i : Shares.String 5) :
    fiveCodeword b i = (fiveCoefficient b i : ℂ)/4 := rfl

theorem fiveCodeword_fixed (a : Fin 4) (b : Bit) :
    operator (stabilizers a) (fiveCodeword b) = fiveCodeword b := by
  ext i
  change operator (stabilizers a) (fiveCodeword b) i = fiveCodeword b i
  rw [pauli_operator_apply, stabilizer_phase_int, fiveCodeword_apply, fiveCodeword_apply,
    ← mul_div_assoc, ← Int.cast_mul]
  exact congrArg (fun z : ℤ => (z : ℂ)/4) (five_coeff_fixed a b i)

private theorem fiveCodeword_orthonormal : Orthonormal ℂ fiveCodeword := by
  classical
  rw [orthonormal_iff_ite]
  intro b d
  have hGram : (∑ i : Shares.String 5, (fiveCoefficient b i : ℂ)*(fiveCoefficient d i : ℂ)) =
      if b = d then 16 else 0 := by
    exact_mod_cast five_coeff_gram b d
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  calc
    _ = (∑ i : Shares.String 5, (fiveCoefficient b i : ℂ)*(fiveCoefficient d i : ℂ))/16 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      change ((fiveCoefficient d i : ℂ)/4) * (starRingEnd ℂ) ((fiveCoefficient b i : ℂ)/4) = _
      rw [map_div₀, map_ofNat, starRingEnd_apply, star_intCast]
      ring
    _ = _ := by rw [hGram]; split <;> norm_num

/-- The isometry with the even and odd parity columns. -/
def fiveEncoder : Encoder := by
  let basis := EuclideanSpace.basisFun Bit ℂ
  let T := basis.toBasis.constr ℂ fiveCodeword
  have hT : T ∘ (basis.toBasis : Bit → Qubit.E) = fiveCodeword := by
    funext b
    exact basis.toBasis.constr_basis ℂ fiveCodeword b
  exact T.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal (hT.symm ▸ fiveCodeword_orthonormal)

theorem fiveEncoder_ket (b : Bit) : fiveEncoder (ket b) = fiveCodeword b :=
  (EuclideanSpace.basisFun Bit ℂ).toBasis.constr_basis ℂ fiveCodeword b

theorem fiveEncoder_sum (u : Qubit.E) : fiveEncoder u = ∑ b : Bit, u b • fiveCodeword b := by
  have hBasis : (∑ b : Bit, u b • ket b) = u := by
    simpa only [ket, EuclideanSpace.basisFun_inner] using (EuclideanSpace.basisFun Bit ℂ).sum_repr' u
  calc
    fiveEncoder u = fiveEncoder (∑ b : Bit, u b • ket b) := congrArg fiveEncoder hBasis.symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul, fiveEncoder_ket]

private theorem fiveEncoder_apply (u : Qubit.E) (i : Shares.String 5) :
    fiveEncoder u i = ∑ b : Bit, u b * ((fiveCoefficient b i : ℂ)/4) := by
  rw [← register_ket_inner i, fiveEncoder_sum]
  simp only [inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun b _ => by rw [register_ket_inner, fiveCodeword_apply]

private def fiveSeed (b : Bit) : Shares.String 5 := fun _ => b

private def fiveStep (a : Fin 4) (run : Bool) (i : Shares.String 5) : Shares.String 5 :=
  if run then fiveFlip a i else i

/-- The four binary flip masks span the even-parity words. The formulas
for the four switches solve the flip equations in coordinates 0, 1, 2
and 4. The remaining coordinate follows from parity. -/
private def fiveWalk (i : Shares.String 5) : Shares.String 5 :=
  let d (j : Fin 5) := decide (i j ≠ fiveParity i)
  fiveStep 3 (Bool.xor (d 1) (d 4)) <|
    fiveStep 2 (d 2) <| fiveStep 1 (d 4) <|
      fiveStep 0 (Bool.xor (d 0) (d 2)) (fiveSeed (fiveParity i))

private theorem fiveWalk_reaches : ∀ i : Shares.String 5, fiveWalk i = i := by
  decide +kernel

private theorem fiveFixed_twist (v : (Register (Shares.String 5)).E)
    (hv : ∀ a, operator (stabilizers a) v = v) (i : Shares.String 5) :
    (fiveSign i : ℂ) * v i = (fiveSign (fiveSeed (fiveParity i)) : ℂ) * v (fiveSeed (fiveParity i)) := by
  let f (j : Shares.String 5) := (fiveSign j : ℂ) * v j
  have hFlip (a : Fin 4) (j : Shares.String 5) : f (fiveFlip a j) = f j := by
    have h := congrArg (fun z : (Register (Shares.String 5)).E => z j) (hv a)
    change operator (stabilizers a) v j = v j at h
    rw [pauli_operator_apply, stabilizer_phase_int] at h
    dsimp only [f]
    rw [five_sign_transport, Int.cast_mul, mul_assoc]
    exact congrArg ((fiveSign j : ℂ) * ·) h
  have hStep (a : Fin 4) (run : Bool) (j : Shares.String 5) : f (fiveStep a run j) = f j := by
    cases run
    · rfl
    · exact hFlip a j
  change f i = f (fiveSeed (fiveParity i))
  calc
    f i = f (fiveWalk i) := congrArg f (fiveWalk_reaches i).symm
    _ = _ := by simp only [fiveWalk, hStep]

/-- Exact common positive eigenspace, including surjectivity onto it. -/
theorem fiveEncoder_range (v : (Register (Shares.String 5)).E) :
    v ∈ Set.range fiveEncoder ↔ ∀ a, operator (stabilizers a) v = v := by
  constructor
  · rintro ⟨u, rfl⟩ a
    rw [fiveEncoder_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, fiveCodeword_fixed]
  · intro hv
    let u : Qubit.E := WithLp.toLp 2 fun b => 4*((fiveSign (fiveSeed b) : ℂ)*v (fiveSeed b))
    refine ⟨u, ?_⟩
    ext i
    change fiveEncoder u i = v i
    rw [fiveEncoder_apply, Finset.sum_eq_single (fiveParity i)]
    · change 4*((fiveSign (fiveSeed (fiveParity i)) : ℂ)*v (fiveSeed (fiveParity i))) *
        ((fiveCoefficient (fiveParity i) i : ℂ)/4) = v i
      rw [← fiveFixed_twist v hv i]
      rw [fiveCoefficient, ite_eq_left (rfl : fiveParity i = fiveParity i)]
      calc
        _ = (fiveSign i : ℂ)^2 * v i := by ring
        _ = _ := by rw [five_sign_squared, one_mul]
    · intro b _ hb
      simp [fiveCoefficient, Ne.symm hb]
    · simp

end QG.Scalar.Measurements.Stations
