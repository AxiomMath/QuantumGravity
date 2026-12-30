import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLetter
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitShift

/-! The selected occupation commutator of one symmetric shell on finite-count cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private hit_adj_mul from QG.Scalar.Laboratory.Newton.Probes.NewtonHitAdjoint

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {V : Set Space3} (A : ℕ → Op completedHilbert)
    (symm : ∀ n m (u v : completedHilbert.E), finiteCount (base c) n u → finiteCount (base c) m v →
      ⟪A n u,v⟫_ℂ = ⟪u,A m v⟫_ℂ)
    (raises : ∀ n v, finiteCount (base c) n v → finiteCount (base c) (n+1) (A n v))

include symm raises in
private theorem contact_agree {n m : ℕ} (hnm : n ≤ m) {u : completedHilbert.E}
    (hu : finiteCount (base c) n u) : A m u = A n u := by
  have hmu := finiteCount_mono hnm hu
  have hLeft := raises m u hmu
  have hRight := finiteCount_mono (Nat.succ_le_succ hnm) (raises n u hu)
  let d := A m u - A n u
  have hd : finiteCount (base c) (m+1) d := by
    change newtonHitQ (m+1) (A m u - A n u) = A m u - A n u
    rw [map_sub, show newtonHitQ (m+1) (A m u) = A m u from hLeft,
      show newtonHitQ (m+1) (A n u) = A n u from hRight]
  have h := (symm m (m+1) u d hmu hd).trans (symm n (m+1) u d hu hd).symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪A m u - A n u,d⟫_ℂ = 0
  rw [inner_sub_left, h, sub_self]

private def contactCompression (m : ℕ) : Op completedHilbert :=
  newtonHitQ m * A m * newtonHitQ m

include symm in
private theorem contact_compression_adj (m : ℕ) :
    (contactCompression A m).adjoint = contactCompression A m := by
  apply LinearMap.IsSymmetric.clm_adjoint_eq
  intro u v
  let Q := newtonHitQ m
  change ⟪Q (A m (Q u)),v⟫_ℂ = ⟪u,Q (A m (Q v))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right Q (A m (Q u)) v,
    ← ContinuousLinearMap.adjoint_inner_left Q (A m (Q v)) u, newtonHitQ_adj]
  exact symm m m (Q u) (Q v) (newtonHitQ_count c m u) (newtonHitQ_count c m v)

include symm raises in
private theorem contact_compression_right {n m : ℕ} (hnm : n < m) :
    contactCompression A m * newtonHitQ n = A n * newtonHitQ n := by
  unfold contactCompression
  rw [mul_assoc _ (newtonHitQ m), (newtonHitQ_mul hnm.le).2]
  apply ContinuousLinearMap.ext
  intro u
  have hu := newtonHitQ_count c n u
  change newtonHitQ m (A m (newtonHitQ n u)) = A n (newtonHitQ n u)
  rw [contact_agree A symm raises hnm.le hu]
  exact finiteCount_mono hnm (raises n _ hu)

private def contactBracket (n : ℕ) (X : Op completedHilbert) : Op completedHilbert :=
  let K := contactCompression A (n+1)
  newtonHitQ n * (K * X - X * K) * newtonHitQ n

include symm raises in
private theorem contact_bracket_eq {n m : ℕ} (hnm : n < m) (X : Op completedHilbert) :
    contactBracket A n X =
      newtonHitQ n * (contactCompression A m * X - X * contactCompression A m) * newtonHitQ n := by
  have hRight := (contact_compression_right A symm raises (Nat.lt_succ_self n)).trans
    (contact_compression_right A symm raises hnm).symm
  have hLeft : newtonHitQ n * contactCompression A (n+1) =
      newtonHitQ n * contactCompression A m := by
    simpa only [hit_adj_mul, newtonHitQ_adj, contact_compression_adj A symm] using
      congrArg ContinuousLinearMap.adjoint hRight
  simp only [contactBracket, mul_sub, sub_mul]
  rw [← mul_assoc (newtonHitQ n) (contactCompression A (n+1)) X, hLeft,
    mul_assoc (newtonHitQ n) (X * contactCompression A (n+1)) (newtonHitQ n),
    mul_assoc X (contactCompression A (n+1)) (newtonHitQ n), hRight]
  simp only [mul_assoc]

private theorem contact_bracket_square (n : ℕ) (X : Op completedHilbert) :
    contactBracket A n (newtonHitQ (n+1) * X * newtonHitQ (n+1)) = contactBracket A n X := by
  let Q := newtonHitQ n
  let P := newtonHitQ (n+1)
  let K := contactCompression A (n+1)
  have ⟨hQP,hPQ⟩ : Q * P = Q ∧ P * Q = Q := newtonHitQ_mul (Nat.le_succ n)
  have hPP : P * P = P := (newtonHitQ_mul (le_refl (n+1))).1
  have hKP : K * P = K := by
    change (P * A (n+1) * P) * P = P * A (n+1) * P
    rw [mul_assoc, hPP]
  have hPK : P * K = K := by
    change P * (P * A (n+1) * P) = P * A (n+1) * P
    simp only [← mul_assoc, hPP]
  change Q * (K * (P * X * P) - P * X * P * K) * Q = Q * (K * X - X * K) * Q
  simp only [mul_sub, sub_mul]
  congr 1
  · rw [← mul_assoc K (P * X) P, ← mul_assoc K P X, hKP,
      ← mul_assoc Q (K * X) P, mul_assoc (Q * (K * X)) P Q, hPQ]
  · rw [mul_assoc (P * X) P K, hPK, mul_assoc P X K, ← mul_assoc Q P (X * K), hQP]

include symm in
private theorem contact_bracket_adjoint (n : ℕ) (X : Op completedHilbert) :
    contactBracket A n X.adjoint = -(contactBracket A n X).adjoint := by
  simp only [contactBracket, map_sub, hit_adj_mul, newtonHitQ_adj,
    contact_compression_adj A symm, neg_sub, mul_sub, sub_mul, mul_assoc]

include symm raises in
private theorem contact_bracket_leibniz {n k : ℕ} (h : n ≤ k) (X Y : Op completedHilbert)
    (hX : newtonHitQ n * X * newtonHitQ k = newtonHitQ n * X)
    (hY : newtonHitQ k * (Y * newtonHitQ n) = Y * newtonHitQ n) :
    contactBracket A n (X * Y) =
      newtonHitQ n * contactBracket A k X * (Y * newtonHitQ n) +
      newtonHitQ n * X * (contactBracket A k Y * newtonHitQ n) := by
  have hK := Nat.lt_succ_self k
  let K := contactCompression A (k+1)
  have expand : K * (X * Y) - X * Y * K = (K * X - X * K) * Y + X * (K * Y - Y * K) := by
    rw [sub_mul,mul_sub]
    simp only [mul_assoc]
    abel
  rw [contact_bracket_eq A symm raises (h.trans_lt hK), contact_bracket_eq A symm raises hK,
    contact_bracket_eq A symm raises hK, expand]
  let P := newtonHitQ k
  let Q := newtonHitQ n
  let C := K * X - X * K
  let D := K * Y - Y * K
  change Q * (C * Y + X * D) * Q =
    Q * (P * C * P) * (Y * Q) + Q * X * (P * D * P * Q)
  have ⟨hQP,hPQ⟩ : Q * P = Q ∧ P * Q = Q := newtonHitQ_mul h
  rw [← mul_assoc Q (P * C),← mul_assoc Q P C,hQP,mul_assoc _ P (Y * Q),hY,
    mul_assoc _ P Q,hPQ,← mul_assoc (Q * X),← mul_assoc (Q * X) P,hX,mul_add,add_mul]
  simp only [mul_assoc,Q]

variable (hContact : ∀ n, NewtonHitContact V n (newtonHitSpace V n) (contactCompression A (n+1)))

include hContact in
private theorem contact_bracket_lower (n : ℕ) {f : Amp} (hf : Amplitude f)
    (hV : ∀ᵐ p ∂volume, p ∉ V → f p = 0) :
    ∀ᶠ m in atTop, contactBracket A n (newtonHitLower m hf) ∈ newtonHitSpace V n := by
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  have hEq : contactBracket A n (newtonHitLower m hf) =
      contactBracket A n (newtonHitLower (n+1) hf) := by
    rw [← contact_bracket_square A n (newtonHitLower m hf),
      ← contact_bracket_square A n (newtonHitLower (n+1) hf)]
    rw [mul_assoc,mul_assoc (newtonHitQ (n+1)) (newtonHitLower (n+1) hf),
      newtonHitLower_right hm,newtonHitLower_right le_rfl]
  have hSign : contactBracket A n (newtonHitLower (n+1) hf) =
      -newtonHitLetter n hf (contactCompression A (n+1)) := by
    simp only [contactBracket, newtonHitLetter, mul_sub, sub_mul, neg_sub]
  rw [hEq, hSign]
  exact (newtonHitSpace V n).neg_mem (hContact n hf hV)

include symm raises hContact in
private theorem contact_bracket_polynomial {P : ℕ → Op completedHilbert}
    (hP : P ∈ newtonHitAlgebra V) :
    ∀ n, ∀ᶠ m in atTop, contactBracket A n (P m) ∈ newtonHitSpace V n := by
  unfold newtonHitAlgebra at hP
  induction hP using Algebra.adjoin_induction with
  | mem P hP =>
    obtain ⟨_,hf,hV,rfl|rfl⟩ := hP
    · exact fun n => contact_bracket_lower A hContact n hf hV
    intro n
    filter_upwards [contact_bracket_lower A hContact n hf hV] with m hm
    rw [contact_bracket_adjoint A symm]
    exact (newtonHitSpace V n).neg_mem (newtonHitSpace_adjoint hm)
  | algebraMap z =>
    intro n
    refine Eventually.of_forall fun m => ?_
    rw [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply]
    simp only [contactBracket, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self, mul_zero, zero_mul]
    exact (newtonHitSpace V n).zero_mem
  | add X Y _ _ hX hY =>
    intro n
    filter_upwards [hX n,hY n] with m hx hy
    have he : contactBracket A n (X m + Y m) =
        contactBracket A n (X m) + contactBracket A n (Y m) := by
      simp only [contactBracket, mul_add, add_mul, mul_sub, sub_mul]
      abel
    rw [Pi.add_apply, he]
    exact (newtonHitSpace V n).add_mem hx hy
  | mul X Y hX hY hx hy =>
    intro n
    obtain ⟨k,hk,sx,sy,px,py⟩ :=
      ((eventually_ge_atTop n).and ((newtonHitAlgebra_sides hX n).and
        ((newtonHitAlgebra_sides hY n).and ((newtonHitAlgebra_products hX n).and
          (newtonHitAlgebra_products hY n))))).exists
    filter_upwards [hx k,hy k,sx,sy,px,py] with m h₁ h₂ x y p q
    rw [Pi.mul_apply, contact_bracket_leibniz A symm raises hk _ _ x.2 y.1]
    exact (newtonHitSpace V n).add_mem (q _ h₁).2 (p _ h₂).1

include symm raises in
private theorem contact_bracket_selected_eq {k : ℕ} {R : Op completedHilbert}
    (hR : NewtonHitSelected V k R) (n : ℕ) :
    contactBracket A n R = newtonHitQ n * (A n * R - R * A n) * newtonHitQ n := by
  have hRight := contact_compression_right A symm raises (Nat.lt_succ_self n)
  have hLeft : contactCompression A (n+1) * (R * newtonHitQ n) = A n * (R * newtonHitQ n) := by
    rw [(hR.count n).eq, ← mul_assoc, hRight, mul_assoc]
  simp only [contactBracket, mul_sub, sub_mul, mul_assoc, hLeft, hRight]

include symm raises in
/-- Testing one symmetric shell against a selected occupation tail gives a
finite-mode approximable count square. The commutator lowers count by at most one. -/
theorem broad_occupation_contact
    (contact : ∀ n, NewtonHitContact V n (newtonHitSpace V n)
      (newtonHitQ (n+1) * A (n+1) * newtonHitQ (n+1)))
    {k : ℕ} {R : Op completedHilbert}
    (hR : NewtonHitSelected V (k+1) R) (n : ℕ) :
    let T := newtonHitQ n * (A n * R - R * A n) * newtonHitQ n
    T ∈ newtonHitSpace V n ∧ newtonHitQ k * T = 0 := by
  intro T
  have hT : contactBracket A n R = T := contact_bracket_selected_eq A symm raises hR n
  rw [← hT]
  constructor
  · obtain ⟨P,hP,hSquare⟩ := hR.forms (n+1)
    obtain ⟨m,hm,hContact⟩ :=
      (hSquare.and (contact_bracket_polynomial A symm raises contact hP n)).exists
    have hRcut : newtonHitQ (n+1) * R * newtonHitQ (n+1) = R * newtonHitQ (n+1) := by
      rw [← (hR.count (n+1)).eq, mul_assoc, (newtonHitQ_mul le_rfl).1]
    rw [← hRcut] at hm
    rw [← contact_bracket_square A n R, ← hm, contact_bracket_square]
    exact hContact
  · have hKill : R * newtonHitQ (k+1) = 0 := (hR.count (k+1)).eq.trans hR.low
    by_cases hkn : k ≤ n
    · have hLow : newtonHitQ k * R = 0 := by
        rw [← (hR.count k).eq, ← (newtonHitQ_mul (Nat.le_succ k)).2,
          ← mul_assoc, hKill, zero_mul]
      let K := contactCompression A (n+1)
      have hRaise : newtonHitQ (k+1) * (A k * newtonHitQ k) = A k * newtonHitQ k := by
        apply ContinuousLinearMap.ext
        intro u
        exact raises k (newtonHitQ k u) (newtonHitQ_count c k u)
      have hRight : R * (K * newtonHitQ k) = 0 := by
        rw [show K * newtonHitQ k = A k * newtonHitQ k from
            contact_compression_right A symm raises (hkn.trans_lt (Nat.lt_succ_self n)),
          ← hRaise, ← mul_assoc, hKill, zero_mul]
      have hLeft : (newtonHitQ k * K) * R = 0 := by
        have hAdj : K.adjoint = K := contact_compression_adj A symm (n+1)
        simpa only [hit_adj_mul, hR.project.isSelfAdjoint.adjoint_eq, hAdj, newtonHitQ_adj,
          map_zero] using congrArg ContinuousLinearMap.adjoint hRight
      change newtonHitQ k * (newtonHitQ n * (K * R - R * K) * newtonHitQ n) = 0
      rw [← mul_assoc, ← mul_assoc, (newtonHitQ_mul hkn).1,
        mul_sub, ← mul_assoc (newtonHitQ k) K R, hLeft,
        ← mul_assoc (newtonHitQ k) R K, hLow, zero_mul, sub_zero, zero_mul]
    · have hnk : n ≤ k+1 := (lt_of_not_ge hkn).le.trans (Nat.le_succ k)
      have hRin : R * newtonHitQ n = 0 := by
        rw [← (newtonHitQ_mul hnk).2, ← mul_assoc, hKill, zero_mul]
      have hRout : newtonHitQ n * R = 0 := (hR.count n).symm.eq.trans hRin
      rw [hT]
      change newtonHitQ k * (newtonHitQ n * (A n * R - R * A n) * newtonHitQ n) = 0
      have hAR : newtonHitQ n * (A n * R) * newtonHitQ n = 0 := by
        rw [mul_assoc (newtonHitQ n), mul_assoc (A n) R, hRin, mul_zero, mul_zero]
      have hRA : newtonHitQ n * (R * A n) * newtonHitQ n = 0 := by
        rw [← mul_assoc (newtonHitQ n), hRout, zero_mul, zero_mul]
      rw [mul_sub, sub_mul, hAR, hRA, sub_self, mul_zero]

end QG.Scalar.Dynamics.Radiation
