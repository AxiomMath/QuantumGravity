import QG.Scalar.BlackHoles.Records.Histories.Step
import QG.Scalar.BlackHoles.Records.Histories.Paths

/-! The amplitude fold on a prefix, with no choice of a new draw at any cut. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

def pathVector (z : Draw t) (π : Path t) (m : ℕ) (v : ℕ → ℂ) : ℕ → ℂ :=
  ((List.finRange (t.slots*t.rounds)).take m).foldl
    (fun w u => stepVector t u z (prior t π u.val) (π u).val w) v

theorem prior_zero (π : Path t) : prior t π 0 = s₀ := by simp [prior]

theorem prior_succ (π : Path t) (u : t.Port) :
    prior t π (u.val+1) = prior t π u.val - (π u).val*t.freq u := by
  let a (j : t.Port) := (π j).val * t.freq j
  have hp (j : t.Port) : (if j.val < u.val+1 then a j else 0) =
      (if j.val < u.val then a j else 0) + if j = u then a u else 0 := by
    rcases lt_trichotomy j u with h | rfl | h
    · have hh := Fin.lt_def.mp h
      simp [hh, Nat.lt_succ_of_lt hh,h.ne]
    · simp
    · have hh := Fin.lt_def.mp h
      simp [Nat.not_lt.mpr hh.le,Nat.not_lt.mpr hh,h.ne']
  change s₀ - ∑ j, (if j.val < u.val+1 then a j else 0) =
    s₀ - (∑ j, if j.val < u.val then a j else 0) - a u
  simp only [hp,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Nat.sub_sub]

theorem pathVector_zero (z : Draw t) (π : Path t) (v : ℕ → ℂ) :
    pathVector t z π 0 v = v := rfl

theorem pathVector_succ (z : Draw t) (π : Path t) (u : t.Port) (v : ℕ → ℂ) :
    pathVector t z π (u.val+1) v =
      stepVector t u z (prior t π u.val) (π u).val (pathVector t z π u.val v) := by
  let l := List.finRange (t.slots*t.rounds)
  have hl : u.val < l.length := by simp [l]
  have hu : l[u.val] = u := by simp [l]
  unfold pathVector
  rw [List.take_succ_eq_append_getElem hl,List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,hu]
  rfl

theorem pathVector_congr {z z' : Draw t} {π π' : Path t} (v : ℕ → ℂ)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds)
    (hz : ∀ u : t.Port, u.val < m → z u = z' u)
    (hp : ∀ u : t.Port, u.val < m → π u = π' u) :
    pathVector t z π m v = pathVector t z' π' m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let u : t.Port := ⟨m,hm⟩
    have he := ih (Nat.le_of_succ_le hm) (fun j hj => hz j (Nat.lt_succ_of_lt hj))
      (fun j hj => hp j (Nat.lt_succ_of_lt hj))
    have hpre : prior t π u.val = prior t π' u.val := by
      unfold prior
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hj
      · rw [hp j (Nat.lt_succ_of_lt hj)]
      · rfl
    change pathVector t z π (u.val+1) v = pathVector t z' π' (u.val+1) v
    rw [pathVector_succ,pathVector_succ,hpre,hp u (Nat.lt_succ_self m)]
    change pathVector t z π u.val v = pathVector t z' π' u.val v at he
    rw [he]
    funext b
    simp only [stepVector,Driven.phase,mixer,hz u (Nat.lt_succ_self m)]

theorem amplitude_eq_pathVector (z : Draw t) (π : Path t) (r : ℕ) :
    amplitude t z π r = pathVector t z π (t.slots*t.rounds) (fun a => if a = r then 1 else 0) := by
  rw [pathVector,List.take_of_length_le (by simp)]
  rfl

def pathPair (z : Draw t) (π : Path t) (m : ℕ) (v w : ℕ → ℂ) : ℂ :=
  levelPair d R (prior t π m) (pathVector t z π m v) (pathVector t z π m w)

theorem pathPair_zero (z : Draw t) (π : Path t) (v w : ℕ → ℂ) :
    pathPair t z π 0 v w = levelPair d R s₀ v w := by
  rw [pathPair,prior_zero,pathVector_zero,pathVector_zero]

theorem pathPair_succ (z : Draw t) (π : Path t) (u : t.Port) (v w : ℕ → ℂ) :
    pathPair t z π (u.val+1) v w =
      levelPair d R (prior t π u.val - (π u).val*t.freq u)
        (stepVector t u z (prior t π u.val) (π u).val (pathVector t z π u.val v))
        (stepVector t u z (prior t π u.val) (π u).val (pathVector t z π u.val w)) := by
  rw [pathPair,prior_succ,pathVector_succ,pathVector_succ]

end QG.Scalar.Records
