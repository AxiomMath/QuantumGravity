import QG.Scalar.Geometry.Flow.AmplitudeAdjoint

/-! Sharp amplitude bounds from alternating real-adjoint iterates. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem ratio_le_of_odd_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ n, a (n + 1) ^ 2 ≤ a (n + 2) * a n)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hb : ∀ n, a (2 * n + 1) ≤ C ^ (2 * n + 1) * K) :
    a 1 ≤ C * a 0 := by
  by_contra! h
  have h1 := (mul_nonneg hC (ha 0)).trans_lt h
  have h0 : 0 < a 0 := by
    by_contra! hle
    have he : a 0 = 0 := le_antisymm hle (ha 0)
    have hh : a 1 ^ 2 ≤ a 2 * a 0 := hs 0
    rw [he, mul_zero] at hh
    exact (pow_pos h1 2).not_ge hh
  obtain ⟨t, ht, hta⟩ := exists_between ((lt_div_iff₀ h0).mpr h)
  have ht₀ := hC.trans_lt ht
  have hg (n : ℕ) : t * a n < a (n + 1) := by
    induction n with
    | zero => exact (lt_div_iff₀ h0).mp hta
    | succ n ih =>
      have hp := (mul_nonneg ht₀.le (ha n)).trans_lt ih
      apply lt_of_mul_lt_mul_right _ (ha n)
      calc
        _ = t * a n * a (n + 1) := by ring
        _ < a (n + 1) ^ 2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right ih hp
        _ ≤ _ := hs n
  have hl (n : ℕ) : t ^ n * a 0 ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih ht₀.le).trans (hg n).le
  have htC₀ := div_nonneg hC ht₀.le
  have htC₁ := (div_lt_one ht₀).mpr ht
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one htC₀ htC₁).mul_const K
  rw [zero_mul] at hlim
  apply h0.not_ge
  refine ge_of_tendsto hlim (.of_forall fun n => ?_)
  have ho : a 0 ≤ (C / t) ^ (2 * n + 1) * K := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht₀ _), mul_comm (a 0)]
    exact (hl (2 * n + 1)).trans (hb n)
  exact ho.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one htC₀ htC₁.le (by omega)) hK)

/-- A smoothing map on the output suffices for the sharp bound in the
physical amplitude norm when a uniformly energy-bounded symplectic adjoint
is available. -/
theorem amplitude_transfer (c : Constants) {T U P : Amp → Amp} {C N : ℝ}
    (hC : 0 < C) (hN : 0 ≤ N)
    (hT : ∀ y, AmpCore c y → AmpCore c (T y) ∧ normAmp (T y) ≤ C * normAmp y)
    (hU : ∀ y, AmpCore c y → AmpCore c (U y) ∧ normAmp (U y) ≤ C * normAmp y)
    (hP : ∀ y, AmpCore c y → AmpCore c (P y) ∧ normAmp (P y) ≤ normAmp y ∧
      normAmp (toAmp c (P y)) ≤ N * normAmp y)
    (hs : ∀ v w, AmpCore c v → AmpCore c w →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im)
    (hp : ∀ v w, (pairAmp (toAmp c (P v)) (toAmp c w)).im =
      (pairAmp (toAmp c v) (toAmp c (P w))).im)
    (v : Amp) (hv : AmpCore c v) : normAmp (toAmp c (P (T v))) ≤ C * normAmp (toAmp c v) := by
  let A (y : Amp) := P (T y)
  let D := amplitudeAdjoint U P
  have hA (y : Amp) (hy : AmpCore c y) : AmpCore c (A y) ∧ normAmp (A y) ≤ C * normAmp y :=
    ⟨(hP _ (hT y hy).1).1, ((hP _ (hT y hy).1).2.1).trans (hT y hy).2⟩
  have hD (y : Amp) (hy : AmpCore c y) : AmpCore c (D y) ∧ normAmp (D y) ≤ C * normAmp y :=
    amplitudeAdjoint_bound c hU (fun z hz => ⟨(hP z hz).1, (hP z hz).2.1⟩) hC.le y hy
  have hpair (y z : Amp) (hy : AmpCore c y) (hz : AmpCore c z) :
      (pairAmp (toAmp c (A y)) (toAmp c z)).re =
        (pairAmp (toAmp c y) (toAmp c (D z))).re :=
    amplitudeAdjoint_pair c hs hp (fun y hy => (hP y hy).1) y z hy hz
  let u : ℕ → Amp := Nat.rec v (fun n y => if n % 2 = 0 then A y else D y)
  have hstep (n : ℕ) : u (n + 1) = if n % 2 = 0 then A (u n) else D (u n) := rfl
  have hstepBound (n : ℕ) (hn : AmpCore c (u n)) :
      AmpCore c (u (n + 1)) ∧ normAmp (u (n + 1)) ≤ C * normAmp (u n) := by
    rw [hstep]
    split
    · exact hA (u n) hn
    · exact hD (u n) hn
  have hUcore (n : ℕ) : AmpCore c (u n) := by
    induction n with
    | zero => exact hv
    | succ n ih => exact (hstepBound n ih).1
  have henergy (n : ℕ) : normAmp (u n) ≤ C ^ n * normAmp v := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hstepBound n (hUcore n)).2.trans (mul_le_mul_of_nonneg_left ih hC.le)
  let a (n : ℕ) := normAmp (toAmp c (u n))
  have hodd (n : ℕ) : a (2 * n + 1) ≤ C ^ (2 * n + 1) * (N * normAmp v) := by
    have he : (2 * n) % 2 = 0 := by omega
    change normAmp (toAmp c (u (2 * n + 1))) ≤ _
    rw [hstep, ite_eq_left he]
    have ht := hT (u (2 * n)) (hUcore (2 * n))
    calc
      _ ≤ N * normAmp (T (u (2 * n))) := (hP _ ht.1).2.2
      _ ≤ N * (C * normAmp (u (2 * n))) := mul_le_mul_of_nonneg_left ht.2 hN
      _ ≤ N * (C * (C ^ (2 * n) * normAmp v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (henergy _) hC.le) hN
      _ = _ := by rw [pow_succ]; ring
  have huA (n : ℕ) : Amplitude (toAmp c (u n)) := (hUcore n).2
  have hself (n : ℕ) :
      (pairAmp (toAmp c (u (n + 1))) (toAmp c (u (n + 1)))).re =
        (pairAmp (toAmp c (u (n + 2))) (toAmp c (u n))).re := by
    by_cases h : n % 2 = 0
    · have hn : u (n + 1) = A (u n) := (hstep n).trans (ite_eq_left h)
      have hm : u (n + 2) = D (u (n + 1)) := (hstep (n + 1)).trans (ite_eq_right (by omega))
      calc
        _ = (pairAmp (toAmp c (A (u n))) (toAmp c (u (n + 1)))).re :=
          congrArg (fun x => (pairAmp (toAmp c x) (toAmp c (u (n + 1)))).re) hn
        _ = (pairAmp (toAmp c (u n)) (toAmp c (D (u (n + 1))))).re :=
          hpair _ _ (hUcore n) (hUcore (n + 1))
        _ = _ := by rw [← hm, pair_re_swap]
    · have hn : u (n + 1) = D (u n) := (hstep n).trans (ite_eq_right h)
      have hm : u (n + 2) = A (u (n + 1)) := (hstep (n + 1)).trans (ite_eq_left (by omega))
      calc
        _ = (pairAmp (toAmp c (u (n + 1))) (toAmp c (D (u n)))).re :=
          congrArg (fun x => (pairAmp (toAmp c (u (n + 1))) (toAmp c x)).re) hn
        _ = (pairAmp (toAmp c (A (u (n + 1)))) (toAmp c (u n))).re :=
          (hpair _ _ (hUcore (n + 1)) (hUcore n)).symm
        _ = _ := by rw [← hm]
  have hlog (n : ℕ) : a (n + 1) ^ 2 ≤ a (n + 2) * a n := by
    have he := hself n
    rw [pair_norm_sq (huA (n + 1)), ← Complex.ofReal_pow, Complex.ofReal_re] at he
    exact he.le.trans ((Complex.re_le_norm _).trans (pair_bound (huA (n + 2)) (huA n)))
  have h := ratio_le_of_odd_bound a (fun _ => Real.sqrt_nonneg _) hlog hC.le
    (mul_nonneg hN (Real.sqrt_nonneg _)) hodd
  exact h

end QG.Scalar.Geometry
