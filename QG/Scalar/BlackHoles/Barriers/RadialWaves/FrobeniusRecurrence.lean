import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrobeniusTail

/-! Local coefficients of the factored scalar and Regge–Wheeler equations.
The origin and interior use their respective nonzero divisors. -/

noncomputable section

namespace QG.Scalar.Barriers

open Complex

structure FrobeniusCoefficients where
  p0 : ℝ
  p1 : ℝ
  p2 : ℝ
  q0 : ℂ
  q1 : ℂ
  q2 : ℂ
  u0 : ℝ
  angular : ℝ

/-- The Taylor coefficients of `P=z(z+2k)^2`, `Q=2k(z+2k)+2i(z+2k)^3`,
and `U=a(z+2k)+2ck` at the given centre. -/
def frobeniusCoefficients (k center a c : ℝ) : FrobeniusCoefficients :=
  let w := center + 2 * k
  ⟨center * w ^ 2, w ^ 2 + 2 * center * w, center + 2 * w,
    2 * k * w + 2 * I * (w : ℂ) ^ 3, 2 * k + 6 * I * (w : ℂ) ^ 2,
    6 * I * w, a * w + 2 * c * k, a⟩

namespace FrobeniusCoefficients

def d2 (C : FrobeniusCoefficients) (n : ℕ) : ℂ :=
  C.p0 * ((n : ℂ) + 2) * ((n : ℂ) + 1)

def d1 (C : FrobeniusCoefficients) (n : ℕ) : ℂ :=
  (C.p1 * (n : ℂ) + C.q0) * ((n : ℂ) + 1)

def d0 (C : FrobeniusCoefficients) (n : ℕ) : ℂ :=
  (C.p2 * ((n : ℂ) - 1) + C.q1) * (n : ℂ) - C.u0

def dPrev (C : FrobeniusCoefficients) (n : ℕ) : ℂ :=
  ((n : ℂ) - 2 + C.q2) * ((n : ℂ) - 1) - C.angular

def dPrev2 (n : ℕ) : ℂ := 2 * I * ((n : ℂ) - 2)

def lowerTerms (C : FrobeniusCoefficients) (d : ℕ → ℂ) (n : ℕ) : ℂ :=
  C.d0 n * d n + (if 1 ≤ n then C.dPrev n * d (n - 1) else 0) +
    (if 2 ≤ n then dPrev2 n * d (n - 2) else 0)

/-- The coefficient equation, with zero for absent Taylor coefficients. -/
def recurrence (C : FrobeniusCoefficients) (d : ℕ → ℂ) : Prop :=
  ∀ n, C.d2 n * d (n + 2) + C.d1 n * d (n + 1) + C.lowerTerms d n = 0

def majorant0 (C : FrobeniusCoefficients) (j : ℕ) : ℝ :=
  C.p2 + ‖C.q1‖ / j + |C.u0| / (j : ℝ) ^ 2

def majorantPrev (C : FrobeniusCoefficients) (j : ℕ) : ℝ :=
  1 + ‖C.q2‖ / j + C.angular / (j : ℝ) ^ 2

def majorantPrev2 (j : ℕ) : ℝ := 2 / (j : ℝ)

def majorant (C : FrobeniusCoefficients) (j : ℕ) (t : ℝ) : ℝ :=
  C.majorant0 j * t + C.majorantPrev j * t ^ 2 + majorantPrev2 j * t ^ 3

private theorem norm_cast_sub (n : ℕ) (b : ℝ) (h : b ≤ n) :
    ‖(n : ℂ) - (b : ℂ)‖ = (n : ℝ) - b := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h)]

private theorem norm_d0_le (C : FrobeniusCoefficients) (hp2 : 0 ≤ C.p2)
    {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hn : 2 ≤ n) :
    ‖C.d0 n‖ ≤ (n : ℝ) ^ 2 * C.majorant0 j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hdiv : ‖C.q1‖ / (n : ℝ) ≤ ‖C.q1‖ / (j : ℝ) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hjr hnjr
  have hdiv2 : |C.u0| / (n : ℝ) ^ 2 ≤ |C.u0| / (j : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr)
  calc
    _ ≤ (C.p2 * ((n : ℝ) - 1) + ‖C.q1‖) * n + |C.u0| := by
      unfold d0
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp2, ← Complex.ofReal_one,
          norm_cast_sub n 1 (by linarith)])
    _ ≤ _ := by
      have he : (n : ℝ) ^ 2 * (C.p2 + ‖C.q1‖ / (n : ℝ) + |C.u0| / (n : ℝ) ^ 2) =
          (C.p2 * n + ‖C.q1‖) * n + |C.u0| := by field_simp
      calc
        _ ≤ (C.p2 * n + ‖C.q1‖) * n + |C.u0| := by gcongr; linarith
        _ = _ := he.symm
        _ ≤ _ := by unfold majorant0; gcongr

private theorem norm_dPrev_le (C : FrobeniusCoefficients) (ha : 0 ≤ C.angular)
    {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hn : 2 ≤ n) :
    ‖C.dPrev n‖ ≤ (n : ℝ) ^ 2 * C.majorantPrev j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hdiv : ‖C.q2‖ / (n : ℝ) ≤ ‖C.q2‖ / (j : ℝ) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hjr hnjr
  have hdiv2 : C.angular / (n : ℝ) ^ 2 ≤ C.angular / (j : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left ha (by positivity) (by gcongr)
  calc
    _ ≤ (((n : ℝ) - 2) + ‖C.q2‖) * ((n : ℝ) - 1) + C.angular := by
      unfold dPrev
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, norm_cast_sub n 1 (by linarith),
        Complex.norm_real, Real.norm_of_nonneg ha]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact (norm_add_le ((n : ℂ) - 2) C.q2).trans_eq (by
        rw [← Complex.ofReal_ofNat, norm_cast_sub n 2 hnr])
    _ ≤ _ := by
      have he : (n : ℝ) ^ 2 * (1 + ‖C.q2‖ / (n : ℝ) + C.angular / (n : ℝ) ^ 2) =
          ((n : ℝ) + ‖C.q2‖) * n + C.angular := by field_simp
      calc
        _ ≤ ((n : ℝ) + ‖C.q2‖) * n + C.angular := by
          gcongr <;> linarith [norm_nonneg C.q2]
        _ = _ := he.symm
        _ ≤ _ := by unfold majorantPrev; gcongr

private theorem norm_dPrev2_le {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hn : 2 ≤ n) :
    ‖dPrev2 n‖ ≤ (n : ℝ) ^ 2 * majorantPrev2 j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hdiv : 2 / (n : ℝ) ≤ 2 / (j : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hjr hnjr
  calc
    _ = 2 * ((n : ℝ) - 2) := by
      rw [dPrev2, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
        ← Complex.ofReal_ofNat, norm_cast_sub n 2 hnr]
    _ ≤ 2 * n := by linarith
    _ = (n : ℝ) ^ 2 * (2 / n) := by field_simp
    _ ≤ _ := by unfold majorantPrev2; gcongr

private theorem norm_d1_upper (C : FrobeniusCoefficients) (hp1 : 0 ≤ C.p1)
    {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ‖C.d1 n‖ ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * (C.p1 + ‖C.q0‖ / j) := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hnjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hp : ‖(C.p1 : ℂ) * n + C.q0‖ ≤
      ((n : ℝ) + 2) * (C.p1 + ‖C.q0‖ / j) := by
    calc
      _ ≤ C.p1 * (n : ℝ) + ‖C.q0‖ := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1, Complex.norm_natCast]
          using norm_add_le ((C.p1 : ℂ) * n) C.q0
      _ = C.p1 * (n : ℝ) + ((j : ℝ) * (‖C.q0‖ / j)) := by field_simp
      _ ≤ ((n : ℝ) + 2) * C.p1 + (((n : ℝ) + 2) * (‖C.q0‖ / j)) := by
        rw [mul_comm _ C.p1]
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hp1)
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = _ := by ring
  unfold d1
  rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  convert mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n : ℝ) + 1) using 1
  ring

theorem norm_d1_origin (C : FrobeniusCoefficients) (hq : C.q0.re = C.p1)
    (n : ℕ) : C.p1 * ((n : ℝ) + 1) ^ 2 ≤ ‖C.d1 n‖ := by
  rw [d1, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hr : C.p1 * ((n : ℝ) + 1) ≤ ‖(C.p1 : ℂ) * (n : ℂ) + C.q0‖ := by
    have he : ((C.p1 : ℂ) * (n : ℂ) + C.q0).re = C.p1 * ((n : ℝ) + 1) := by
      simp [Complex.mul_re, hq]
      ring
    rw [← he]
    exact Complex.re_le_norm _
  convert mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (n : ℝ) + 1) using 1
  ring

private theorem lowerTerms_scaled_bound (C : FrobeniusCoefficients) (hp2 : 0 ≤ C.p2)
    (ha : 0 ≤ C.angular) {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hn : 2 ≤ n)
    {d : ℕ → ℂ} {t B : ℝ} (ht : 0 ≤ t)
    (h₀ : frobeniusScale d t n ≤ B) (h₁ : frobeniusScale d t (n - 1) ≤ B)
    (h₂ : frobeniusScale d t (n - 2) ≤ B) :
    ‖C.lowerTerms d n‖ * t ^ (n + 1) ≤ (n : ℝ) ^ 2 * C.majorant j t * B := by
  have hscale (u : ℂ) (i q : ℕ) : ‖u * d i‖ * t ^ (i + q) =
      ‖u‖ * t ^ q * frobeniusScale d t i := by
    simp only [norm_mul, pow_add, frobeniusScale]
    ring
  have h0 := hscale (C.d0 n) n 1
  have h1 := hscale (C.dPrev n) (n - 1) 2
  have h2 := hscale (dPrev2 n) (n - 2) 3
  rw [show n - 1 + 2 = n + 1 by omega] at h1
  rw [show n - 2 + 3 = n + 1 by omega] at h2
  have hscaled (i : ℕ) : 0 ≤ frobeniusScale d t i := mul_nonneg (norm_nonneg _) (pow_nonneg ht _)
  have hM0 : 0 ≤ C.majorant0 j := by unfold majorant0; positivity
  have hM1 : 0 ≤ C.majorantPrev j := by unfold majorantPrev; positivity
  have hM2 : 0 ≤ majorantPrev2 j := by unfold majorantPrev2; positivity
  calc
    _ ≤ (‖C.d0 n * d n‖ + ‖C.dPrev n * d (n - 1)‖ + ‖dPrev2 n * d (n - 2)‖) *
        t ^ (n + 1) := by
      unfold lowerTerms
      rw [ite_eq_left (by omega : 1 ≤ n), ite_eq_left hn]
      gcongr
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (((n : ℝ) ^ 2 * C.majorant0 j) * t * B +
        ((n : ℝ) ^ 2 * C.majorantPrev j) * t ^ 2 * B +
        ((n : ℝ) ^ 2 * majorantPrev2 j) * t ^ 3 * B) := by
      rw [add_mul, add_mul, h0, h1, h2, pow_one]
      exact add_le_add (add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_right (norm_d0_le C hp2 hj hjn hn) ht)
          h₀ (hscaled _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_right (norm_dPrev_le C ha hj hjn hn) (pow_nonneg ht _))
          h₁ (hscaled _) (by positivity)))
        (mul_le_mul (mul_le_mul_of_nonneg_right (norm_dPrev2_le hj hjn hn) (pow_nonneg ht _))
          h₂ (hscaled _) (by positivity))
    _ = _ := by unfold majorant; ring

private theorem norm_d2_eq (C : FrobeniusCoefficients) (hp0 : 0 ≤ C.p0) (n : ℕ) :
    ‖C.d2 n‖ = C.p0 * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
  rw [d2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- The origin test controls all subsequent Taylor coefficients. -/
theorem tailStep_origin (C : FrobeniusCoefficients) {d : ℕ → ℂ} {t : ℝ} {N : ℕ}
    (ht : 0 < t) (hN : 3 ≤ N) (hrec : C.recurrence d)
    (hp0 : C.p0 = 0) (hp1 : 0 < C.p1) (hp2 : 0 ≤ C.p2)
    (hq : C.q0.re = C.p1) (ha : 0 ≤ C.angular)
    (htest : C.majorant (N - 1) t < C.p1) : FrobeniusTailStep d t N := by
  intro m hm B hB hprev
  let n := m - 1
  have he : n + 1 = m := by dsimp [n]; omega
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hj : 0 < N - 1 := by omega
  have hjn : N - 1 ≤ n := by dsimp [n]; omega
  have h0 := hprev n (by dsimp [n]; omega) (by omega)
  have h1 := hprev (n - 1) (by omega) (by omega)
  have h2 := hprev (n - 2) (by omega) (by omega)
  have hlow := lowerTerms_scaled_bound C hp2 ha hj hjn hn ht.le h0 h1 h2
  have hsolve : C.d1 n * d (n + 1) = -C.lowerTerms d n := by
    have hr := hrec n
    simp only [d2, hp0, Complex.ofReal_zero, zero_mul, zero_add] at hr
    exact eq_neg_of_add_eq_zero_left hr
  have hnorm := norm_d1_origin C hq n
  have hpos : 0 < ‖C.d1 n‖ := lt_of_lt_of_le (by positivity) hnorm
  rw [← he]
  apply le_of_mul_le_mul_left _ hpos
  calc
    ‖C.d1 n‖ * frobeniusScale d t (n + 1) =
        ‖C.lowerTerms d n‖ * t ^ (n + 1) := by
      rw [frobeniusScale, ← mul_assoc, ← norm_mul, hsolve, norm_neg]
    _ ≤ (n : ℝ) ^ 2 * C.majorant (N - 1) t * B := hlow
    _ ≤ ‖C.d1 n‖ * B := by
      refine mul_le_mul_of_nonneg_right ?_ hB
      calc
        _ ≤ (n : ℝ) ^ 2 * C.p1 := mul_le_mul_of_nonneg_left htest.le (by positivity)
        _ ≤ C.p1 * ((n : ℝ) + 1) ^ 2 := by rw [mul_comm]; gcongr; linarith
        _ ≤ _ := hnorm

/-- The positive-centre test controls all subsequent Taylor coefficients. -/
theorem tailStep_interior (C : FrobeniusCoefficients) {d : ℕ → ℂ} {t : ℝ} {N : ℕ}
    (ht : 0 < t) (hN : 3 ≤ N) (hrec : C.recurrence d)
    (hp0 : 0 < C.p0) (hp1 : 0 ≤ C.p1) (hp2 : 0 ≤ C.p2) (ha : 0 ≤ C.angular)
    (htest : (C.majorant (N - 1) t + C.p1 + ‖C.q0‖ / (N - 1 : ℕ)) * t < C.p0) :
    FrobeniusTailStep d t N := by
  intro m hm B hB hprev
  let n := m - 2
  let K := ((n : ℝ) + 2) * ((n : ℝ) + 1)
  have he : n + 2 = m := by dsimp [n]; omega
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hj : 0 < N - 1 := by omega
  have hjn : N - 1 ≤ n := by dsimp [n]; omega
  have h0 := hprev n (by dsimp [n]; omega) (by omega)
  have h1 := hprev (n - 1) (by omega) (by omega)
  have h2 := hprev (n - 2) (by omega) (by omega)
  have h3 := hprev (n + 1) (by omega) (by omega)
  have hlow := lowerTerms_scaled_bound C hp2 ha hj hjn hn ht.le h0 h1 h2
  have hsolve : C.d2 n * d (n + 2) = -(C.d1 n * d (n + 1) + C.lowerTerms d n) := by
    have hr := hrec n
    rw [add_assoc] at hr
    exact eq_neg_of_add_eq_zero_left hr
  have hnorm : ‖C.d2 n‖ = C.p0 * K := by rw [norm_d2_eq C hp0.le]; ring
  have hK : 0 < K := by dsimp [K]; positivity
  have hpos : 0 < ‖C.d2 n‖ := hnorm.symm ▸ mul_pos hp0 hK
  have hD : 0 ≤ C.majorant (N - 1) t := by
    unfold majorant majorant0 majorantPrev majorantPrev2
    positivity
  have hKge : (n : ℝ) ^ 2 ≤ K := by dsimp [K]; nlinarith
  have hterm1 : ‖C.d1 n * d (n + 1)‖ * t ^ (n + 1) ≤
      K * (C.p1 + ‖C.q0‖ / (N - 1 : ℕ)) * B := by
    rw [norm_mul, mul_assoc, ← frobeniusScale]
    exact mul_le_mul (norm_d1_upper C hp1 hj hjn) h3
      (mul_nonneg (norm_nonneg _) (pow_nonneg ht.le _)) (by positivity)
  rw [← he]
  apply le_of_mul_le_mul_left _ hpos
  calc
    ‖C.d2 n‖ * frobeniusScale d t (n + 2) =
        ‖C.d1 n * d (n + 1) + C.lowerTerms d n‖ * t ^ (n + 2) := by
      rw [frobeniusScale, ← mul_assoc, ← norm_mul, hsolve, norm_neg]
    _ ≤ (‖C.d1 n * d (n + 1)‖ * t ^ (n + 1) +
        ‖C.lowerTerms d n‖ * t ^ (n + 1)) * t := by
      rw [← add_mul, pow_succ _ (n + 1), ← mul_assoc]
      gcongr
      exact norm_add_le _ _
    _ ≤ (K * (C.p1 + ‖C.q0‖ / (N - 1 : ℕ)) * B +
        K * C.majorant (N - 1) t * B) * t :=
      mul_le_mul_of_nonneg_right (add_le_add hterm1
        (hlow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKge hD) hB))) ht.le
    _ = K * ((C.majorant (N - 1) t + C.p1 + ‖C.q0‖ / (N - 1 : ℕ)) * t) * B := by ring
    _ ≤ ‖C.d2 n‖ * B := by rw [hnorm, mul_comm C.p0 K]; gcongr

end FrobeniusCoefficients

/-- The actual finite Taylor step test appearing in the validated propagation. -/
def FrobeniusCheck (k center a c h : ℝ) (N : ℕ) : Prop :=
  let C := frobeniusCoefficients k center a c
  let t := 4 * h / 3
  if center = 0 then C.majorant (N - 1) t < C.p1
  else (C.majorant (N - 1) t + C.p1 + ‖C.q0‖ / (N - 1 : ℕ)) * t < C.p0

theorem frobenius_tailStep_of_check {k center a c h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hk : 0 < k) (hc : 0 ≤ center) (ha : 0 ≤ a) (hh : 0 < h) (hN : 3 ≤ N)
    (hrec : (frobeniusCoefficients k center a c).recurrence d)
    (hcheck : FrobeniusCheck k center a c h N) :
    FrobeniusTailStep d (4 * h / 3) N := by
  let C := frobeniusCoefficients k center a c
  have ht : 0 < 4 * h / 3 := by positivity
  have hp1 : 0 < C.p1 := by dsimp [C, frobeniusCoefficients]; positivity
  have hp2 : 0 ≤ C.p2 := by dsimp [C, frobeniusCoefficients]; positivity
  by_cases hz : center = 0
  · have hp0 : C.p0 = 0 := by simp [C, frobeniusCoefficients, hz]
    have hq : C.q0.re = C.p1 := by
      simp [C, frobeniusCoefficients, hz, Complex.mul_re, pow_succ]
    exact C.tailStep_origin ht hN hrec hp0 hp1 hp2 hq ha (by simpa [FrobeniusCheck, hz, C] using hcheck)
  · have hp0 : 0 < C.p0 := by
      have hp : 0 < center := lt_of_le_of_ne hc (Ne.symm hz)
      dsimp [C, frobeniusCoefficients]
      positivity
    exact C.tailStep_interior ht hN hrec hp0 hp1.le hp2 ha
      (by simpa [FrobeniusCheck, hz, C] using hcheck)

end QG.Scalar.Barriers
