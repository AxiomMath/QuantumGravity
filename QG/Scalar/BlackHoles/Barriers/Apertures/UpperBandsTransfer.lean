import QG.Scalar.BlackHoles.Barriers.Apertures.ForbiddenRational

/-! A fixed-point lower transfer product for the upper finite bands. -/

noncomputable section
set_option maxRecDepth 1024
open Set Matrix QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers.UpperBands

def scale : ℕ := 2^24
def radialScale : ℕ := 2^12

def scaled (n : ℕ) : ℝ := (n : ℝ)/scale
def endpoint (u : ℕ) : ℝ := 2+(u : ℝ)/radialScale

private theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
private theorem radialScale_pos : 0 < (radialScale : ℝ) := by norm_num [radialScale]
private theorem scaled_nonneg (n : ℕ) : 0 ≤ scaled n :=
  div_nonneg (Nat.cast_nonneg _) scale_pos.le
private theorem scaled_pos {n : ℕ} (hn : 0 < n) : 0 < scaled n :=
  div_pos (by exact_mod_cast hn) scale_pos

theorem natDiv_le (a b : ℕ) (hb : 0 < b) :
    ((a/b : ℕ) : ℝ) ≤ (a : ℝ)/b :=
  (le_div_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

private theorem scaled_add (a b : ℕ) : scaled (a+b) = scaled a + scaled b := by
  simp [scaled, add_div]

private theorem scaled_mul_le (a b : ℕ) : scaled (a*b/scale) ≤ scaled a * scaled b := by
  refine (div_le_div_of_nonneg_right (natDiv_le (a*b) scale (by decide)) scale_pos.le).trans_eq ?_
  push_cast
  unfold scaled
  ring

def potentialNum (l u : ℕ) : ℕ :=
  let r := 2*radialScale+u
  scale*u*(l*(l+1)*r-6*radialScale)*radialScale^2/r^4

private theorem endpoint_gt {u : ℕ} (hu : 0 < u) : 2 < endpoint u := by
  unfold endpoint
  exact lt_add_of_pos_right _ (div_pos (by exact_mod_cast hu) radialScale_pos)

private theorem endpoint_mono : Monotone endpoint := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact add_le_add_right (div_le_div_of_nonneg_right hab' radialScale_pos.le) _

private theorem potentialNum_le {l u : ℕ} (hl : 2 ≤ l) :
    scaled (potentialNum l u) ≤ radialV .odd l (endpoint u) := by
  let r := 2*radialScale+u
  have hr : 0 < r := by dsimp [r, radialScale]; omega
  have hd := natDiv_le (scale*u*(l*(l+1)*r-6*radialScale)*radialScale^2) (r^4) (by positivity)
  have hs : 6*radialScale ≤ l*(l+1)*r := by
    have h₁ : 6 ≤ l*(l+1) := calc
      6 = 2*(2+1) := rfl
      _ ≤ _ := Nat.mul_le_mul hl (by omega)
    have h₂ : radialScale ≤ r := by dsimp [r]; omega
    exact Nat.mul_le_mul h₁ h₂
  refine (div_le_div_of_nonneg_right hd scale_pos.le).trans_eq ?_
  push_cast [Nat.cast_sub hs]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : endpoint u = (r : ℝ)/radialScale := by norm_num [endpoint, r, radialScale, add_div]
  rw [he]
  simp only [radialV]
  field_simp [hr', scale_pos.ne', radialScale_pos.ne']
  push_cast [r]
  ring

private theorem radialV_compare {k l : ℕ} (hkl : k ≤ l) {s : Species}
    (hs : s ≠ .polar) {r : ℝ} (hr : 2 < r) :
    radialV .odd k r ≤ radialV s l r := by
  have hp : 0 < r := by linarith
  have hb : 0 ≤ 1-2/r := sub_nonneg.mpr ((div_le_one hp).mpr hr.le)
  have hk : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have ha : (k : ℝ)*(k+1) ≤ (l : ℝ)*(l+1) :=
    mul_le_mul hk (by linarith) (by positivity) (by positivity)
  have hd := div_le_div_of_nonneg_right ha (sq_nonneg r)
  cases s with
  | scalar =>
    have hc : -6/r^3 ≤ 2/r^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    simpa [radialV, sub_eq_add_neg, neg_div] using
      mul_le_mul_of_nonneg_left (add_le_add hd hc) hb
  | odd =>
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hd (6/r^3)) hb
  | polar => exact (hs rfl).elim

def lengthNum (u w : ℕ) : ℕ :=
  scale*(w-u)*(u+w+4*radialScale)/(radialScale*(u+w))

private theorem lengthNum_le {u w : ℕ} (hu : 0 < u) (huw : u ≤ w) :
    scaled (lengthNum u w) ≤ tortoise (endpoint w)-tortoise (endpoint u) := by
  have hs : 0 < radialScale*(u+w) := Nat.mul_pos (by decide) (by omega)
  have hd := natDiv_le (scale*(w-u)*(u+w+4*radialScale)) _ hs
  refine ((div_le_div_of_nonneg_right hd scale_pos.le).trans_eq ?_).trans
    (tortoiseLengthLower_bounds 1 (endpoint_gt hu) (endpoint_mono huw)).2
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have huv : ((u : ℝ)+w) ≠ 0 := by positivity
  have he : endpoint u+endpoint w-4 = ((u : ℝ)+w)/radialScale := by unfold endpoint; ring
  simp only [tortoiseLengthLower, logRatioTaylorLower, Finset.sum_range_one, he]
  push_cast [Nat.cast_sub huw]
  norm_num [endpoint]
  field_simp [huv, scale_pos.ne', radialScale_pos.ne']
  ring

def coshNum (q d : ℕ) : ℕ := scale+q*d^2/(2*scale^2)
def sinhNum (q d : ℕ) : ℕ := d+q*d^3/(6*scale^3)

private theorem coshNum_le (q d : ℕ) :
    scaled (coshNum q d) ≤ transferCoshPolynomial 2 (scaled q) (scaled d) := by
  have h := natDiv_le (q*d^2) (2*scale^2) (by decide)
  rw [coshNum, scaled_add, scaled, div_self scale_pos.ne']
  refine add_le_add_right (div_le_div_of_nonneg_right h scale_pos.le) _ |>.trans_eq ?_
  norm_num [transferCoshPolynomial, Finset.sum_range_succ, scaled]
  field_simp [scale_pos.ne']

private theorem sinhNum_le (q d : ℕ) :
    scaled (sinhNum q d) ≤ transferSinhPolynomial 2 (scaled q) (scaled d) := by
  have h := natDiv_le (q*d^3) (6*scale^3) (by decide)
  rw [sinhNum, scaled_add]
  change scaled d + ((q*d^3/(6*scale^3) : ℕ) : ℝ)/scale ≤ _
  refine add_le_add_right (div_le_div_of_nonneg_right h scale_pos.le) _ |>.trans_eq ?_
  norm_num [transferSinhPolynomial, Finset.sum_range_succ, scaled]
  field_simp [scale_pos.ne']

def roundedTransfer (q d : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![scaled (coshNum q d), scaled (sinhNum q d);
     scaled (q*sinhNum q d/scale), scaled (coshNum q d)]

private theorem roundedTransfer_nonneg (q d : ℕ) (i j : Fin 2) :
    0 ≤ roundedTransfer q d i j := by
  fin_cases i <;> fin_cases j <;> apply scaled_nonneg

private theorem roundedTransfer_le (q d : ℕ) (i j : Fin 2) :
    roundedTransfer q d i j ≤ polynomialTransfer 2 (scaled q) (scaled d) i j := by
  fin_cases i <;> fin_cases j
  · exact coshNum_le q d
  · exact sinhNum_le q d
  · exact (scaled_mul_le q (sinhNum q d)).trans
      (mul_le_mul_of_nonneg_left (sinhNum_le q d) (scaled_nonneg q))
  · exact coshNum_le q d

def freq (j : ℕ) : ℝ := (j : ℝ)/128

def gapNum (k j u w : ℕ) : ℕ :=
  min (potentialNum k u) (potentialNum k w) - (j+1)^2*1024

private theorem gapNum_le {k j u w : ℕ} (hk : 2 ≤ k) (hq : 0 < gapNum k j u w) :
    (freq (j+1))^2+scaled (gapNum k j u w) ≤
      min (radialV .odd k (endpoint u)) (radialV .odd k (endpoint w)) := by
  have he : (freq (j+1))^2 = scaled ((j+1)^2*1024) := by
    norm_num [freq, scaled, scale]
    ring
  have h : (j+1)^2*1024 ≤ min (potentialNum k u) (potentialNum k w) := by
    unfold gapNum at hq
    omega
  rw [he, ← scaled_add, gapNum, Nat.add_sub_of_le h]
  have hm (a b : ℕ) (hab : a ≤ b) : scaled a ≤ scaled b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) scale_pos.le
  exact le_min ((hm _ _ (min_le_left _ _)).trans (potentialNum_le hk))
    ((hm _ _ (min_le_right _ _)).trans (potentialNum_le hk))

def interval (k j : ℕ) (p : ℕ × ℕ) : ForbiddenInterval :=
  let q := gapNum k j p.1 p.2
  let d := lengthNum p.1 p.2
  ⟨endpoint p.1, endpoint p.2, Real.sqrt (scaled q), scaled d, roundedTransfer q d⟩

theorem interval_bounds {k l j : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) {s : Species}
    (hs : s ≠ .polar) {p : ℕ × ℕ} (hp : 0 < p.1 ∧ p.1 ≤ p.2)
    (hq : 0 < gapNum k j p.1 p.2) :
    2 < (interval k j p).left ∧ 2 < (interval k j p).right ∧
      (interval k j p).TransferBounds tortoise ∧
      (freq (j+1))^2+(interval k j p).rate^2 ≤
        min (radialV s l (interval k j p).left) (radialV s l (interval k j p).right) := by
  have ha := endpoint_gt hp.1
  have hb := endpoint_gt (hp.1.trans_le hp.2)
  refine ⟨ha, hb, ?_, ?_⟩
  · exact ForbiddenInterval.transferBounds_of_polynomial 2 (scaled_pos hq)
      (scaled_nonneg _) (lengthNum_le hp.1 hp.2) (roundedTransfer_nonneg _ _)
      (roundedTransfer_le _ _)
  · simp only [interval, Real.sq_sqrt (scaled_nonneg _)]
    exact (gapNum_le hk hq).trans (min_le_min (radialV_compare hkl hs ha)
      (radialV_compare hkl hs hb))

def step (q d : ℕ) (y : ℕ × ℕ) : ℕ × ℕ :=
  ((coshNum q d*y.1+sinhNum q d*y.2)/scale,
   ((q*sinhNum q d/scale)*y.1+coshNum q d*y.2)/scale)

private def state (y : ℕ × ℕ) : Fin 2 → ℝ := ![scaled y.1, scaled y.2]

private theorem step_le (q d : ℕ) (y : ℕ × ℕ) :
    state (step q d y) ≤ roundedTransfer q d *ᵥ state y := by
  have h (a b c e : ℕ) : scaled ((a*b+c*e)/scale) ≤ scaled a*scaled b+scaled c*scaled e := by
    refine (div_le_div_of_nonneg_right (natDiv_le _ _ (by decide : 0 < scale)) scale_pos.le
      ).trans_eq ?_
    simp only [scaled, Nat.cast_add, Nat.cast_mul]
    ring
  intro i
  fin_cases i
  · simpa [state, step, roundedTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h (coshNum q d) y.1 (sinhNum q d) y.2
  · simpa [state, step, roundedTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h (q*sinhNum q d/scale) y.1 (coshNum q d) y.2

def stepOnCell (k j : ℕ) (y : ℕ × ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  step (gapNum k j p.1 p.2) (lengthNum p.1 p.2) y

def run (k j : ℕ) (ps : List (ℕ × ℕ)) (y : ℕ × ℕ) : ℕ × ℕ :=
  ps.foldl (stepOnCell k j) y

private theorem transfer_nonneg {k j : ℕ} (ps : List (ℕ × ℕ)) (i m : Fin 2) :
    0 ≤ forbiddenTransfer (ps.map (interval k j)) i m := by
  induction ps generalizing i m with
  | nil =>
      change 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i m
      by_cases h : i = m <;> simp [Matrix.one_apply, h]
  | cons p ps ih =>
      change 0 ≤ (forbiddenTransfer (ps.map (interval k j)) * (interval k j p).transfer) i m
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun a _ => mul_nonneg (ih i a) (roundedTransfer_nonneg _ _ a m))

private theorem mulVec_mono {P : Matrix (Fin 2) (Fin 2) ℝ}
    {v w : Fin 2 → ℝ} (hP : ∀ i a, 0 ≤ P i a) (h : ∀ a, v a ≤ w a) (i : Fin 2) :
    (P *ᵥ v) i ≤ (P *ᵥ w) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (hP i a))

private theorem forbidden_map_cons (k j : ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    forbiddenTransfer ((p::ps).map (interval k j)) =
      forbiddenTransfer (ps.map (interval k j)) *
        roundedTransfer (gapNum k j p.1 p.2) (lengthNum p.1 p.2) := rfl

private theorem run_le (k j : ℕ) (ps : List (ℕ × ℕ)) (y : ℕ × ℕ) (i : Fin 2) :
    state (run k j ps y) i ≤ (forbiddenTransfer (ps.map (interval k j)) *ᵥ state y) i := by
  induction ps generalizing y i with
  | nil => simp [run, forbiddenTransfer]
  | cons p ps ih =>
      simp only [run, List.foldl_cons, forbidden_map_cons, ← Matrix.mulVec_mulVec]
      have hp (a : Fin 2) : state (stepOnCell k j y p) a ≤
          ((interval k j p).transfer *ᵥ state y) a := step_le _ _ y a
      exact (ih (stepOnCell k j y p) i).trans (mulVec_mono (transfer_nonneg ps) hp i)

theorem derivative_le (k j : ℕ) (ps : List (ℕ × ℕ)) :
    scaled (run k j ps (scale,0)).2 ≤ forbiddenTransfer (ps.map (interval k j)) 1 0 := by
  have h := run_le k j ps (scale,0) 1
  simpa [state, scaled, scale_pos.ne', Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

end QG.Scalar.Barriers.UpperBands
