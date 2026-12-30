import QG.Scalar.BlackHoles.Barriers.Apertures.UpperBandsTransfer

/-! Fixed-point forbidden transfers for all retained power rows. -/

noncomputable section
set_option maxRecDepth 1024
open Set Matrix QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers.MeshPower

open UpperBands (scale radialScale scaled endpoint natDiv_le lengthNum coshNum sinhNum
  roundedTransfer step)

private theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
private theorem radialScale_pos : 0 < (radialScale : ℝ) := by norm_num [radialScale]
private theorem scaled_nonneg (n : ℕ) : 0 ≤ scaled n :=
  div_nonneg (Nat.cast_nonneg _) scale_pos.le
private theorem scaled_pos {n : ℕ} (hn : 0 < n) : 0 < scaled n :=
  div_pos (by exact_mod_cast hn) scale_pos

private theorem scaled_add (a b : ℕ) : scaled (a+b) = scaled a + scaled b := by
  simp [scaled, add_div]

private theorem scaled_mul_le (a b : ℕ) : scaled (a*b/scale) ≤ scaled a * scaled b := by
  refine (div_le_div_of_nonneg_right (natDiv_le (a*b) scale (by decide)) scale_pos.le).trans_eq ?_
  push_cast
  unfold scaled
  ring

def potentialNum (k u : ℕ) : ℕ :=
  if k < 2 then
    let r := 2*radialScale+u
    scale*u*(k*(k+1)*r+2*radialScale)*radialScale^2/r^4
  else UpperBands.potentialNum k u

private theorem endpoint_gt {u : ℕ} (hu : 0 < u) : 2 < endpoint u := by
  unfold endpoint
  exact lt_add_of_pos_right _ (div_pos (by exact_mod_cast hu) radialScale_pos)

private theorem endpoint_mono : Monotone endpoint := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact add_le_add_right (div_le_div_of_nonneg_right hab' radialScale_pos.le) _

private theorem oddPotentialNum_le {k u : ℕ} (hk : 2 ≤ k) :
    scaled (potentialNum k u) ≤ radialV .odd k (endpoint u) := by
  rw [potentialNum, ite_eq_right (not_lt.mpr hk)]
  let r := 2*radialScale+u
  have hr : 0 < r := by dsimp [r, radialScale]; omega
  have hd := natDiv_le (scale*u*(k*(k+1)*r-6*radialScale)*radialScale^2) (r^4) (by positivity)
  have hs : 6*radialScale ≤ k*(k+1)*r := by
    have h₁ : 6 ≤ k*(k+1) := calc
      6 = 2*(2+1) := rfl
      _ ≤ _ := Nat.mul_le_mul hk (by omega)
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

private theorem scalarPotentialNum_le {k u : ℕ} (hk : k < 2) :
    scaled (potentialNum k u) ≤ radialV .scalar k (endpoint u) := by
  rw [potentialNum, ite_eq_left hk]
  let r := 2*radialScale+u
  have hr : 0 < r := by dsimp [r, radialScale]; omega
  have hd := natDiv_le (scale*u*(k*(k+1)*r+2*radialScale)*radialScale^2) (r^4) (by positivity)
  refine (div_le_div_of_nonneg_right hd scale_pos.le).trans_eq ?_
  push_cast
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : endpoint u = (r : ℝ)/radialScale := by norm_num [endpoint, r, radialScale, add_div]
  rw [he]
  simp only [radialV]
  field_simp [hr', scale_pos.ne', radialScale_pos.ne']
  push_cast [r]
  ring

private theorem radialAngular_compare {k l : ℕ} (hkl : k ≤ l) {r : ℝ} :
    (k : ℝ)*(k+1)/r^2 ≤ (l : ℝ)*(l+1)/r^2 := by
  have hk : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have ha : (k : ℝ)*(k+1) ≤ (l : ℝ)*(l+1) :=
    mul_le_mul hk (by linarith) (by positivity) (by positivity)
  exact div_le_div_of_nonneg_right ha (sq_nonneg r)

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

private theorem potentialNum_le {k l u : ℕ} {s : Species} (hkl : k ≤ l)
    (hk : s ≠ .scalar → 2 ≤ k) (hs : s ≠ .polar) (hu : 0 < u) :
    scaled (potentialNum k u) ≤ radialV s l (endpoint u) := by
  by_cases h : 2 ≤ k
  · exact (oddPotentialNum_le h).trans (radialV_compare hkl hs (endpoint_gt hu))
  · have hsc : s = .scalar := by by_contra hn; exact h (hk hn)
    subst s
    have hr := endpoint_gt hu
    have hpos : 0 < endpoint u := by linarith
    have hb : 0 ≤ 1 - 2/endpoint u := sub_nonneg.mpr ((div_le_one hpos).mpr hr.le)
    refine (scalarPotentialNum_le (Nat.lt_of_not_ge h)).trans ?_
    unfold radialV
    exact mul_le_mul_of_nonneg_left (add_le_add (radialAngular_compare hkl) le_rfl) hb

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

def freq (j : ℕ) : ℝ := (j : ℝ)/256

def gapNum (k j u w : ℕ) : ℕ :=
  min (potentialNum k u) (potentialNum k w) - j^2*256

private theorem gapNum_le {k l j u w : ℕ} {s : Species} (hkl : k ≤ l)
    (hk : s ≠ .scalar → 2 ≤ k) (hs : s ≠ .polar) (hu : 0 < u) (hw : 0 < w)
    (hq : 0 < gapNum k j u w) :
    (freq j)^2+scaled (gapNum k j u w) ≤
      min (radialV s l (endpoint u)) (radialV s l (endpoint w)) := by
  have he : (freq j)^2 = scaled (j^2*256) := by
    norm_num [freq, scaled, scale]
    ring
  have h : j^2*256 ≤ min (potentialNum k u) (potentialNum k w) := by
    unfold gapNum at hq
    omega
  rw [he, ← scaled_add, gapNum, Nat.add_sub_of_le h]
  have hm (a b : ℕ) (hab : a ≤ b) : scaled a ≤ scaled b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) scale_pos.le
  exact le_min ((hm _ _ (min_le_left _ _)).trans (potentialNum_le hkl hk hs hu))
    ((hm _ _ (min_le_right _ _)).trans (potentialNum_le hkl hk hs hw))

def interval (k j : ℕ) (p : ℕ × ℕ) : ForbiddenInterval :=
  let q := gapNum k j p.1 p.2
  let d := lengthNum p.1 p.2
  ⟨endpoint p.1, endpoint p.2, Real.sqrt (scaled q), scaled d, roundedTransfer q d⟩

private theorem interval_bounds {k l j : ℕ} (hkl : k ≤ l) {s : Species}
    (hk : s ≠ .scalar → 2 ≤ k) (hs : s ≠ .polar) {p : ℕ × ℕ} (hp : 0 < p.1 ∧ p.1 ≤ p.2)
    (hq : 0 < gapNum k j p.1 p.2) :
    2 < (interval k j p).left ∧ 2 < (interval k j p).right ∧
      (interval k j p).TransferBounds tortoise ∧
      (freq j)^2+(interval k j p).rate^2 ≤
        min (radialV s l (interval k j p).left) (radialV s l (interval k j p).right) := by
  have ha := endpoint_gt hp.1
  have hb := endpoint_gt (hp.1.trans_le hp.2)
  refine ⟨ha, hb, ?_, ?_⟩
  · exact ForbiddenInterval.transferBounds_of_polynomial 2 (scaled_pos hq)
      (scaled_nonneg _) (lengthNum_le hp.1 hp.2) (roundedTransfer_nonneg _ _)
      (roundedTransfer_le _ _)
  · simp only [interval, Real.sq_sqrt (scaled_nonneg _)]
    exact gapNum_le hkl hk hs hp.1 (hp.1.trans_le hp.2) hq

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

def radialCells : List (ℕ × ℕ) :=
  [(36,39), (39,43), (43,48), (48,52), (52,58),
   (58,63), (63,70), (70,77), (77,84), (84,93),
   (93,102), (102,112), (112,124), (124,136), (136,150),
   (150,165), (165,181), (181,199), (199,219), (219,241),
   (241,265), (265,292), (292,321), (321,353), (353,388),
   (388,427), (427,469), (469,516), (516,568), (568,625),
   (625,687), (687,756), (756,832), (832,915), (915,1006),
   (1006,1107), (1107,1218), (1218,1339), (1339,1473), (1473,1621),
   (1621,1783), (1783,1961), (1961,2157), (2157,2373), (2373,2610),
   (2610,2871), (2871,3158), (3158,3474), (3474,3822), (3822,4204),
   (4204,4624), (4624,5087), (5087,5595), (5595,6155), (6155,6770),
   (6770,7447), (7447,8192), (8192,9011), (9011,9912), (9912,10904),
   (10904,11994), (11994,13193), (13193,14513), (14513,15964), (15964,17560),
   (17560,19316), (19316,21248), (21248,23373), (23373,25710), (25710,28281),
   (28281,31109), (31109,34220), (34220,37642), (37642,41406), (41406,45547),
   (45547,50102), (50102,55112), (55112,60623), (60623,66685), (66685,73354),
   (73354,80689), (80689,88758), (88758,97634)]


private theorem radialCells_order :
    radialCells.Pairwise (fun a b => a.2 ≤ b.1) := by decide +kernel

private theorem radialCells_valid (p : ℕ × ℕ) (hp : p ∈ radialCells) :
    0 < p.1 ∧ p.1 ≤ p.2 := by
  have h : radialCells.all (fun p => decide (0 < p.1 ∧ p.1 ≤ p.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

def retainedCells (k j : ℕ) : List (ℕ × ℕ) :=
  radialCells.filter (fun p => 0 < gapNum k j p.1 p.2)

def derivative (k j : ℕ) : ℕ :=
  (run k j (retainedCells k j) (scale,0)).2

/-- A positive fixed-point derivative gives a transmission cap at all frequencies below the upper grid point. -/
theorem gamma_le_div (F : Barrier) (s : Species) {k l j : ℕ} (hkl : k ≤ l)
    (hk : s ≠ .scalar → 2 ≤ k) {z : ℝ} (hz : 0 < z) (hzz : z ≤ freq j)
    (hv : 0 < derivative k j) :
    Γ F s l z ≤ 8*z^2/(scaled (derivative k j))^2 := by
  let cells := (retainedCells k j).map (interval k j)
  have hc : scaled (derivative k j) ≤ forbiddenTransfer cells 1 0 :=
    derivative_le k j (retainedCells k j)
  have hs := scaled_pos hv
  have ho : cells.Pairwise (fun a b => a.right ≤ b.left) := by
    rw [List.pairwise_map]
    exact (radialCells_order.filter _).imp (fun {a b} h => endpoint_mono h)
  have hcell {s' : Species} (hne : s' ≠ .polar) (hsk : s' ≠ .scalar → 2 ≤ k) :
      ∀ c ∈ cells, 2 < c.left ∧ 2 < c.right ∧ c.TransferBounds tortoise ∧
        (freq j)^2+c.rate^2 ≤ min (radialV s' l c.left) (radialV s' l c.right) := by
    intro c hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have h := List.mem_filter.mp hp
    exact interval_bounds hkl hsk hne (radialCells_valid p h.1) (of_decide_eq_true h.2)
  have hden : 8*z^2/(forbiddenTransfer cells 1 0)^2 ≤ 8*z^2/(scaled (derivative k j))^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hs.le hc _)
  cases s with
  | scalar =>
      exact (gamma_scalar_forbiddenMesh F l hz hzz cells (hs.trans_le hc) ho
        (hcell (by decide) (fun h => (h rfl).elim))).trans hden
  | odd =>
      have hk' := hk (by decide)
      exact (gamma_spins_forbiddenMesh F (hk'.trans hkl) hz hzz cells (hs.trans_le hc) ho
        (hcell (by decide) (fun _ => hk'))).1.trans hden
  | polar =>
      have hk' := hk (by decide)
      exact (gamma_spins_forbiddenMesh F (hk'.trans hkl) hz hzz cells (hs.trans_le hc) ho
        (hcell (by decide) (fun _ => hk'))).2.trans hden

end QG.Scalar.Barriers.MeshPower
