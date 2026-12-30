import QG.Scalar.Scattering.LowerClock.LowerClockBandSections
import QG.Scalar.Scattering.Collision.Generators.Support
import QG.Scalar.Scattering.Collision.Occupation.MarkedCutoff
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! Support of the angular bands of the actual lower-clock collision law. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

private theorem angular_mul_lt {L z U : ℝ} {k : ℕ} (hz : 0 < z) (h : 1 < z * U)
    (hband : z ≤ L * dyad k) : (4 : ℝ) ^ k < L * U := by
  have hU : 0 < U := pos_of_mul_pos_right (zero_lt_one.trans h) hz.le
  have hpow : 0 < (4 : ℝ) ^ k := by positivity
  have h' : 1 < L * U / (4 : ℝ) ^ k := by
    calc
      1 < z * U := h
      _ ≤ (L * dyad k) * U := mul_le_mul_of_nonneg_right hband hU.le
      _ = L * U / (4 : ℝ) ^ k := by simp only [dyad, inv_pow, div_eq_mul_inv]; ring
  simpa only [one_mul] using (lt_div_iff₀ hpow).mp h'

private theorem originalMark_angular_cut (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (u v : Axis)
    (hn : originalMark A c p q a u v ≠ 0) :
    let t := invariantMass (total p) / c.mass
    t < 1 / 2 ∧ 1 < originalDistance p q a * (1 + |Real.log t|) := by
  let t := invariantMass (total p) / c.mass
  have hw : originalWindow A c p q a ≠ 0 :=
    fun h => hn (originalMark_zero A c p q a u v h)
  change A.ceiling t * A.χ (originalDistance p q a * (1 + |Real.log t|)) *
    A.ratio t (-minkowski (total p) (nullVec (q a)) / invariantMass (total p) ^ 2) ≠ 0 at hw
  have hc := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hχ := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  exact ⟨lt_of_not_ge fun h => hc (A.windows.2.2.1 t h),
    lt_of_not_ge fun h => hχ (A.step.2.1 _ h)⟩

/-- The positive-index original bands retain only the indicated small invariant masses.
The constants come from the actual angular partition and are uniform in the shell and slot. -/
theorem lowerClock_originalMark_band_mass (d : Data) (A : CollisionData) (c : Constants) :
    ∃ L > (0 : ℝ), ∀ (k : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3) (u v : Axis),
      let t := invariantMass (total p) / c.mass
      0 < t → k ≠ 0 → d.angular k (originalDistance p q a) ≠ 0 →
      originalMark A c p q a u v ≠ 0 → t < Real.exp (1 - (4 : ℝ) ^ k / L) := by
  obtain ⟨l, L, hl, hlL, hsupport⟩ := d.support
  have hL := hl.trans_le hlL
  refine ⟨L, hL, ?_⟩
  intro k p q a u v t ht hk ha hn
  obtain ⟨hs, hc⟩ := originalMark_angular_cut A c p q a u v hn
  obtain ⟨hz, hz'⟩ := hsupport k _ ha
  have hpow := angular_mul_lt ((mul_pos hl (pow_pos (by norm_num) k)).trans_le hz)
    hc (hz'.resolve_left hk)
  have hlog : Real.log t < 1 - (4 : ℝ)^k / L := by
    rw [abs_of_neg (Real.log_neg ht (hs.trans (by norm_num)))] at hpow
    have hh := (div_lt_iff₀ hL).2 (hpow.trans_eq (mul_comm _ _))
    linarith
  exact (Real.log_lt_iff_lt_exp ht).mp hlog

/-- The opposite hard-angle cuts in the actual added mark give the same
band-dependent mass ceiling, uniformly in the hard legs and marked slot. -/
theorem lowerClock_addedMark_band_mass (d : Data) (A : CollisionData) (c : Constants) :
    ∃ L > (0 : ℝ), ∀ (k : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3),
      0 < invariantMass (total p) → k ≠ 0 → d.angular k (hardDistance p q a) ≠ 0 →
      markedWindow A c p q a ≠ 0 → markedZ c p < Real.exp (1 - (4 : ℝ) ^ k / L) := by
  obtain ⟨l, L, hl, hlL, hsupport⟩ := d.support
  have hL := hl.trans_le hlL
  refine ⟨L, hL, ?_⟩
  intro k p q a hm hk ha hn
  have hne : (hardPairs a).Nonempty := by
    refine ⟨(0, a + 1), ?_⟩
    fin_cases a <;> decide
  obtain ⟨⟨i, j⟩, hij, he⟩ := Finset.exists_mem_eq_inf' hne
    (fun ij => 2 * hardGap p q ij.1 ij.2)
  change hardDistance p q a = 2 * markedAngle p (p i) (q j) at he
  have hj : j ≠ a := (Finset.mem_erase.mp (Finset.mem_product.mp hij).2).1
  have hc := (markedWindow_cuts A c p q a hm hn).oppositeAngle i j hj
  have hcut : 1 < hardDistance p q a * (1 + Real.log (1 / markedZ c p)) := by
    rw [he]
    linarith
  obtain ⟨hz, hz'⟩ := hsupport k _ ha
  have hpow := angular_mul_lt ((mul_pos hl (pow_pos (by norm_num) k)).trans_le hz)
    hcut (hz'.resolve_left hk)
  have hmz : 0 < markedZ c p := mul_pos (vertex_pos c) hm
  rw [one_div, Real.log_inv] at hpow
  have hh := (div_lt_iff₀ hL).2 (hpow.trans_eq (mul_comm _ _))
  exact (Real.log_lt_iff_lt_exp hmz).mp (by linarith)

/-- At small invariant mass only the edge window and the interior adjustment
can contribute to the adjusted pair. This lower bound includes both. -/
theorem lowerClock_pairFraction_lower (A : CollisionData) (c : Constants)
    (P : Four) (hP : P ∈ futureCone) (a b : Angle) (i j : Spins 2) :
    let t := c.G * invariantMass P ^ 2 / c.hbar
    t ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)) →
    pairKernel A c true (boostedRestPair P a) (boostedRestPair P b) i j ≠ 0 →
    min (edgeFloor A t) (1 / 9) ≤ pairFraction a b := by
  intro t ht hn
  let x := pairCos (boostedRestPair P a) (boostedRestPair P b) i j
  let r := (1 - x) / 2
  let d := r * (1 - r)
  let w := t * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  have hd' : d = pairFraction a b := pairFraction_boostedRestPair P hP a b i j
  rw [← hd']
  by_contra! h
  have hx : |x| ≤ 1 := by
    change |pairCos (boostedRestPair P a) (boostedRestPair P b) i j| ≤ 1
    rw [abs_pairCos_boostedRestPair P hP]
    simpa only [mem_sphere_zero_iff_norm.mp a.property, mem_sphere_zero_iff_norm.mp b.property,
      mul_one] using abs_real_inner_le_norm a.val b.val
  have hr : 0 ≤ r ∧ r ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx
    dsimp only [r]
    constructor <;> linarith
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hD : d ≤ 1 / 4 := by dsimp only [d]; nlinarith [sq_nonneg (r - 1 / 2)]
  have hw₀ : t / 2 ≤ w := by
    have hs : (1 / 2 : ℝ) ≤ Real.sqrt (1 - d) := Real.le_sqrt_of_sq_le (by linarith)
    have hw := mul_le_mul_of_nonneg_left hs ht.1.le
    dsimp only [w]
    linarith
  have hw₁ : w ≤ t :=
    mul_le_of_le_one_right ht.1.le (Real.sqrt_le_one.mpr (by linarith))
  have hwp : 0 < w := (half_pos ht.1).trans_le hw₀
  have hwE' : w ≤ A.edge / 2 := hw₁.trans (ht.2.trans (min_le_right _ _))
  have hwE : w ≤ A.edge := hwE'.trans (by linarith [A.small.2.1])
  have hα : A.zeta (w / A.edge) = 1 := by
    have hz : 2 * (w / A.edge) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ A.small.2.1, one_mul]
      linarith
    simp only [CollisionData.zeta, A.step.2.1 _ hz, sub_zero]
  have hvd : v ≤ d / fractionPower := by
    apply div_le_div_of_nonneg_left hd fractionPower_pos
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hfloor := edgeFloor_le_short A ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ hw₀ hw₁
  have hv : v ≤ edgeShort A w := hvd.trans ((div_le_iff₀ fractionPower_pos).2
    ((h.trans_le (min_le_left _ _)).le.trans (hfloor.trans_eq (mul_comm _ _))))
  have hQ := edgeQ_zero A ⟨hwp, hwE⟩ hv
  have hbump : A.bump x = 0 := by
    by_contra hn'
    obtain ⟨hb₁, hb₂⟩ := A.adjustment.2.1 (subset_tsupport A.bump hn')
    have hr₁ : 1 / 6 ≤ r := by dsimp only [r]; linarith
    have hr₂ : r ≤ 1 / 3 := by dsimp only [r]; linarith
    have hlow : (5 / 36 : ℝ) ≤ d := by
      dsimp only [d]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) (show 0 ≤ 5 / 6 - r by linarith)]
    linarith [h.trans_le (min_le_right _ _)]
  apply hn
  unfold pairKernel
  dsimp only
  rw [total_boostedRestPair P hP a]
  let z := 4 * w / v
  let y := hStar * w
  let α := A.zeta (w / A.edge)
  let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
  change (if allScalar i ∧ allScalar j then
    ↑(α * (Real.pi * z * Q + Q ^ 2 * (loopInput t r A.μ A.contact).re) +
      (1 - α) * Real.pi * A.u z : ℝ)
    else treeEntry c (boostedRestPair P a) (boostedRestPair P b) i j / 2 *
      (α * Q * (A.u y / y) + (1 - α) * (A.u z / z) +
        if (true : Bool) ∧ mixedPair i ∧ mixedPair j then A.adjust t * A.bump x else 0 : ℝ)) = 0
  dsimp only [α, Q]
  simp only [hα, ite_eq_left hwE, hQ, hbump,
    sub_self, mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    Complex.ofReal_zero]
  split <;> simp

/-- A nonzero small-invariant-mass pair entry in band `k` forces
`k + 1` to be at most quadratic in the logarithmic mass. -/
theorem lowerClock_pair_band_index (D : Data) (A : CollisionData) (c : Constants) :
    ∃ C ≥ (1 : ℝ), ∀ (k : ℕ) (P : Four) (_hP : P ∈ futureCone) (a b : Angle) (i j : Spins 2),
      let t := c.G * invariantMass P ^ 2 / c.hbar
      t ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)) →
      block D A c (2*k+1) 2 2 (boostedRestPair P a) (boostedRestPair P b) i j ≠ 0 →
      (k : ℝ) + 1 ≤ C * (1 + Real.log (2 / t)) ^ 2 := by
  obtain ⟨l, L, hl, hlL, hs⟩ := D.support
  let K := 9 * L / 4
  let F := |Real.log fractionPower + chiConstant A.χ|
  let C := (|Real.log K| + 2 + F) / Real.log 4
  have hK : 0 < K := by dsimp only [K]; positivity [hl.trans_le hlL]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := div_nonneg (by dsimp only [F]; positivity) hlog4.le
  refine ⟨C + 1, by linarith, ?_⟩
  intro k P hP a b i j t ht hn
  let J := Real.log (2 / t)
  have hJ : 0 ≤ J := Real.log_nonneg ((le_div_iff₀ ht.1).2
    (by linarith [ht.2.trans (min_le_left _ _)]))
  have hJ1 : 1 ≤ (1 + J)^2 := by nlinarith
  have hkbound : (k : ℝ) ≤ C * (1 + J)^2 := by
    by_cases hk : k = 0
    · subst k
      simpa only [Nat.cast_zero] using mul_nonneg hC (sq_nonneg (1 + J))
    rw [block_original] at hn
    change ((D.angular k (pairDistance _ _ i j) : ℝ) : ℂ) * pairKernel A c true _ _ i j ≠ 0 at hn
    have ha : D.angular k (pairDistance (boostedRestPair P a) (boostedRestPair P b) i j) ≠ 0 :=
      fun hz => hn (by rw [hz, Complex.ofReal_zero, zero_mul])
    have hupper := ((hs k _ ha).2.resolve_left hk)
    rw [pairDistance_boostedRestPair P hP] at hupper
    have hedge := lowerClock_pairFraction_lower A c P hP a b i j ht (right_ne_zero_of_mul hn)
    let η := edgeFloor A t
    have hη : 0 < η := edgeFloor_pos A t
    have hη₁ : η ≤ 1 := min_le_left _ _
    have hlower : η / 9 ≤ pairFraction a b := (le_min (by linarith) (by linarith)).trans hedge
    have hp : 0 < (4 : ℝ)^k := by positivity
    have hb : (4 : ℝ)^k ≤ K * η⁻¹ := by
      have h := (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 4)).trans hupper)
        hp.le)
      have h' : 4 * (η / 9) * (4 : ℝ)^k ≤ L := by
        simpa only [dyad, inv_pow, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] using h
      rw [mul_comm K, ← div_eq_inv_mul, le_div_iff₀ hη]
      dsimp only [K]
      linarith
    have hlog := Real.log_le_log hp hb
    rw [Real.log_pow, Real.log_mul hK.ne' (inv_ne_zero hη.ne')] at hlog
    have hfloor : Real.log η⁻¹ ≤ 2 * J ^ 2 + F := edgeFloor_log_le A t
    have hlog' : (k : ℝ) * Real.log 4 ≤ |Real.log K| + 2 * J ^ 2 + F := by
      linarith [le_abs_self (Real.log K)]
    have hfactor : |Real.log K| + 2 * J ^ 2 + F ≤
        (|Real.log K| + 2 + F) * (1 + J) ^ 2 := by
      have hJ2 : J ^ 2 ≤ (1 + J)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hJ1
        (show 0 ≤ |Real.log K| + F by dsimp only [F]; positivity)]
    apply (le_div_iff₀ hlog4).2 at hlog'
    exact hlog'.trans ((div_le_div_of_nonneg_right hfactor hlog4.le).trans_eq (by
      dsimp only [C]
      ring))
  nlinarith

/-- A marked angular ceiling makes the mass times any fixed logarithmic
power summable, even after taking the square root of a squared row bound. -/
theorem lowerClock_marked_band_envelope (L : ℝ) (hL : 0 < L) (b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : ℕ) {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      (k = 0 ∨ t < Real.exp (1 - (4 : ℝ)^k / L)) →
      t * (1 + |Real.log t|)^b ≤ C / ((k : ℝ) + 1)^4 := by
  let M := max 1 L
  let H : ℝ := 2^(b+4) * (Nat.factorial (b+4) : ℝ) * Real.sqrt (2 * Real.exp 1)
  have hM : 1 ≤ M := le_max_left _ _
  have hC : 0 ≤ M^4 * H := by dsimp only [H]; positivity
  refine ⟨M^4 * H, hC, ?_⟩
  intro k t ht hband
  let J := 1 + |Real.log t|
  let G := 1 + Real.log (2 / t)
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [abs_nonneg (Real.log t)]
  have hJG : J ≤ G := by
    dsimp only [J, G]
    rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2), Real.log_div (by norm_num) ht.1.ne']
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hkpow (n : ℕ) : (n : ℝ) + 1 ≤ (4 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n hn =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk : (k : ℝ) + 1 ≤ M * J := by
    rcases hband with rfl | hband
    · simp only [Nat.cast_zero, zero_add]
      simpa only [one_mul] using mul_le_mul hM hJ zero_le_one (zero_le_one.trans hM)
    · have hlog := (Real.log_lt_iff_lt_exp ht.1).2 hband
      have hdiv : (4 : ℝ)^k / L ≤ J := by
        dsimp only [J]
        linarith [neg_le_abs (Real.log t)]
      calc
        _ ≤ (4 : ℝ)^k := hkpow k
        _ ≤ J * L := (div_le_iff₀ hL).1 hdiv
        _ ≤ M * J := by
          rw [mul_comm J L]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hJ)
  apply (le_div_iff₀ (by positivity : 0 < ((k : ℝ) + 1)^4)).2
  have hJ₀ := zero_le_one.trans hJ
  calc
    _ ≤ (t * J^b) * (M * J)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk _)
        (mul_nonneg ht.1.le (pow_nonneg hJ₀ _))
    _ = M^4 * (Real.sqrt t * (Real.sqrt t * J^(b+4))) := by
      rw [pow_add]
      nth_rw 1 [← Real.sq_sqrt ht.1.le]
      ring
    _ ≤ M^4 * (Real.sqrt t * (Real.sqrt t * G^(b+4))) := by
      gcongr
    _ ≤ M^4 * H := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ Real.sqrt t * H := mul_le_mul_of_nonneg_left
          (sqrt_mul_one_add_log_two_div_pow_le ht (b+4)) (Real.sqrt_nonneg _)
        _ ≤ H := mul_le_of_le_one_left (by dsimp only [H]; positivity) (Real.sqrt_le_one.mpr ht.2)

end QG.Scalar.Scattering
