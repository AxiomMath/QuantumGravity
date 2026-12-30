import QG.Scalar.Fields.Returns.Outgoing.UpperHighReserveCompression
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockNumberTransport
import QG.Scalar.Scattering.Collision.Occupation.Triple

/-! The compression part of the rapid upper insertion energy commutator. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical RadialDelay LogMass UpperClock Scattering QG.Spectral
open private cellEnergy_commutes_number from QG.Scalar.Fields.Returns.Outgoing.UpperHighReserveCompression
open private boundedSmul from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {X : Op x.H}

private theorem pow_mul_exp_neg_le_factorial (q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ q * Real.exp (-t) ≤ (q.factorial : ℝ) := by
  have h := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos q)).mp
    (Real.pow_div_factorial_le_exp t ht q)
  calc
    _ ≤ (Real.exp t * (q.factorial : ℝ)) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private theorem upperEdge_nonneg (M : UpperMesh) (i : ℕ) : 0 ≤ M.edge i :=
  M.low.le.trans (M.first ▸ M.ordered.monotone (Nat.zero_le i))

private theorem upperWidth_rapid (M : UpperMesh) (q : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ i,
      (1 + M.edge (i + 1)) ^ q * (M.edge (i + 1) - M.edge i) ≤ B := by
  obtain ⟨I, hI⟩ := eventually_atTop.mp M.fineWidth
  let U := M.edge (I + 1)
  refine ⟨(q.factorial : ℝ) + (1 + U) ^ q * U, by positivity [upperEdge_nonneg M (I + 1)], ?_⟩
  intro i
  let u := M.edge (i + 1)
  have hu : 0 ≤ u := upperEdge_nonneg M (i + 1)
  have hU : 0 ≤ U := upperEdge_nonneg M (I + 1)
  by_cases hi : I ≤ i
  · have hpow : 1 + u ≤ (1 + u) ^ 501 := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (show 1 ≤ 1 + u by linarith) (show 1 ≤ (501 : ℕ) by decide)
    have hexp : 1 + u ≤ Real.exp ((1 + u) ^ 501) :=
      hpow.trans (by
        simpa using Real.pow_div_factorial_le_exp ((1 + u) ^ 501) (by positivity) 1)
    have hw : u - M.edge i ≤ Real.exp (-(1 + u)) :=
      (hI i hi).trans (Real.exp_le_exp.mpr (neg_le_neg hexp))
    calc
      _ ≤ (1 + u) ^ q * Real.exp (-(1 + u)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (q.factorial : ℝ) := pow_mul_exp_neg_le_factorial q (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have huU : u ≤ U := M.ordered.monotone (by omega)
    have hw : u - M.edge i ≤ U :=
      (sub_le_self _ (upperEdge_nonneg M i)).trans huU
    calc
      _ ≤ (1 + U) ^ q * U :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) q) hw
          (sub_nonneg.mpr (M.ordered.monotone (Nat.le_succ i))) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem upperEnergy_eq_if (x : Realized c) (M : UpperMesh) (i : ℕ) :
    rareReturnUpperCellEnergy x M i =
      x.F.energy.bounded (fun e => if e ∈ cellEvent c M i then (e : ℂ) else 0) := by
  unfold rareReturnUpperCellEnergy
  apply congrArg x.F.energy.bounded
  funext e
  by_cases he : e ∈ cellEvent c M i <;> simp [he, freq]

private theorem upperCompression_number
    (d : Design c M) (V : CellReserve.Data x M ϑ) (F : CellFrame.Data x M X) (i n : ℕ) :
    Commute (compress d V F i) (CellFrame.numberAt x n) := by
  obtain ⟨hP, hL⟩ := upperCompression_count (d := d) (V := V) F i _
    (measurableSet_singleton (n : ℝ))
  exact ((Commute.one_left _).sub_left hL).mul_left ((Commute.one_left _).sub_left hP)

private theorem numberAt_idempotent (x : Realized c) (n : ℕ) :
    CellFrame.numberAt x n * CellFrame.numberAt x n = CellFrame.numberAt x n := by
  change x.F.number.P {(n : ℝ)} * x.F.number.P {(n : ℝ)} = _
  rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  rfl

private theorem numberAt_norm_le_one (x : Realized c) (n : ℕ) :
    ‖CellFrame.numberAt x n‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨numberAt_idempotent x n, x.F.number.symm _ (measurableSet_singleton _)⟩

private theorem lowCount_price {b : ℝ} (hb : 1 ≤ b) {n : ℕ} (hn : n ≤ max 4 ⌊b ^ 4⌋₊) :
    1 + (n : ℝ) ≤ 5 * b ^ 4 := by
  have hb4 : 1 ≤ b ^ 4 := one_le_pow₀ hb
  rcases le_max_iff.mp hn with hn | hn
  · have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
    linarith
  · have hn' : (n : ℝ) ≤ (⌊b ^ 4⌋₊ : ℝ) := by exact_mod_cast hn
    have hfloor : (⌊b ^ 4⌋₊ : ℝ) ≤ b ^ 4 := Nat.floor_le (by positivity)
    linarith

private theorem largeCount_price (j m : ℕ) :
    (1 + ((m + 4 : ℕ) : ℝ)) ^ j * Real.exp (-(m : ℝ) ^ 2) ≤
      5 ^ j * (Real.exp 1 * (j.factorial : ℝ)) := by
  let t : ℝ := 1 + (m : ℝ)
  have ht : 0 ≤ t := by positivity [show 0 ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hn : 1 + ((m + 4 : ℕ) : ℝ) ≤ 5 * t := by
    push_cast
    dsimp [t]
    linarith [show 0 ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (show m ≤ m ^ 2 by
      rcases m with _ | m
      · simp
      · have h : 1 ≤ m + 1 := by omega
        simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (m + 1) h)
  have he : Real.exp (-(m : ℝ) ^ 2) ≤ Real.exp 1 * Real.exp (-t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [t]
    linarith
  calc
    _ ≤ (5 * t) ^ j * (Real.exp 1 * Real.exp (-t)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hn j) he (Real.exp_nonneg _) (by positivity)
    _ = (5 : ℝ) ^ j * (Real.exp 1 * (t ^ j * Real.exp (-t))) := by rw [mul_pow]; ring
    _ ≤ _ := by
      gcongr
      exact pow_mul_exp_neg_le_factorial j ht

set_option maxHeartbeats 600000 in
private theorem upperCompression_weighted_sector
    (d : Design c M) (V : CellReserve.Data x M ϑ) (F : CellFrame.Data x M X) (k j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ i n,
      let A := rareReturnUpperCellEnergy x M i
      let D := compress d V F i
      ‖(A * D - D * A) * CellFrame.numberAt x n‖ ≤
        (K * ((1 + M.edge (i + 1)) ^ k)⁻¹) * ((1 + (n : ℝ)) ^ j)⁻¹ := by
  obtain ⟨B, hB, hwidth⟩ := upperWidth_rapid M (k + 4 * j)
  obtain ⟨B', hB', hwidth'⟩ := upperWidth_rapid M (2 * k)
  let L := c.mass * B * 5 ^ j
  let H := (2 * c.mass ^ 2) * B' * (5 ^ (2 * j) * (Real.exp 1 * ((2 * j).factorial : ℝ)))
  let K := max L (Real.sqrt H)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := (Real.sqrt_nonneg H).trans (le_max_right _ _)
  refine ⟨K, hK, fun i n => ?_⟩
  let b := 1 + M.edge (i + 1)
  let w := M.edge (i + 1) - M.edge i
  let A := rareReturnUpperCellEnergy x M i
  let D := compress d V F i
  let r := ‖(A * D - D * A) * CellFrame.numberAt x n‖
  let p := 1 + (n : ℝ)
  have hb : 1 ≤ b := le_add_of_nonneg_right (upperEdge_nonneg M (i + 1))
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hp : 0 < p := by dsimp [p]; positivity
  have hw : 0 ≤ w := sub_nonneg.mpr (M.ordered.monotone (Nat.le_succ i))
  have hc : 0 ≤ c.mass := (planck_pos c).le
  have hr : 0 ≤ r := norm_nonneg _
  have hmid : r ≤ c.mass * w := by
    calc
      _ ≤ ‖A * D - D * A‖ * ‖CellFrame.numberAt x n‖ := norm_mul_le _ _
      _ ≤ ‖A * D - D * A‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (numberAt_norm_le_one x n)
      _ ≤ c.mass * w * ‖D‖ :=
        rareReturn_upperCellEnergy_commutator i D (compress_cell_commute F i)
      _ ≤ c.mass * w := mul_le_of_le_one_right (mul_nonneg hc hw)
        (upper_compress_norm_le_one d V F i)
  change r ≤ (K * (b ^ k)⁻¹) * (p ^ j)⁻¹
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hn : n ≤ max 4 ⌊b ^ 4⌋₊
  · have hlow : p ^ j ≤ (5 * b ^ 4) ^ j :=
      pow_le_pow_left₀ hp.le (lowCount_price hb hn) j
    calc
      r * (b ^ k * p ^ j) ≤ (c.mass * w) * (b ^ k * (5 * b ^ 4) ^ j) :=
        mul_le_mul hmid (mul_le_mul_of_nonneg_left hlow (by positivity))
          (by positivity) (mul_nonneg hc hw)
      _ = (c.mass * 5 ^ j) * (b ^ (k + 4 * j) * w) := by
        rw [mul_pow, ← pow_mul, pow_add]
        ring
      _ ≤ L := by
        dsimp [L]
        rw [mul_right_comm c.mass B]
        exact mul_le_mul_of_nonneg_left (hwidth i) (by positivity)
      _ ≤ K := le_max_left _ _
  · have hgt : max 4 ⌊b ^ 4⌋₊ < n := lt_of_not_ge hn
    have hn4 : 4 < n := (le_max_left _ _).trans_lt hgt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    have hHigh : r ≤ 2 * c.mass * Real.exp (-(m : ℝ) ^ 2) := by
      dsimp only [r, A, D]
      rw [hm, upperEnergy_eq_if]
      exact upper_compress_high_energy_commutator d V F i m (hm ▸ hn4)
        (hm ▸ (le_max_right _ _).trans_lt hgt)
    have hrsq : r ^ 2 ≤ (c.mass * w) * (2 * c.mass * Real.exp (-(m : ℝ) ^ 2)) :=
      (pow_two r).symm ▸ mul_le_mul hmid hHigh hr (mul_nonneg hc hw)
    have hpExp : p ^ (2 * j) * Real.exp (-(m : ℝ) ^ 2) ≤
        5 ^ (2 * j) * (Real.exp 1 * ((2 * j).factorial : ℝ)) := by
      dsimp only [p]
      rw [hm]
      exact largeCount_price (2 * j) m
    apply le_trans ?_ (le_max_right L _)
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg H)).mp
    rw [Real.sq_sqrt hH]
    calc
      (r * (b ^ k * p ^ j)) ^ 2 ≤
          ((c.mass * w) * (2 * c.mass * Real.exp (-(m : ℝ) ^ 2))) * (b ^ k * p ^ j) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hrsq (sq_nonneg _)
      _ = (2 * c.mass ^ 2) * ((b ^ (2 * k) * w) *
          (p ^ (2 * j) * Real.exp (-(m : ℝ) ^ 2))) := by
        simp only [mul_pow, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm j 2]
        ring
      _ ≤ H := by
        dsimp only [H]
        rw [mul_assoc (2 * c.mass ^ 2)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (hwidth' i) hpExp (by positivity) hB'

private theorem inverseNumber_on_numberAt (x : Realized c) (j n : ℕ) (v : x.H.E) :
    ‖CellFrame.numberAt x n (x.F.number.bounded (closingInverseNumberSymbol j) v)‖ =
      ((1 + (n : ℝ)) ^ j)⁻¹ * ‖CellFrame.numberAt x n v‖ := by
  let s : Set ℝ := {(n : ℝ)}
  let f := closingInverseNumberSymbol j
  have hs : MeasurableSet s := measurableSet_singleton _
  have hsym : ind s * f = f (n : ℝ) • ind s := by
    funext e
    by_cases he : e = (n : ℝ)
    · subst e
      simp [s, ind]
    · simp [s, ind, he]
  change ‖x.F.number.P s (x.F.number.bounded f v)‖ = _ * ‖x.F.number.P s v‖
  rw [← boundedInd _ hs, boundedMul _ (indBB hs) (closingInverseNumberSymbol_borel j),
    hsym, boundedSmul _ _ (indBB hs), norm_smul]
  dsimp only [f]
  rw [closingInverseNumberSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

private theorem upper_count_weight_of_sectors (T : Op x.H) (j : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ n, Commute T (CellFrame.numberAt x n))
    (hsector : ∀ n, ‖T * CellFrame.numberAt x n‖ ≤ C * ((1 + (n : ℝ)) ^ j)⁻¹)
    (v : x.H.E) :
    ‖T v‖ ≤ C * ‖x.F.number.bounded (closingInverseNumberSymbol j) v‖ := by
  let z := x.F.number.bounded (closingInverseNumberSymbol j) v
  have hproject (u : x.H.E) :
      HasSum (fun n => ‖CellFrame.numberAt x n u‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [CellFrame.numberAt, sectorInner_projected] using
      fock_sector_diagonal_hasSum x.F u
  have hbound (n : ℕ) :
      ‖CellFrame.numberAt x n (T v)‖ ≤ C * ‖CellFrame.numberAt x n z‖ := by
    let P := CellFrame.numberAt x n
    have he : P (T v) = (T * P) v := DFunLike.congr_fun (hT n).symm.eq v
    have hid : (T * P) * P = T * P := by rw [mul_assoc, numberAt_idempotent x n]
    have hrestricted : ‖(T * P) v‖ ≤ ‖T * P‖ * ‖P v‖ := by
      rw [← DFunLike.congr_fun hid v]
      exact (T * P).le_opNorm (P v)
    change ‖P (T v)‖ ≤ C * ‖P z‖
    rw [he]
    change ‖(T * P) v‖ ≤ C * ‖CellFrame.numberAt x n z‖
    dsimp only [z]
    rw [inverseNumber_on_numberAt, ← mul_assoc]
    exact hrestricted.trans (mul_le_mul_of_nonneg_right (hsector n) (norm_nonneg _))
  have hu := hproject (T v)
  have hz := (hproject z).mul_left (C ^ 2)
  have hsq := hu.summable.tsum_le_tsum (fun n => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2) hz.summable
  rw [hu.tsum_eq, hz.tsum_eq, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

set_option maxHeartbeats 600000 in
/-- The actual compression commutator has any fixed inverse power of the
cell ceiling and of the original Fock occupation, uniformly in all cells
and vectors. The occupation weight is the bounded inverse-number symbol
on the original physical number resolution. -/
theorem rareReturn_outgoing_upper_compression_width
    (d : Design c M) (V : CellReserve.Data x M ϑ) (F : CellFrame.Data x M X) (k j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (i : ℕ) (v : x.H.E),
      let A := rareReturnUpperCellEnergy x M i
      let D := compress d V F i
      ‖(A * D - D * A) v‖ ≤ K * ((1 + M.edge (i + 1)) ^ k)⁻¹ *
        ‖x.F.number.bounded (closingInverseNumberSymbol j) v‖ := by
  obtain ⟨K, hK, hsector⟩ := upperCompression_weighted_sector d V F k j
  refine ⟨K, hK, fun i v => ?_⟩
  let A := rareReturnUpperCellEnergy x M i
  let D := compress d V F i
  let C := K * ((1 + M.edge (i + 1)) ^ k)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity [upperEdge_nonneg M (i + 1)]
  refine upper_count_weight_of_sectors (A * D - D * A) j hC (fun n => ?_) (hsector i) v
  have hA : Commute A (CellFrame.numberAt x n) := by
    dsimp only [A]
    rw [upperEnergy_eq_if]
    exact cellEnergy_commutes_number x M i n
  have hD : Commute D (CellFrame.numberAt x n) := upperCompression_number d V F i n
  exact (hA.mul_left hD).sub_left (hD.mul_left hA)

/-- The same estimate in the canonical inverse-number notation. -/
theorem rareReturn_outgoing_upper_compression_width_closingInverseNumber
    (d : Design c M) (V : CellReserve.Data x M ϑ) (F : CellFrame.Data x M X)
    (S : Boson.Sectors x.H) (hF : x.F = S.fock c.hbar) (k j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (i : ℕ) (v : x.H.E),
      let A := rareReturnUpperCellEnergy x M i
      let D := compress d V F i
      ‖(A * D - D * A) v‖ ≤ K * ((1 + M.edge (i + 1)) ^ k)⁻¹ *
        ‖closingInverseNumber S c.hbar j v‖ := by
  obtain ⟨K, hK, h⟩ := rareReturn_outgoing_upper_compression_width d V F k j
  refine ⟨K, hK, fun i v => ?_⟩
  simpa only [show x.F.number = (S.fock c.hbar).number from congrArg ScalarModel.Fock.number hF,
    closingInverseNumber] using h i v

end QG.Scalar.Fields
