import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyad

/-! The stage price for the paired rows and the two gate multipliers,
and the resulting bounded-energy estimate for the colour generator. -/

noncomputable section

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition Canonical.RadialDelay
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private trialSoftSymbol_borel trialSoftSymbol_bound
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

variable {c : Constants}

private def BandKernel.pairedPrice {j : ℕ} (P : BandKernel c j) : ℝ :=
  2 * trialAnnularRowPrice (allowance c j) (P.o + 2) (P.i + 2)
    (trialCartesianSpinPrice P.o P.i (width j) P.C)

private theorem BandKernel.pairedPrice_nonneg {j : ℕ} (P : BandKernel c j) :
    0 ≤ P.pairedPrice := by
  unfold BandKernel.pairedPrice trialAnnularRowPrice
  exact mul_nonneg (by norm_num)
    (mul_nonneg (Real.sqrt_nonneg _) (trialCartesianSpinPrice_nonneg _ _ _ _))

/-- The total price in the unit band, including the two laboratory gate factors. -/
def price (F : Table c) (j : ℕ) : ℝ :=
  ((j : ℝ)^128)^2 * ((F j).map BandKernel.pairedPrice).sum

private theorem price_nonneg (F : Table c) (j : ℕ) : 0 ≤ price F j := by
  apply mul_nonneg (sq_nonneg _)
  apply List.sum_nonneg
  intro a ha
  obtain ⟨P, _, rfl⟩ := List.mem_map.mp ha
  exact P.pairedPrice_nonneg

variable (x : Realized c) (W : Windows) (start D : ℝ)

private theorem gate_norm_le (d : ℕ) :
    ‖gate x W start D d‖ ≤ (W.stage (2^d) : ℝ)^128 := by
  unfold gate
  exact boundedNorm _ (trialSoftSymbol_borel (by positivity)) (by positivity)
    (trialSoftSymbol_bound (by positivity))

private theorem BandKernel.lab_norm_le {j : ℕ} (P : BandKernel c j) (d : ℕ) :
    ‖P.lab x d‖ ≤ P.pairedPrice :=
  (carryBound _ _).trans <|
    trialPairedWindowedFockRow_norm_le x (unitBand_measurable j) (width_pos j).le
      P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j)
      (countSwitch c j) (countSwitch_le c j)

private theorem BandKernel.entry_norm_le (d : ℕ) (P : BandKernel c (W.stage (2^d))) :
    ‖P.entry x W start D d‖ ≤ ((2 : ℝ)^d)^2 * (((W.stage (2^d) : ℝ)^128)^2 * P.pairedPrice) := by
  let G := gate x W start D d
  let T := P.lab x d
  let g := (W.stage (2^d) : ℝ)^128
  have hG : ‖G‖ ≤ g := gate_norm_le x W start D d
  have hT : ‖T‖ ≤ P.pairedPrice := P.lab_norm_le x d
  have hGT : ‖G * T‖ ≤ g * P.pairedPrice :=
    (norm_mul_le G T).trans (mul_le_mul hG hT (norm_nonneg _) ((norm_nonneg G).trans hG))
  have hGTG : ‖G * T * G‖ ≤ g^2 * P.pairedPrice := by
    calc
      _ ≤ ‖G * T‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ (g * P.pairedPrice) * g :=
        mul_le_mul hGT hG (norm_nonneg _) ((norm_nonneg (G * T)).trans hGT)
      _ = _ := by ring
  rw [BandKernel.entry, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hGTG (sq_nonneg _)

private theorem atScale_norm_le (d : ℕ) (ps : List (BandKernel c (W.stage (2^d)))) :
    ‖atScale x W start D d ps‖ ≤
      ((2 : ℝ)^d)^2 * (((W.stage (2^d) : ℝ)^128)^2 * (ps.map BandKernel.pairedPrice).sum) := by
  induction ps with
  | nil => simp [atScale]
  | cons P ps ih =>
    rw [atScale, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans
      ((add_le_add (P.entry_norm_le x W start D d) ih).trans_eq (by ring))

theorem dyad_bound (first : ℕ) (F : Table c) (d : ℕ) :
    ‖dyad x W start D first F d‖ ≤ ((2 : ℝ)^d)^2 * price F (W.stage (2^d)) := by
  by_cases hd : first ≤ d
  · rw [dyad, ite_eq_left hd]
    exact atScale_norm_le x W start D d (F (W.stage (2^d)))
  · rw [dyad, ite_eq_right hd, norm_zero]
    exact mul_nonneg (sq_nonneg _) (price_nonneg F _)

/-- On each bounded-energy vector the exact colour generator is the finite
prefix, with a norm bound uniform over all vectors of that energy. -/
theorem dyad_generator (first : ℕ) (F : Table c) {i : ℕ}
    (A : Colour (dyad x W start D first F) i)
    (hcost : ∀ d ≥ first, price F (W.stage (2^d)) ≤ (2 : ℝ)^d)
    (_hl : ∀ d ≥ first, Late c W d) (b : ℝ) (hb : 0 ≤ b)
    (v : x.H.E) (hv : boundedEnergy x b v) :
    ∃ w, Graph A.spectrum.operator v w ∧ ‖w‖ ≤ 4096 * (1 + b)^16 * ‖v‖ := by
  obtain ⟨m, hm, hscale, hpast⟩ := past_of_boundedEnergy x i b hb
  let D' := m*m-1
  let K := dyad x W start D first F
  have hK (d : ℕ) (hd : d ∈ dyads i m) : ‖K d‖ ≤ ((2 : ℝ)^D')^3 := by
    by_cases ha : first ≤ d
    · have hle : d ≤ D' := Nat.le_sub_one_of_lt (Nat.sqrt_lt.mp (mem_dyads.mp hd).1)
      have hpow : (2 : ℝ)^d ≤ (2 : ℝ)^D' := pow_le_pow_right₀ (by norm_num) hle
      calc
        _ ≤ ((2 : ℝ)^d)^2 * price F (W.stage (2^d)) := dyad_bound x W start D first F d
        _ ≤ ((2 : ℝ)^d)^3 := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (hcost d ha) (sq_nonneg _)
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hpow 3
    · change ‖dyad x W start D first F d‖ ≤ _
      rw [dyad, ite_eq_right ha, norm_zero]
      positivity
  have hm₀ : 1 ≤ m*m := (by omega : 1 ≤ m).trans (Nat.le_mul_self m)
  have hCount : (dyads i m).card ≤ 2^D' := by
    calc
      _ ≤ m*m := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
      _ = D'+1 := (Nat.sub_add_cancel hm₀).symm
      _ ≤ _ := Nat.lt_two_pow_self
  have hCount' : ((dyads i m).card : ℝ) ≤ (2 : ℝ)^D' := by exact_mod_cast hCount
  have hCap : ((2 : ℝ)^D')^4 ≤ 4096 * (1 + b)^16 := calc
    _ ≤ (8 * (1 + b)^4)^4 := pow_le_pow_left₀ (by positivity) hscale 4
    _ = _ := by ring
  have hnorm : ‖generator K i m‖ ≤ 4096 * (1 + b)^16 := calc
    _ ≤ ∑ d ∈ dyads i m, ‖K d‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ dyads i m, ((2 : ℝ)^D')^3 := Finset.sum_le_sum hK
    _ = ((dyads i m).card : ℝ) * ((2 : ℝ)^D')^3 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ)^D' * ((2 : ℝ)^D')^3 := mul_le_mul_of_nonneg_right hCount' (by positivity)
    _ = ((2 : ℝ)^D')^4 := (pow_succ' _ 3).symm
    _ ≤ _ := hCap
  refine ⟨generator K i m v, (A.graph m v _ (hpast m le_rfl v hv)).2 rfl, ?_⟩
  exact ((generator K i m).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

end QG.Scalar.Scattering.ParticleCalibration
