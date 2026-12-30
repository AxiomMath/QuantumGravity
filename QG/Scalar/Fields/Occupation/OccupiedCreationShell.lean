import QG.Scalar.Fields.Occupation.OccupiedCreationReadback

/-! Fixed-shell bounds for supplying the canonical coefficient to the anchor. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson TensorTests Scattering
open private weightTerm weightTerm_bounds radius scale radialTerm rho_zero
  summable_radialTerm weight_eq from QG.Boson.Dyadic
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private trialEinsteinCubicCoefficient_bound trialEinsteinCubicBound_pos
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

private theorem shellWeight_le (cut : ShearCut) (k : Shell 3) (j : ℕ) :
    weightTerm cut k j ≤ cut.weight k := by
  rcases (Real.sqrt_nonneg (∑ i, ‖k i‖ ^ 2)).eq_or_lt with hz | hp
  · have hr : radius k = 0 := hz.symm
    simp only [weightTerm, radialTerm, hr, mul_zero, rho_zero, zero_mul]
    exact (weight_bounds cut k).1
  · have hs := (summable_radialTerm cut hp).of_nonneg_of_le
      (fun i => (weightTerm_bounds cut k i).1) (fun i => (weightTerm_bounds cut k i).2)
    rw [weight_eq]
    exact hs.le_tsum j fun i _ => (weightTerm_bounds cut k i).1

/-- Reuse the full cutoff's radial majorant on each coordinate. The
constant is independent of the cut, absolute shell, momenta and spins. -/
theorem cubicLabWhiteShell_majorant (c : Constants) :
    ∃ B : ℝ, 0 < B ∧ ∀ (cut : ShearCut) j (k : Shell 3) (a : Spins 3) (i : Fin 3),
      ‖cubicLabWhiteShell c cut j k a‖ ≤ B * shellMajorant cut.first (k i) := by
  obtain ⟨D, hD, hDcut⟩ := dyadic_bound
  obtain ⟨B, hB, hbound⟩ := WhiteSymbol.scaledSymbol_bound c (trialEinsteinCubicBound_pos c)
    hD (trialEinsteinCubicCoefficient_bound c) hDcut
  refine ⟨B, hB, fun cut j k a i => ?_⟩
  by_cases hj : cut.first ≤ j
  · have hleg : 0 ≤ legScale c k := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    refine le_trans ?_ (hbound cut k a i)
    rw [cubicLabWhiteShell, ite_eq_left hj, WhiteSymbol.scaledSymbol, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (weightTerm_bounds cut k _).1 hleg),
      Real.norm_of_nonneg (mul_nonneg (weight_bounds cut k).1 hleg)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (shellWeight_le cut k _) hleg)
      (norm_nonneg _)
  · simpa only [cubicLabWhiteShell, ite_eq_right hj, norm_zero] using
      mul_nonneg hB.le (shellMajorant_nonneg cut.first (k i))

/-- The white coefficient can be tested in the Cartesian plane with
three arbitrary physical one-particle L² amplitudes. -/
theorem cubicLabWhiteShell_plane_integrable (c : Constants) (cut : ShearCut) (j : ℕ)
    (u : Fin 3 → Amp) (hu : ∀ l, Amplitude (u l)) :
    Integrable (cubicPlaneContraction (cubicLabWhiteShell c cut j) u)
      (volume : Measure (Space3 × Space3)) := by
  obtain ⟨B, _, hB⟩ := cubicLabWhiteShell_majorant c
  have hM : MemLp (fun x => B * shellMajorant cut.first x) 2 (volume : Measure Space3) :=
    (shellMajorant_mem cut.first).const_mul B
  unfold cubicPlaneContraction
  refine integrable_finsetSum _ fun a _ => ?_
  have he : (fun p : Space3 × Space3 =>
      cubicLabWhiteShell c cut j (planeTriple p) a * ∏ l, u l (planeTriple p l) (a l)) =
      spinTriple (a 0) (a 1) (a 2) (fun k => cubicLabWhiteShell c cut j k a) (u 0) (u 1) (u 2) := by
    funext p
    simp only [spinTriple, Fin.prod_univ_three, mul_assoc]
    rfl
  rw [he]
  exact spinTriple_integrable (a 0) (a 1) (a 2) (cubicLabWhiteShell_measurable c cut j a) hM
    (fun k => hB cut j k a 1) (hu 0) (hu 1) (hu 2)

private theorem shellWeight_legLower (cut : ShearCut) (k : Shell 3) (j : ℕ)
    (h : weightTerm cut k j ≠ 0) (i : Fin 3) :
    1 < (scale cut j * Real.sqrt (Real.log (2 + scale cut j))) * ‖k i‖ := by
  by_contra! hl
  have he : (∏ l, cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖k l‖)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (cut.step.2.1 _ hl)
  exact h (by rw [weightTerm, he, mul_zero])

/-- Each fixed-shell coefficient is bounded at every momentum, including
the points at which the exact leg cutoff vanishes. -/
theorem cubicLabWhiteShell_bounded (c : Constants) (cut : ShearCut) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k a, ‖cubicLabWhiteShell c cut j k a‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := cubicLabWhiteShell_majorant c
  let R := scale cut (j - cut.first) * Real.sqrt (Real.log (2 + scale cut (j - cut.first)))
  have hR : 0 ≤ R := by unfold R scale; positivity
  refine ⟨B * R, mul_nonneg hB.le hR, fun k a => ?_⟩
  by_cases hj : cut.first ≤ j
  · by_cases hw : weightTerm cut k (j - cut.first) = 0
    · simp [cubicLabWhiteShell, hj, hw, mul_nonneg hB.le hR]
    have hl : 1 < R * ‖k 0‖ := shellWeight_legLower cut k _ hw 0
    have hn : 0 < ‖k 0‖ := by
      by_contra! hn
      have hz : ‖k 0‖ = 0 := le_antisymm hn (norm_nonneg _)
      rw [hz, mul_zero] at hl
      exact (not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 1)) hl
    apply (hbound cut j k a 0).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    unfold shellMajorant
    split_ifs
    · exact (div_le_iff₀ hn).mpr hl.le
    · exact hR
  · simp [cubicLabWhiteShell, hj, mul_nonneg hB.le hR]

theorem cubicDimensionlessCreation_measurable (c : Constants) (cut : ShearCut) (j : ℕ)
    (a : Spins 3) : Measurable (fun k => cubicDimensionlessCreation c cut j k a) :=
  measurable_const.mul ((cubicLabCreation_measurable c cut j a).comp (measurable_const_smul _))

theorem cubicDimensionlessCreation_bounded (c : Constants) (cut : ShearCut) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k a, ‖cubicDimensionlessCreation c cut j k a‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := cubicLabWhiteShell_bounded c cut j
  let S := (Fintype.card (Spins 3) : ℝ) * B
  let σ := anchorShellScale j
  have hs : 0 ≤ σ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (anchorShellScale_pos j).le _
  refine ⟨σ ^ (1 / 2 : ℝ) * S, mul_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hB), fun k a => ?_⟩
  rw [cubicDimensionlessCreation, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  unfold cubicLabCreation cubicProjectSpins cubicLabCreationRaw
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Spins 3, B := Finset.sum_le_sum fun b _ => by
      simp only [norm_mul, norm_prod]
      have hphase : ∀ i, ‖cubicCreationPhase (b i)‖ = 1 := by
        intro i
        unfold cubicCreationPhase
        split_ifs <;> simp
      rw [Finset.prod_congr rfl (fun i _ => hphase i), Finset.prod_const_one, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => norm_nonneg _) (fun i _ => cubicScreenCoordinate_norm_le _ _ _))).trans (hb _ _)
    _ = S := by simp [S]

/-- Supply the actual canonical coefficient for the checked regularizer
given its compact annular extension gate. -/
def canonicalCubicShellInput (c : Constants) (cut : ShearCut) (j : ℕ)
    (gate : Shell 3 → ℂ) (hg : Measurable gate) (hb : ∀ k, ‖gate k‖ ≤ 1) (R : ℝ)
    (hR : ∀ k ∉ Metric.closedBall (0 : Shell 3) R, gate k = 0) : CubicShellInput where
  coefficient := cubicDimensionlessCreation c cut j
  coefficientMeasurable := cubicDimensionlessCreation_measurable c cut j
  coefficientBound := (cubicDimensionlessCreation_bounded c cut j).choose
  coefficient_le k a _ := (cubicDimensionlessCreation_bounded c cut j).choose_spec.2 k a
  outGate := gate
  outGateMeasurable := hg
  outGate_le := hb
  supportRadius := R
  outGate_support := hR

end QG.Scalar.Fields.OccupiedSandwich
