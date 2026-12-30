import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Geometry.Flow.CutCompact

/-! A signed rank-`4N` representation of the Gaussian difference. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical.BH.Calibration

namespace DifferenceProof

private abbrev Phase (p : Prior) (n : ℕ) := Fin (p.count n) ⊕ Fin (p.count n)

private def mode (p : Prior) (n : ℕ) : Phase p n → Amp :=
  Sum.elim (fun i => p.e i) (fun i => Complex.I • p.e i)

private def coefficient (p : Prior) (n : ℕ) (z : Amp) : Phase p n → ℝ :=
  Sum.elim (fun i => (pairAmp (p.e i) z).re) (fun i => (pairAmp (p.e i) z).im)

private theorem mode_valid (p : Prior) (n : ℕ) (i : Phase p n) : Amplitude (mode p n i) := by
  rcases i with i | i
  · exact (p.modes.1.1 i).1
  · exact amplitude_smul _ (p.modes.1.1 i).1

private theorem mode_orthogonal (p : Prior) (n : ℕ) (i j : Phase p n) :
    (pairAmp (mode p n i) (mode p n j)).re = if i = j then 1 else 0 := by
  have hon (i j : Fin (p.count n)) : pairAmp (p.e i) (p.e j) = if i = j then 1 else 0 := by
    simpa only [Fin.val_inj] using p.modes.1.2.1 i.val j.val
  rcases i with i | i <;> rcases j with j | j
  all_goals by_cases hij : i = j <;>
    simp [mode, pair_smul_left, pair_smul_right, hon, hij, Complex.I_mul_I]

private theorem part_phase (p : Prior) (n : ℕ) (z : Amp) :
    part p n z = ∑ i, coefficient p n z i • mode p n i := by
  rw [Composite.part, ← Fin.sum_univ_eq_sum_range (fun i => pairAmp (p.e i) z • p.e i)]
  simp only [Fintype.sum_sum_type, coefficient, mode, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_smul_amp, real_smul_amp, smul_smul, ← add_smul, Complex.re_add_im]

private theorem part_valid (p : Prior) (n : ℕ) (z : Amp) : Amplitude (part p n z) := by
  rw [part_phase]
  exact amplitudeSum _ fun i _ => amplitudeReal _ (mode_valid p n i)

private theorem re_sum_left {ι : Type*} [Fintype ι] (c : ι → ℝ) {v : ι → Amp} {f : Amp}
    (hv : ∀ i, Amplitude (v i)) (hf : Amplitude f) :
    (pairAmp (∑ i, c i • v i) f).re = ∑ i, c i * (pairAmp (v i) f).re := by
  rw [pairSumLeft _ (fun i _ => amplitudeReal (c i) (hv i)) hf, Complex.re_sum]
  simp only [pairRealLeft, Complex.re_ofReal_mul]

private theorem re_sum_right {ι : Type*} [Fintype ι] (c : ι → ℝ) {v : ι → Amp} {f : Amp}
    (hv : ∀ i, Amplitude (v i)) (hf : Amplitude f) :
    (pairAmp f (∑ i, c i • v i)).re = ∑ i, c i * (pairAmp f (v i)).re := by
  rw [pairSumRight _ (fun i _ => amplitudeReal (c i) (hv i)) hf, Complex.re_sum]
  simp only [pairRealRight, Complex.re_ofReal_mul]

private theorem part_norm_sq (p : Prior) (n : ℕ) (z : Amp) :
    normAmp (part p n z)^2 = ∑ i, coefficient p n z i ^ 2 := by
  rw [← pairSelfRe (part_valid p n z), part_phase]
  simp only [re_sum_left _ (mode_valid p n) (amplitudeSum _
    (fun i _ => amplitudeReal (coefficient p n z i) (mode_valid p n i))),
    re_sum_right _ (mode_valid p n) (mode_valid p n _)]
  apply Finset.sum_congr rfl
  intro i _
  simp [mode_orthogonal, mul_ite, pow_two]

private def returnedMode (p : Prior) (n : ℕ) (S : Tangent) (i : Phase p n) : Amp :=
  S.inverse (mode p n i)

private theorem returned_valid (p : Prior) (n : ℕ) (S : Tangent) (i : Phase p n) :
    Amplitude (returnedMode p n S i) :=
  mapValid S.continuous.2 (mode_valid p n i)

private def testMode (p : Prior) (n : ℕ) (S : Tangent) : Phase p n → Amp :=
  Sum.elim (fun i => (-(1/2) : ℝ) • returnedMode p n S (.inr i))
    (fun i => ((1/2) : ℝ) • returnedMode p n S (.inl i))

private theorem test_valid (p : Prior) (n : ℕ) (S : Tangent) (i : Phase p n) :
    Amplitude (testMode p n S i) := by
  rcases i with i | i <;> apply amplitudeReal _ (returned_valid p n S _)

private theorem signal_test (p : Prior) (n : ℕ) (S : Tangent) (i : Phase p n)
    {f : Amp} (hf : Amplitude f) :
    signal (testMode p n S i) f = coefficient p n (S.direct f) i := by
  rcases i with i | i
  · change signal ((-(1/2) : ℝ) • S.inverse (Complex.I • p.e i)) f = _
    rw [signalReal, signal, inversePairIm S (amplitude_smul _ (p.modes.1.1 i).1) hf,
      pair_smul_left, Complex.conj_I]
    simp only [coefficient, Sum.elim_inl, neg_mul, Complex.neg_im, Complex.I_mul_im]
    ring
  · change signal (((1/2) : ℝ) • S.inverse (p.e i)) f = _
    rw [signalReal, signal, inversePairIm S (p.modes.1.1 i).1 hf]
    simp [coefficient]

private def bracketDirection (p : Prior) (n : ℕ) (S : Tangent) (i : Phase p n) : Amp :=
  testMode p n S i + Complex.I • returnedMode p n S i +
    ∑ j, (pairAmp (returnedMode p n S i) (returnedMode p n S j)).re • testMode p n S j

private theorem bracket_valid (p : Prior) (n : ℕ) (S : Tangent) (i : Phase p n) :
    Amplitude (bracketDirection p n S i) :=
  amplitude_add (amplitude_add (test_valid p n S i) (amplitude_smul _ (returned_valid p n S i)))
    (amplitudeSum _ fun j _ => amplitudeReal _ (test_valid p n S j))

private theorem signal_bracket (p : Prior) (n : ℕ) (S : Tangent) (i : Phase p n)
    {f : Amp} (hf : Amplitude f) :
    signal (bracketDirection p n S i) f =
      coefficient p n (S.direct f) i - 2 * (pairAmp (returnedMode p n S i) f).re +
      ∑ j, coefficient p n (S.direct f) j *
        (pairAmp (returnedMode p n S i) (returnedMode p n S j)).re := by
  have ht := test_valid p n S i
  have hv := amplitude_smul Complex.I (returned_valid p n S i)
  have hsum := fun j (_ : j ∈ (Finset.univ : Finset (Phase p n))) =>
    amplitudeReal (pairAmp (returnedMode p n S i) (returnedMode p n S j)).re (test_valid p n S j)
  rw [bracketDirection, signalAdd (amplitude_add ht hv) (amplitudeSum _ hsum) hf,
    signalAdd ht hv hf, signalSum _ hsum hf, signal_test p n S i hf, signalI]
  simp only [signalReal, signal_test p n S _ hf, sub_eq_add_neg, neg_mul, mul_comm]

private theorem gaussian_products (p : Prior) (n : ℕ) (S : Tangent) {f : Amp} (hf : Amplitude f) :
    gaussian p n S f - normAmp f^2 =
      ∑ i, signal (testMode p n S i) f * signal (bracketDirection p n S i) f := by
  let α := coefficient p n (S.direct f)
  let v := returnedMode p n S
  let P := part p n (S.direct f)
  let q := ∑ i, α i • v i
  have hd := mapValid S.continuous.1 hf
  have hq : Amplitude q := amplitudeSum _ fun i _ => amplitudeReal _ (returned_valid p n S i)
  have hp : Amplitude P := part_valid p n (S.direct f)
  have hmap : S.inverse P =ᵐ[volume] q := by
    change S.inverse (part p n (S.direct f)) =ᵐ[volume] q
    rw [part_phase]
    exact mapRealSum S.continuous.2 _ α (fun i _ => mode_valid p n i)
  have he : S.inverse (S.direct f - P) =ᵐ[volume] f - q := by
    filter_upwards [mapSub S.continuous.2 hd hp, (S.onto f hf).2, hmap] with k hk hdf hpd
    simpa only [Pi.sub_apply, hdf, hpd] using hk
  have hleft : (pairAmp q f).re = ∑ i, α i * (pairAmp (v i) f).re :=
    re_sum_left α (returned_valid p n S) hf
  have hself : (pairAmp q q).re = ∑ i, α i * ∑ j, α j * (pairAmp (v i) (v j)).re := by
    calc
      _ = ∑ i, α i * (pairAmp (v i) q).re :=
        re_sum_left α (v := v) (f := q) (returned_valid p n S) hq
      _ = _ := Finset.sum_congr rfl fun i _ => congrArg (α i * ·)
        (re_sum_right α (v := v) (f := v i) (returned_valid p n S) (returned_valid p n S i))
  change normAmp P^2 + normAmp (S.inverse (S.direct f - P))^2 - normAmp f^2 = _
  rw [normCongr he, normSubSq hf hq, hleft, hself]
  have hnorm : normAmp P^2 = ∑ i, α i ^ 2 := part_norm_sq p n (S.direct f)
  rw [hnorm]
  simp only [signal_test p n S _ hf, signal_bracket p n S _ hf]
  change _ = ∑ i, α i * (α i - 2 * (pairAmp (v i) f).re +
    ∑ j, α j * (pairAmp (v i) (v j)).re)
  have hs :
      (∑ i, α i ^ 2) - 2 * (∑ i, α i * (pairAmp (v i) f).re) +
          (∑ i, α i * ∑ j, α j * (pairAmp (v i) (v j)).re) =
        ∑ i, α i * (α i - 2 * (pairAmp (v i) f).re + ∑ j, α j * (pairAmp (v i) (v j)).re) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linear_combination hs

private theorem returned_regular (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ i : Fin (p.count n), SmoothEnergy (toEnergy units (S.inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units (S.inverse (Complex.I • p.e i)))) (i : Phase p n) :
    returnedMode p n S i ∈ regularDirections := by
  refine mem_regular.mpr ⟨returned_valid p n S i, ?_⟩
  rcases i with i | i
  · exact (h i).1
  · exact (h i).2

private theorem test_regular (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ i : Fin (p.count n), SmoothEnergy (toEnergy units (S.inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units (S.inverse (Complex.I • p.e i)))) (i : Phase p n) :
    testMode p n S i ∈ regularDirections := by
  rcases i with i | i <;> apply regularReal _ (returned_regular p n S h _)

private theorem bracket_regular (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ i : Fin (p.count n), SmoothEnergy (toEnergy units (S.inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units (S.inverse (Complex.I • p.e i)))) (i : Phase p n) :
    bracketDirection p n S i ∈ regularDirections :=
  regularDirections.add_mem (regularDirections.add_mem (test_regular p n S h i)
      (regularDirections.smul_mem _ (returned_regular p n S h i)))
    (regularDirections.sum_mem fun j _ => regularReal _ (test_regular p n S h j))

private def signedDir (p : Prior) (n : ℕ) (S : Tangent) : Phase p n ⊕ Phase p n → Amp :=
  Sum.elim (fun i => testMode p n S i + bracketDirection p n S i)
    (fun i => testMode p n S i - bracketDirection p n S i)

private def signedWeight {p : Prior} {n : ℕ} : Phase p n ⊕ Phase p n → ℝ :=
  Sum.elim (fun _ => 1/4) (fun _ => -(1/4))

private theorem gaussian_squares (p : Prior) (n : ℕ) (S : Tangent) {f : Amp} (hf : Amplitude f) :
    gaussian p n S f - normAmp f^2 = ∑ i, signedWeight i * signal (signedDir p n S i) f ^ 2 := by
  rw [gaussian_products p n S hf]
  conv_rhs => rw [Fintype.sum_sum_type]
  simp only [signedWeight, signedDir, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [signalAdd (test_valid p n S i) (bracket_valid p n S i) hf,
      signalSub (test_valid p n S i) (bracket_valid p n S i) hf]
    ring

private def squareIndex (p : Prior) (n : ℕ) : Fin (4 * p.count n) ≃ Phase p n ⊕ Phase p n :=
  (Fintype.equivFinOfCardEq (by simp; omega)).symm

/-- A fixed finite signed covariance decomposition, using the two inverse images
of each flat annular prior direction. -/
def covarianceDifference (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ i : Fin (p.count n), SmoothEnergy (toEnergy units (S.inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units (S.inverse (Complex.I • p.e i)))) : Difference p n S where
  size := 4 * p.count n
  rank := le_rfl
  dir i := signedDir p n S (squareIndex p n i)
  weight i := signedWeight (squareIndex p n i)
  regular i := by
    apply mem_regular.mp
    cases squareIndex p n i with
    | inl j => exact regularDirections.add_mem (test_regular p n S h j) (bracket_regular p n S h j)
    | inr j => exact regularDirections.sub_mem (test_regular p n S h j) (bracket_regular p n S h j)
  square f hf := by
    calc
      _ = ∑ i, signedWeight i * signal (signedDir p n S i) f ^ 2 := gaussian_squares p n S hf
      _ = _ := ((squareIndex p n).sum_comp (fun i =>
        signedWeight i * signal (signedDir p n S i) f ^ 2)).symm

end DifferenceProof

export DifferenceProof (covarianceDifference)

/-- A blank Gaussian has an empty covariance difference. -/
def zeroCovarianceDifference (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ f, Amplitude f → gaussian p n S f = normAmp f ^ 2) : Difference p n S where
  size := 0
  rank := Nat.zero_le _
  dir := Fin.elim0
  weight := Fin.elim0
  regular i := Fin.elim0 i
  square f hf := by simp [h f hf]

end QG.Scalar.Geometry

namespace QG.Scalar.Geometry.DifferenceProof
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical.BH.Calibration

set_option maxHeartbeats 1500000

private def energyLinear : Amp →ₗ[ℂ] Amp where
  toFun := toEnergy units
  map_add' u v := by
    funext k j
    simp only [toEnergy, weightedAmp, Pi.add_apply, smul_add]
  map_smul' r u := by
    funext k j
    simp only [toEnergy, weightedAmp, Pi.smul_apply, RingHom.id_apply,
      smul_comm (Real.sqrt (units.hbar * ‖k‖)) r]

private theorem energy_add (u v : Amp) :
    toEnergy units (u + v) = toEnergy units u + toEnergy units v :=
  energyLinear.map_add u v

private theorem energy_sub (u v : Amp) :
    toEnergy units (u - v) = toEnergy units u - toEnergy units v :=
  energyLinear.map_sub u v

private theorem energy_real_smul (r : ℝ) (u : Amp) :
    toEnergy units (r • u) = r • toEnergy units u := by
  rw [real_smul_amp r u, real_smul_amp r (toEnergy units u)]
  exact energyLinear.map_smul r u

private theorem energy_mul_I_norm (m : ℕ) {u : Amp} (hu : X m (toEnergy units u)) :
    xNorm m (toEnergy units (Complex.I • u)) = xNorm m (toEnergy units u) := by
  rw [show toEnergy units (Complex.I • u) = Complex.I • toEnergy units u from energyLinear.map_smul _ _]
  have hw : xWeight m (Complex.I • toEnergy units u) = Complex.I • xWeight m (toEnergy units u) := by
    funext k j
    simp only [xWeight, weightedAmp, Pi.smul_apply, smul_comm (ScalarModel.bracket k ^ m) Complex.I]
  rw [xNorm, hw, ← ampLp_norm (amplitude_smul _ hu), ampLp_smul _ hu, norm_smul,
    Complex.norm_I, one_mul, xNorm, ampLp_norm hu]

/-- The signed polarization uses exactly one unit of total absolute weight
per retained complex prior mode, at every date and on every continuation. -/
theorem covarianceDifference_totalWeight (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ i : Fin (p.count n), SmoothEnergy (toEnergy units (S.inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units (S.inverse (Complex.I • p.e i)))) :
    ∑ i : Fin (covarianceDifference p n S h).size, |(covarianceDifference p n S h).weight i| =
      (p.count n : ℝ) := by
  have hw (i : Fin (4 * p.count n)) :
      |(covarianceDifference p n S h).weight i| = (1 / 4 : ℝ) := by
    change |signedWeight (squareIndex p n i)| = _
    cases squareIndex p n i <;> norm_num [signedWeight]
  change ∑ i : Fin (4 * p.count n), |(covarianceDifference p n S h).weight i| = _
  simp [hw, Nat.cast_mul]
  ring

/-- The explicit covariance rays obey a polynomial bound in the finite
stage count and in the inverse tangent bounds on the two tested modes. -/
theorem covarianceDifference_directionBound (p : Prior) (n m : ℕ) (S : Tangent)
    (h : ∀ i : Fin (p.count n), SmoothEnergy (toEnergy units (S.inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units (S.inverse (Complex.I • p.e i))))
    {L E : ℝ}
    (h0 : ∀ i : Fin (p.count n), normAmp (S.inverse (p.e i)) ≤ L ∧
      normAmp (S.inverse (Complex.I • p.e i)) ≤ L)
    (hm : ∀ i : Fin (p.count n), xNorm m (toEnergy units (S.inverse (p.e i))) ≤ E ∧
      xNorm m (toEnergy units (S.inverse (Complex.I • p.e i))) ≤ E) :
    ∀ i : Fin (covarianceDifference p n S h).size,
      xNorm m (toEnergy units ((covarianceDifference p n S h).dir i)) ≤
        (2 + (p.count n : ℝ) * L ^ 2) * E := by
  have h0' (j : Phase p n) : normAmp (returnedMode p n S j) ≤ L := by
    rcases j with j | j
    · exact (h0 j).1
    · exact (h0 j).2
  have hm' (j : Phase p n) : xNorm m (toEnergy units (returnedMode p n S j)) ≤ E := by
    rcases j with j | j
    · exact (hm j).1
    · exact (hm j).2
  have htest (j : Phase p n) : xNorm m (toEnergy units (testMode p n S j)) ≤ E / 2 := by
    rcases j with j | j
    · change xNorm m (toEnergy units (((-(1/2)) : ℝ) • returnedMode p n S (.inr j))) ≤ _
      rw [energy_real_smul, xNorm_smul _ ((mem_regular.mp (returned_regular p n S h _)).2 m)]
      rw [show |(-(1/2) : ℝ)| = 1/2 by norm_num]
      linarith only [hm' (.inr j)]
    · change xNorm m (toEnergy units (((1/2) : ℝ) • returnedMode p n S (.inl j))) ≤ _
      rw [energy_real_smul, xNorm_smul _ ((mem_regular.mp (returned_regular p n S h _)).2 m)]
      rw [show |(1/2 : ℝ)| = 1/2 by norm_num]
      linarith only [hm' (.inl j)]
  have hgram (i j : Phase p n) : |(pairAmp (returnedMode p n S i) (returnedMode p n S j)).re| ≤ L ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((pair_bound (returned_valid p n S i)
      (returned_valid p n S j)).trans ?_)
    rw [pow_two]
    exact mul_le_mul (h0' i) (h0' j) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (h0' i))
  let T (j : Phase p n) := toEnergy units (testMode p n S j)
  have hT (j : Phase p n) : X m (T j) := (mem_regular.mp (test_regular p n S h j)).2 m
  have hbr (j : Phase p n) : xNorm m (toEnergy units (bracketDirection p n S j)) ≤
      E / 2 + E + (p.count n : ℝ) * L ^ 2 * E := by
    let coefficients (i : Phase p n) := (pairAmp (returnedMode p n S j) (returnedMode p n S i)).re
    let v := toEnergy units (Complex.I • returnedMode p n S j)
    have hv : X m v := (mem_regular.mp (regularDirections.smul_mem Complex.I
      (returned_regular p n S h j))).2 m
    have hvn : xNorm m v ≤ E := by
      change xNorm m (toEnergy units (Complex.I • returnedMode p n S j)) ≤ E
      rw [energy_mul_I_norm m ((mem_regular.mp (returned_regular p n S h j)).2 m)]
      exact hm' j
    have he : toEnergy units (bracketDirection p n S j) = T j + v + ∑ i, coefficients i • T i := by
      unfold bracketDirection
      rw [energy_add, energy_add]
      change T j + v + energyLinear (∑ i, coefficients i • testMode p n S i) = _
      rw [map_sum]
      simp only [show ∀ i, energyLinear (coefficients i • testMode p n S i) = coefficients i • T i
        from fun i => energy_real_smul _ _]
    rw [he]
    obtain ⟨hsX, _, hsN⟩ := coordinates_sum Finset.univ (fun i => x_smul (coefficients i) (hT i))
    have hsumNorm : xNorm m (∑ i, coefficients i • T i) ≤
        ∑ i, |coefficients i| * xNorm m (T i) :=
      hsN.trans_eq (Finset.sum_congr rfl fun i _ => xNorm_smul (coefficients i) (hT i))
    have hsum : (∑ i, |coefficients i| * xNorm m (T i)) ≤ (p.count n : ℝ) * L ^ 2 * E := by
      calc
        _ ≤ ∑ _ : Phase p n, L ^ 2 * (E / 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul (hgram j i) (htest i)
            (xNorm_nonneg _ _) (sq_nonneg L)
        _ = _ := by simp [Phase, Nat.cast_add]; ring
    exact (xNorm_add_le (x_add (hT j) hv) hsX).trans
      (add_le_add ((xNorm_add_le (hT j) hv).trans (add_le_add (htest j) hvn))
        (hsumNorm.trans hsum))
  intro i
  change xNorm m (toEnergy units (signedDir p n S (squareIndex p n i))) ≤ _
  cases squareIndex p n i with
  | inl j =>
    rw [show signedDir p n S (.inl j) = testMode p n S j + bracketDirection p n S j from rfl,
      energy_add]
    have hc := (xNorm_add_le (hT j) ((mem_regular.mp (bracket_regular p n S h j)).2 m)).trans
      (add_le_add (htest j) (hbr j))
    exact hc.trans_eq (by ring)
  | inr j =>
    rw [show signedDir p n S (.inr j) = testMode p n S j - bracketDirection p n S j from rfl,
      energy_sub]
    have hc := (Dirichlet.xNorm_sub_le_add (hT j) ((mem_regular.mp (bracket_regular p n S h j)).2 m)).trans
      (add_le_add (htest j) (hbr j))
    exact hc.trans_eq (by ring)


private theorem ampLp_sum_of_valid {ι : Type} (t : Finset ι) (u : ι → Amp)
    (hu : ∀ i, Amplitude (u i)) : ampLp (∑ i ∈ t, u i) = ∑ i ∈ t, ampLp (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ampLp_add (hu i) (amplitudeSum t fun j _ => hu j), ih]

/-- The signed covariance rays stay bounded in ordinary amplitude L² as
soon as the two returned modes per complex prior label do. -/
theorem covarianceDifference_amplitudeBound (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ i : Fin (p.count n), SmoothEnergy (toEnergy units (S.inverse (p.e i))) ∧
      SmoothEnergy (toEnergy units (S.inverse (Complex.I • p.e i))))
    {L : ℝ}
    (h0 : ∀ i : Fin (p.count n), normAmp (S.inverse (p.e i)) ≤ L ∧
      normAmp (S.inverse (Complex.I • p.e i)) ≤ L) :
    ∀ i : Fin (covarianceDifference p n S h).size,
      normAmp ((covarianceDifference p n S h).dir i) ≤ (2 + (p.count n : ℝ) * L ^ 2) * L := by
  let U (j : Phase p n) := ampLp (returnedMode p n S j)
  let T (j : Phase p n) := ampLp (testMode p n S j)
  have hU (j : Phase p n) : ‖U j‖ ≤ L := by
    change ‖ampLp (returnedMode p n S j)‖ ≤ L
    rw [ampLp_norm (returned_valid p n S j)]
    rcases j with j | j
    · exact (h0 j).1
    · exact (h0 j).2
  have hT (j : Phase p n) : ‖T j‖ ≤ L / 2 := by
    rcases j with j | j
    · change ‖ampLp (((-(1/2)) : ℝ) • returnedMode p n S (.inr j))‖ ≤ _
      rw [real_smul_amp, ampLp_smul _ (returned_valid p n S (.inr j)), norm_smul]
      norm_num
      have hu := hU (.inr j)
      linarith only [hu]
    · change ‖ampLp (((1/2) : ℝ) • returnedMode p n S (.inl j))‖ ≤ _
      rw [real_smul_amp, ampLp_smul _ (returned_valid p n S (.inl j)), norm_smul]
      norm_num
      have hu := hU (.inl j)
      linarith only [hu]
  let coef (j i : Phase p n) := (pairAmp (returnedMode p n S j) (returnedMode p n S i)).re
  have hcoef (j i : Phase p n) : |coef j i| ≤ L ^ 2 := by
    have h := (pair_bound (returned_valid p n S j) (returned_valid p n S i))
    rw [← ampLp_norm (returned_valid p n S j), ← ampLp_norm (returned_valid p n S i)] at h
    exact (Complex.abs_re_le_norm _).trans (h.trans (by
      rw [pow_two]
      exact mul_le_mul (hU j) (hU i) (norm_nonneg _) ((norm_nonneg _).trans (hU j))))
  have hB (j : Phase p n) : ‖ampLp (bracketDirection p n S j)‖ ≤
      L / 2 + L + (p.count n : ℝ) * L ^ 2 * L := by
    have hvalid (i : Phase p n) := amplitudeReal (coef j i) (test_valid p n S i)
    unfold bracketDirection
    rw [ampLp_add (amplitude_add (test_valid p n S j)
        (amplitude_smul _ (returned_valid p n S j))) (amplitudeSum _ fun i _ => hvalid i),
      ampLp_add (test_valid p n S j) (amplitude_smul _ (returned_valid p n S j)),
      ampLp_smul _ (returned_valid p n S j), ampLp_sum_of_valid _ _ hvalid]
    have hsum : (∑ i : Phase p n, ‖ampLp (coef j i • testMode p n S i)‖) ≤
        (p.count n : ℝ) * L ^ 2 * L := by
      calc
        _ ≤ ∑ _ : Phase p n, L ^ 2 * (L / 2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [real_smul_amp, ampLp_smul _ (test_valid p n S i), norm_smul,
            Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hcoef j i) (hT i) (norm_nonneg _) (sq_nonneg L)
        _ = _ := by simp [Phase, Nat.cast_add]; ring
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hT j) (by simpa only [norm_smul, Complex.norm_I, one_mul] using hU j)))
      ((norm_sum_le _ _).trans hsum))
  intro i
  rw [← ampLp_norm ((covarianceDifference p n S h).regular i).1]
  change ‖ampLp (signedDir p n S (squareIndex p n i))‖ ≤ _
  cases squareIndex p n i with
  | inl j =>
    rw [show signedDir p n S (.inl j) = testMode p n S j + bracketDirection p n S j from rfl,
      ampLp_add (test_valid p n S j) (bracket_valid p n S j)]
    exact ((norm_add_le _ _).trans (add_le_add (hT j) (hB j))).trans_eq (by ring)
  | inr j =>
    rw [show signedDir p n S (.inr j) = testMode p n S j - bracketDirection p n S j from rfl,
      ampLp_sub (test_valid p n S j) (bracket_valid p n S j)]
    exact ((norm_sub_le _ _).trans (add_le_add (hT j) (hB j))).trans_eq (by ring)

end QG.Scalar.Geometry.DifferenceProof
