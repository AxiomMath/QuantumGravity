import QG.Scalar.BlackHoles.Records.Histories.DialWidth
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.AddCircle

/-! Fixed-order Fourier moments and the omitted band of the resonant dial. -/

noncomputable section

open scoped Classical
open Filter MeasureTheory Set Function

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

/-- Squared Lebesgue (L^2) norm of the specified derivative of the unscaled dial bump. -/
def dialDerivativeEnergy (k : ℕ) : ℝ := ∫ x, (iteratedDeriv k nonnegativeGuide x) ^ 2

theorem dialDerivativeEnergy_nonneg (k : ℕ) : 0 ≤ dialDerivativeEnergy k :=
  integral_nonneg (fun _ => sq_nonneg _)

private def complexDialDerivative (k : ℕ) (x : ℝ) : ℂ :=
  Complex.ofReal (iteratedDeriv k nonnegativeGuide x)

private theorem complexDialDerivative_continuous (k : ℕ) :
    Continuous (complexDialDerivative k) :=
  Complex.continuous_ofReal.comp ((nonnegativeGuide_spec.1.1 k).continuous_iteratedDeriv' k)

private theorem complexDialDerivative_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (complexDialDerivative k) (complexDialDerivative (k + 1) x) x := by
  have hd := ((nonnegativeGuide_spec.1.1 (k + 1)).differentiable_iteratedDeriv' k x).hasDerivAt
  change HasDerivAt (fun y => Complex.ofReal (iteratedDeriv k nonnegativeGuide y)) _ _
  simpa only [Function.comp_apply, complexDialDerivative, iteratedDeriv_succ] using hd.ofReal_comp

private theorem complexDialDerivative_support (k : ℕ) :
    tsupport (complexDialDerivative k) ⊆ Ioo (-1) 1 := by
  have hk : tsupport (iteratedDeriv k nonnegativeGuide) ⊆ tsupport nonnegativeGuide := by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
  apply (closure_mono ?_).trans (hk.trans nonnegativeGuide_spec.1.2.2.2)
  intro x hx
  exact fun hz => hx (by simp [complexDialDerivative, hz])

private theorem centeredInterval_lt {U : ℝ} (hU : 0 < U) : -U / 2 < U / 2 := by linarith

private def centeredGuideCoeff (U : ℝ) (hU : 0 < U) (k : ℕ) (n : ℤ) : ℂ :=
  fourierCoeffOn (centeredInterval_lt hU) (complexDialDerivative k) n

private theorem intervalCoeff_derivative {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hd : Continuous f') (he : f b = f a) (n : ℤ) :
    fourierCoeffOn hab f' n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (b - a)) * fourierCoeffOn hab f n := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_div, neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hd.intervalIntegrable _ _), he, sub_self, smul_zero, zero_mul]
  have h := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hf x) (hd.intervalIntegrable _ _)
  rw [he, sub_self, mul_zero, zero_sub] at h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  rw [h]
  field_simp [hp, Complex.I_ne_zero, hn', hba]

private theorem centeredGuideCoeff_succ {U : ℝ} (hU : 2 < U) (k : ℕ) (n : ℤ) :
    let hU' : 0 < U := by linarith
    centeredGuideCoeff U hU' (k + 1) n =
      (Complex.ofReal (dialCenteredFreq U n) * Complex.I) * centeredGuideCoeff U hU' k n := by
  have hU' : 0 < U := by linarith
  have hz (x : ℝ) (hx : x ∉ Ioo (-1 : ℝ) 1) : complexDialDerivative k x = 0 :=
    notMem_support.mp (fun h => hx (complexDialDerivative_support k (subset_tsupport _ h)))
  have he : complexDialDerivative k (U / 2) = complexDialDerivative k (-U / 2) := by
    rw [hz _ (fun h => by linarith [h.2]), hz _ (fun h => by linarith [h.1])]
  have h := intervalCoeff_derivative (centeredInterval_lt hU') (complexDialDerivative_hasDerivAt k)
    (complexDialDerivative_continuous (k + 1)) he n
  have hlen : U / 2 - (-U / 2) = U := by ring
  have hf : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((U / 2 : ℝ) - (-U / 2 : ℝ))) =
      Complex.ofReal (dialCenteredFreq U n) * Complex.I := by
    rw [show (↑(U / 2) - ↑(-U / 2) : ℂ) = ↑U by exact_mod_cast hlen]
    push_cast [dialCenteredFreq]
    ring
  exact h.trans (by rw [hf]; rfl)

private theorem centeredGuideCoeff_norm_sq {U : ℝ} (hU : 2 < U) (k : ℕ) (n : ℤ) :
    let hU' : 0 < U := by linarith
    ‖centeredGuideCoeff U hU' k n‖ ^ 2 =
      (dialCenteredFreq U n ^ 2) ^ k * ‖centeredGuideCoeff U hU' 0 n‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only
    rw [centeredGuideCoeff_succ hU, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ih, pow_succ]
    ring

private theorem centeredGuideCoeff_parseval {U : ℝ} (hU : 2 < U) (k : ℕ) :
    let hU' : 0 < U := by linarith
    HasSum (fun n => (dialCenteredFreq U n ^ 2) ^ k * ‖centeredGuideCoeff U hU' 0 n‖ ^ 2)
      (dialDerivativeEnergy k / U) := by
  have hU' : 0 < U := by linarith
  have hs : HasCompactSupport (complexDialDerivative k) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) ((complexDialDerivative_support k).trans Ioo_subset_Icc_self)
  have hmem : MemLp (complexDialDerivative k) 2 (volume.restrict (Ioc (-U / 2) (U / 2))) :=
    ((complexDialDerivative_continuous k).memLp_of_hasCompactSupport (μ := volume) hs).restrict _
  have h := hasSum_sq_fourierCoeffOn (centeredInterval_lt hU') hmem
  change HasSum (fun n => ‖centeredGuideCoeff U hU' k n‖ ^ 2)
    ((U / 2 - (-U / 2))⁻¹ • ∫ x in -U / 2..U / 2, ‖complexDialDerivative k x‖ ^ 2) at h
  rw [show U / 2 - (-U / 2) = U by ring, intervalIntegral.integral_eq_integral_of_support_subset] at h
  · simpa only [centeredGuideCoeff_norm_sq hU k, complexDialDerivative, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, smul_eq_mul, dialDerivativeEnergy, div_eq_mul_inv, mul_comm U⁻¹]
      using h
  · intro x hx
    have hsupp : x ∈ tsupport (complexDialDerivative k) :=
      subset_tsupport _ (fun hz => hx (by simp [hz]))
    have hm := complexDialDerivative_support k hsupp
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private theorem centeredFreq_rescale (w T : ℝ) (n : ℤ) :
    dialCenteredFreq (T / w) n = w * dialCenteredFreq T n := by
  unfold dialCenteredFreq
  rw [div_div_eq_mul_div, mul_div_assoc]
  ring

private theorem centeredCoeff_rescale {w T : ℝ} (hw : 0 < w) (hT : 0 < T) (n : ℤ) :
    dialCenteredCoefficient nonnegativeGuide w T n =
      Complex.ofReal (T / Real.sqrt (w * T)) * centeredGuideCoeff (T / w) (div_pos hT hw) 0 n := by
  let U := T / w
  have hlen : U / 2 - (-U / 2) = U := by ring
  have hphase (q : ℝ) : fourier (-n) (q : AddCircle (U / 2 - (-U / 2))) =
      cis (-(dialCenteredFreq U n) * q) := by
    rw [fourier_coe_apply, cis, hlen]
    congr 1
    push_cast [dialCenteredFreq]
    ring
  let F (q : ℝ) := Complex.ofReal (nonnegativeGuide q) * cis (-dialCenteredFreq U n * q)
  have hint : (∫ q in -T / 2..T / 2, F (q / w)) =
      w • ∫ q in -U / 2..U / 2, F q := by
    rw [intervalIntegral.integral_comp_div _ hw.ne']
    have ha : -T / 2 / w = -U / 2 := by dsimp [U]; ring
    have hb : T / 2 / w = U / 2 := by dsimp [U]; ring
    rw [ha, hb]
  have heq (q : ℝ) : -(dialCenteredFreq U n) * (q / w) = -(dialCenteredFreq T n) * q := by
    rw [centeredFreq_rescale]
    field_simp
  have hc : centeredGuideCoeff U (div_pos hT hw) 0 n =
      (1 / U : ℝ) • ∫ q in -U / 2..U / 2, F q := by
    unfold centeredGuideCoeff
    rw [fourierCoeffOn_eq_integral]
    simp_rw [hphase, hlen, smul_eq_mul, complexDialDerivative, iteratedDeriv_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro q _
    exact mul_comm _ _
  rw [hc]
  change (∫ q in -T / 2..T / 2, Complex.ofReal (nonnegativeGuide (q / w)) *
    cis (-dialCenteredFreq T n * q)) / Complex.ofReal (Real.sqrt (w * T)) = _
  have hpoint (q : ℝ) : F (q / w) =
      Complex.ofReal (nonnegativeGuide (q / w)) * cis (-dialCenteredFreq T n * q) := by
    dsimp only [F]
    rw [heq]
  simp_rw [← hpoint, hint, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  change (Complex.ofReal w * _) / Complex.ofReal (Real.sqrt (w * T)) =
    Complex.ofReal (T / Real.sqrt (w * T)) * (Complex.ofReal (1 / U) * _)
  have hwc : Complex.ofReal w ≠ 0 := by exact_mod_cast hw.ne'
  have hTc : Complex.ofReal T ≠ 0 := by exact_mod_cast hT.ne'
  have hs : Complex.ofReal (Real.sqrt (w * T)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (mul_pos hw hT)).ne'
  dsimp only [U]
  push_cast
  field_simp [hwc, hTc, hs]

/-- Every fixed centered moment of the original packet on the full frequency
lattice is the corresponding squared derivative norm at the dial width. -/
theorem dialCentered_parseval_order {w T : ℝ} (hw : 0 < w) (hs : 2 * w < T) (k : ℕ) :
    HasSum (fun n => (dialCenteredFreq T n ^ 2) ^ k *
      ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2)
      (dialDerivativeEnergy k / (w ^ 2) ^ k) := by
  have hT : 0 < T := by linarith
  have hU : 2 < T / w := (lt_div_iff₀ hw).2 hs
  let U := T / w
  have h := (centeredGuideCoeff_parseval hU k).mul_left (U / (w ^ 2) ^ k)
  have hnorm (n : ℤ) : ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2 =
      U * ‖centeredGuideCoeff U (div_pos hT hw) 0 n‖ ^ 2 := by
    rw [centeredCoeff_rescale hw hT, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, div_pow, Real.sq_sqrt (mul_pos hw hT).le]
    congr 1
    dsimp [U]
    field_simp
  have hpoint (n : ℤ) :
      U / (w ^ 2) ^ k * ((dialCenteredFreq (T / w) n ^ 2) ^ k *
        ‖centeredGuideCoeff (T / w) (div_pos hT hw) 0 n‖ ^ 2) =
      (dialCenteredFreq T n ^ 2) ^ k * ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2 := by
    rw [hnorm, centeredFreq_rescale, mul_pow, mul_pow]
    field_simp
    rfl
  have hlim : U / (w ^ 2) ^ k * (dialDerivativeEnergy k / (T / w)) =
      dialDerivativeEnergy k / (w ^ 2) ^ k := by
    dsimp [U]
    field_simp
  simpa only [hpoint, hlim] using h

/-- Centered indices omitted by the finite band at the specified resonant mode. -/
def dialOmittedModes (m : ℕ) : Set ℤ := (Icc (-(m : ℤ)) m)ᶜ

/-- The actual finite Hilbert space uses exactly the indicated centered indices. -/
theorem resonantDial_centered_index_range {R : ℝ} (hR : 0 < R) (m : ℕ) :
    Set.range (fun j : Fin (dimension R (resonantDialPeriod R m)) => (j.val : ℤ) - m) =
      Icc (-(m : ℤ)) m := by
  have hd := resonantDialPeriod_dimension hR m
  ext n
  constructor
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    change -(m : ℤ) ≤ (j.val : ℤ) - m ∧ (j.val : ℤ) - m ≤ m
    omega
  · intro hn
    obtain ⟨hlo, hhi⟩ := hn
    let j : Fin (dimension R (resonantDialPeriod R m)) := ⟨(n + m).toNat, by omega⟩
    exact ⟨j, by
      change ((n + (m : ℤ)).toNat : ℤ) - m = n
      omega⟩

/-- Squared omitted norm after applying the indicated power of the centered frequency. -/
def resonantDial_omittedMoment (R : ℝ) (hR : 0 < R) (lower : ℝ) (j : ℕ) : ℝ :=
  let T := (resonantDial R lower hR).T
  ∑' n : dialOmittedModes (resonantDialMode R lower), (dialCenteredFreq T n ^ 2) ^ j *
    ‖dialCenteredCoefficient nonnegativeGuide (width R) T n‖ ^ 2

private theorem resonantDial_omitted_freq {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    {n : ℤ} (hn : n ∈ dialOmittedModes m) :
    central R ≤ |dialCenteredFreq (resonantDialPeriod R m) n| := by
  let T := resonantDialPeriod R m
  have hT := resonantDialPeriod_pos hR hm
  have hfac : 0 < 2 * Real.pi / T := div_pos (by positivity) hT
  have hi : (m : ℤ) ≤ |n| := by
    by_contra! h
    exact hn ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  have hcast : (m : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hi
  have hfreq : dialCenteredFreq T n = (2 * Real.pi / T) * (n : ℝ) := by
    unfold dialCenteredFreq
    ring
  rw [hfreq, abs_mul, abs_of_pos hfac, ← resonantDialPeriod_middle_price hR hm]
  simpa only [modePrice, div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left hcast hfac.le

/-- Higher moments control the actual omitted band at every lower date
budget. The order (k) supplies the cutoff gain, and (j) is the number
of centered frequency factors applied to the omitted packet. -/
theorem resonantDial_omittedMoment_le {R : ℝ} (hR : 0 < R) (lower : ℝ) (j k : ℕ) :
    resonantDial_omittedMoment R hR lower j ≤
      dialDerivativeEnergy (j + k) / (((width R) ^ 2) ^ j * ((width R * central R) ^ 2) ^ k) := by
  let m := resonantDialMode R lower
  let T := resonantDialPeriod R m
  let w := width R
  let O := dialOmittedModes m
  let A (n : ℤ) := ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2
  let F (l : ℕ) (n : ℤ) := (dialCenteredFreq T n ^ 2) ^ l * A n
  have hw : 0 < w := Real.rpow_pos_of_pos hR _
  have hc : 0 < central R := Real.rpow_pos_of_pos hR _
  have hm : 0 < m := by unfold m resonantDialMode; omega
  have hs : 2 * w < T := (le_max_right lower (2 * w)).trans_lt
    (resonantDialPeriod_bounds hR lower).1
  have hsum (l : ℕ) : HasSum (F l) (dialDerivativeEnergy l / (w ^ 2) ^ l) :=
    dialCentered_parseval_order hw hs l
  have hsub (l : ℕ) : Summable (fun n : O => F l n) :=
    (hsum l).summable.comp_injective Subtype.val_injective
  have hpoint (n : O) : (central R ^ 2) ^ k * F j n ≤ F (j + k) n := by
    have hf := resonantDial_omitted_freq hR hm n.property
    have hsq : central R ^ 2 ≤ dialCenteredFreq T n ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hc])
    have hpow := pow_le_pow_left₀ (sq_nonneg (central R)) hsq k
    have hnonneg : 0 ≤ F j n := by dsimp [F, A]; positivity
    refine (mul_le_mul_of_nonneg_right hpow hnonneg).trans_eq ?_
    dsimp [F]
    rw [pow_add]
    ring
  have hineq := ((hsub j).mul_left ((central R ^ 2) ^ k)).tsum_le_tsum hpoint (hsub (j + k))
  rw [tsum_mul_left] at hineq
  have htot : (∑' n : O, F (j + k) n) ≤ dialDerivativeEnergy (j + k) / (w ^ 2) ^ (j + k) := by
    rw [← (hsum (j + k)).tsum_eq]
    exact (hsum (j + k)).summable.tsum_subtype_le _ O (fun n => by dsimp [F, A]; positivity)
  have hdiv := (le_div_iff₀ (pow_pos (sq_pos_of_pos hc) k)).mpr (by
    simpa only [mul_comm _ ((central R ^ 2) ^ k)] using hineq.trans htot)
  change (∑' n : O, F j n) ≤ dialDerivativeEnergy (j + k) /
    ((w ^ 2) ^ j * ((w * central R) ^ 2) ^ k)
  refine hdiv.trans_eq ?_
  rw [div_div, pow_add, mul_pow w, mul_pow (w ^ 2)]
  ring

/-- For each prescribed power, the omitted centered graph norm is bounded
uniformly over the lower date budget. Order zero is the omitted packet norm. -/
theorem resonantDial_omittedNorm_rapid (j N : ℕ) :
    ∃ C > (0 : ℝ), ∀ (R : ℝ) (hR : 0 < R) (lower : ℝ),
      Real.sqrt (resonantDial_omittedMoment R hR lower j) ≤ C * R ^ (-(N : ℝ)) := by
  let k := 32 * N + 30 * j
  let E := dialDerivativeEnergy (j + k)
  let C := Real.sqrt (E + 1)
  have hE : 0 ≤ E := dialDerivativeEnergy_nonneg _
  have hC : 0 < C := Real.sqrt_pos.2 (by linarith)
  refine ⟨C, hC, ?_⟩
  intro R hR lower
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  have hc : 0 < central R := Real.rpow_pos_of_pos hR _
  have hprod : width R * central R = R ^ (1 / 32 : ℝ) := by
    unfold width central
    rw [← Real.rpow_add hR]
    norm_num
  have hden : ((width R) ^ 2) ^ j * ((width R * central R) ^ 2) ^ k = R ^ (2 * (N : ℝ)) := by
    rw [hprod, width, ← Real.rpow_two, ← Real.rpow_two,
      ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast _ j, ← Real.rpow_natCast _ k,
      ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    congr 1
    dsimp [k]
    push_cast
    ring
  have hb := resonantDial_omittedMoment_le hR lower j k
  rw [hden] at hb
  have hnonneg : 0 ≤ resonantDial_omittedMoment R hR lower j := by
    unfold resonantDial_omittedMoment
    exact tsum_nonneg (fun _ => by positivity)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))).mp
  rw [Real.sq_sqrt hnonneg, mul_pow, show C ^ 2 = E + 1 from Real.sq_sqrt (by linarith),
    ← Real.rpow_two, ← Real.rpow_mul hR.le,
    show -(N : ℝ) * 2 = -(2 * (N : ℝ)) by ring, Real.rpow_neg hR.le, ← div_eq_mul_inv]
  exact hb.trans (div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hR.le _))

/-- The zeroth omitted moment is exactly the mass removed from the normalized
periodic packet by the actual canonical finite band. -/
theorem resonantDial_omittedMass_eq {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    resonantDial_omittedMoment R hR lower 0 = 1 -
      ∑ j : Fin (dimension R ξ.T), ‖dialFourierCoefficient nonnegativeGuide R ξ.T j.val‖ ^ 2 := by
  let m := resonantDialMode R lower
  let T := resonantDialPeriod R m
  let w := width R
  let e : Fin (dimension R T) ↪ ℤ :=
    ⟨fun j => (j.val : ℤ) - m, fun {j k} h => Fin.ext (by
      change (j.val : ℤ) - (m : ℤ) = (k.val : ℤ) - (m : ℤ) at h
      omega)⟩
  let s := Finset.univ.map e
  let A (n : ℤ) := ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2
  have hw : 0 < w := Real.rpow_pos_of_pos hR _
  have hm : 0 < m := by unfold m resonantDialMode; omega
  have hs : 2 * w < T := (le_max_right lower (2 * w)).trans_lt
    (resonantDialPeriod_bounds hR lower).1
  have hband : (s : Set ℤ) = Icc (-(m : ℤ)) m := by
    rw [← resonantDial_centered_index_range hR m]
    ext n
    change n ∈ Finset.univ.map e ↔ ∃ j : Fin (dimension R T), (j.val : ℤ) - m = n
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  have hsum : HasSum A 1 := (dialCentered_parseval hw hs).1
  have hsplit := hsum.summable.sum_add_tsum_compl (s := s)
  rw [hsum.tsum_eq, hband] at hsplit
  have hretained : (∑ n ∈ s, A n) = ∑ j : Fin (dimension R T),
      ‖dialFourierCoefficient nonnegativeGuide R T j.val‖ ^ 2 := by
    rw [show s = Finset.univ.map e from rfl, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (resonantDial_fourier_coefficient hR hm j.val).symm
  rw [hretained] at hsplit
  change (∑ j : Fin (dimension R T), ‖dialFourierCoefficient nonnegativeGuide R T j.val‖ ^ 2) +
    (∑' n : dialOmittedModes m, A n) = 1 at hsplit
  change (∑' n : dialOmittedModes m, (dialCenteredFreq T n ^ 2) ^ 0 * A n) =
    1 - ∑ j : Fin (dimension R T), ‖dialFourierCoefficient nonnegativeGuide R T j.val‖ ^ 2
  simp only [pow_zero, one_mul]
  linarith

/-- Squared graph norm of the omitted packet for the physical clock frequency,
whose price at centered index (n) is the central price plus its centered frequency. -/
def resonantDial_omittedGraphSq (R : ℝ) (hR : 0 < R) (lower : ℝ) : ℝ :=
  let T := (resonantDial R lower hR).T
  ∑' n : dialOmittedModes (resonantDialMode R lower), (1 + (central R + dialCenteredFreq T n) ^ 2) *
    ‖dialCenteredCoefficient nonnegativeGuide (width R) T n‖ ^ 2

private theorem resonantDial_omittedGraphSq_le {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    resonantDial_omittedGraphSq R hR lower ≤
      resonantDial_omittedMoment R hR lower 0 + 4 * resonantDial_omittedMoment R hR lower 1 := by
  let m := resonantDialMode R lower
  let T := resonantDialPeriod R m
  let w := width R
  let O := dialOmittedModes m
  let F (n : O) := dialCenteredFreq T n
  let A (n : O) := ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2
  let G (n : O) := (1 + (central R + F n) ^ 2) * A n
  have hw : 0 < w := Real.rpow_pos_of_pos hR _
  have hc : 0 < central R := Real.rpow_pos_of_pos hR _
  have hm : 0 < m := by unfold m resonantDialMode; omega
  have hs : 2 * w < T := (le_max_right lower (2 * w)).trans_lt
    (resonantDialPeriod_bounds hR lower).1
  obtain ⟨h0, h1⟩ := dialCentered_parseval hw hs
  have ha : Summable A := h0.summable.comp_injective Subtype.val_injective
  have hf : Summable (fun n : O => F n ^ 2 * A n) := h1.summable.comp_injective Subtype.val_injective
  have hsum := ha.add (hf.mul_left (4 : ℝ))
  have hpoint (n : O) : G n ≤ A n + 4 * (F n ^ 2 * A n) := by
    have hcut : central R ≤ |F n| := resonantDial_omitted_freq hR hm n.property
    have htri := abs_add_le (central R) (F n)
    rw [abs_of_pos hc] at htri
    have habs : |central R + F n| ≤ |2 * F n| := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith
    have hsq := sq_le_sq.mpr habs
    have hweight : 1 + (central R + F n) ^ 2 ≤ 1 + 4 * F n ^ 2 := by nlinarith
    calc
      G n ≤ (1 + 4 * F n ^ 2) * A n :=
        mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
      _ = _ := by ring
  have hG : Summable G := hsum.of_nonneg_of_le (fun n => by dsimp [G, A]; positivity) hpoint
  have hb := hG.tsum_le_tsum hpoint hsum
  rw [ha.tsum_add (hf.mul_left 4), tsum_mul_left] at hb
  change (∑' n : O, G n) ≤
    (∑' n : O, (F n ^ 2) ^ 0 * A n) + 4 * (∑' n : O, (F n ^ 2) ^ 1 * A n)
  simpa only [pow_zero, pow_one, one_mul] using hb

/-- The packet omitted by the finite positive band is rapidly small also in
the graph norm for the physical clock frequency. -/
theorem resonantDial_omittedGraph_rapid (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ (R : ℝ) (hR : 0 < R) (lower : ℝ),
      Real.sqrt (resonantDial_omittedGraphSq R hR lower) ≤ C * R ^ (-(N : ℝ)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := resonantDial_omittedNorm_rapid 0 N
  obtain ⟨C₁, hC₁, h₁⟩ := resonantDial_omittedNorm_rapid 1 N
  refine ⟨C₀ + 2 * C₁, by positivity, ?_⟩
  intro R hR lower
  have hscale : 0 ≤ R ^ (-(N : ℝ)) := Real.rpow_nonneg hR.le _
  have hn (j : ℕ) : 0 ≤ resonantDial_omittedMoment R hR lower j := by
    unfold resonantDial_omittedMoment
    exact tsum_nonneg (fun _ => by positivity)
  have hG : 0 ≤ resonantDial_omittedGraphSq R hR lower := by
    unfold resonantDial_omittedGraphSq
    exact tsum_nonneg (fun _ => by positivity)
  have hb₀ := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC₀.le hscale)).mpr (h₀ R hR lower)
  have hb₁ := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC₁.le hscale)).mpr (h₁ R hR lower)
  rw [Real.sq_sqrt (hn 0)] at hb₀
  rw [Real.sq_sqrt (hn 1)] at hb₁
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hscale)).mp
  rw [Real.sq_sqrt hG]
  refine (resonantDial_omittedGraphSq_le hR lower).trans ?_
  have hcross : 0 ≤ (C₀ * R ^ (-(N : ℝ))) * (C₁ * R ^ (-(N : ℝ))) := by positivity
  nlinarith

end QG.Scalar.Records
