import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightedPairing
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySchur

/-! The canonical trial quartic has a linear occupation cost at each total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private pairFibreSchurBound_add_of_uniform_bound measurable_trialPairBlock from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
open private measurable_mixedFibreDensity mixedFibreDensity_perm from QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing

private theorem trialPairFibreSchurBound_energyNormalized (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) {E : ℝ} (hE : 0 ≤ E) :
    PairFibreSchurBound (pairEnergyNormalizedKernel (trialPrescribedBlock A c β 2 2)) E := by
  obtain ⟨K, hK, hK'⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  have hb := pairFibreSchurBound_energyNormalized_of_tree A c false E hK (fun P hP _ => hK' P hP)
  obtain ⟨J, hJ, hJ'⟩ := trialPairCorrection_pointwise A c
  let U := c.G * E / c.hbar
  have hU : 0 ≤ U := div_nonneg (mul_nonneg c.gravity.le hE) c.quantum.le
  have hB' : 0 ≤ B := (abs_nonneg (β 1)).trans (hB 1 one_pos)
  have hnorm : pairEnergyNormalizedKernel (trialPrescribedBlock A c β 2 2) =
      pairEnergyNormalizedKernel (pairKernel A c false) +
        pairEnergyNormalizedKernel (trialPairCorrection A c β) := by
    funext p q i j
    exact add_div _ _ _
  rw [hnorm]
  refine pairFibreSchurBound_add_of_uniform_bound hb (mul_nonneg hJ (mul_nonneg hU hB'))
    (measurable_pairEnergyNormalizedKernel (measurable_pairKernel A c false)) ?_
  intro Q hQ hQE s r i j
  have hq : 0 < Q.1 := (norm_nonneg _).trans_lt hQ
  let t := c.G * invariantMass Q ^ 2 / c.hbar
  have hm := invariantMass_pos_of_future Q hQ
  have ht : 0 < t := div_pos (mul_pos c.gravity (sq_pos_of_pos hm)) c.quantum
  have htQ : t ≤ U * Q.1 := by
    have hmass := invariantMass_le_lab_energy hQ
    have hmass_sq : invariantMass Q ^ 2 ≤ E * Q.1 := by
      rw [pow_two]
      exact mul_le_mul (hmass.trans hQE) hmass hm.le hE
    dsimp [t, U]
    calc
      _ ≤ c.G * (E * Q.1) / c.hbar := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass_sq c.gravity.le) c.quantum.le
      _ = _ := by ring
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [pairEnergyNormalizedKernel, total_boostedRestPair Q hQ, norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le]
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ J * (t * |β t|) := hJ' β Q hQ s r i j
    _ ≤ J * (U * Q.1 * B) := mul_le_mul_of_nonneg_left
      (mul_le_mul htQ (hB t ht) (abs_nonneg _) (mul_nonneg hU hq.le)) hJ
    _ = _ := by ring

private theorem fixedTotalPairRows (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) {E : ℝ} (hE : 0 ≤ E) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (i j : Spins 2) (Q : Four), Q.1 ≤ E →
      let M := pairEnergyNormalizedKernel (trialPrescribedBlock A c β 2 2)
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W) := by
  let M := pairEnergyNormalizedKernel (trialPrescribedBlock A c β 2 2)
  have h i j := pairFibreSchurBound_occupation
    (trialPairFibreSchurBound_energyNormalized A c β hB hE) i j
    (measurable_pairEnergyNormalizedKernel (measurable_trialPairBlock A c β hβ) i j)
  choose C hC hrows using h
  let W := ∑ i : Spins 2, ∑ j : Spins 2, C i j
  have hW₀ : 0 ≤ W := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  refine ⟨W, hW₀, fun i j Q hQ => ?_⟩
  have h le_i le_j : C le_i le_j ≤ W :=
    (Finset.single_le_sum (fun j _ => hC le_i j) (Finset.mem_univ le_j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ le_i))
  exact ⟨(hrows i j Q hQ).1.mono fun p hp => hp.trans (ENNReal.ofReal_le_ofReal (h i j)),
    (hrows i j Q hQ).2.mono fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (h i j))⟩

private theorem half_pow_mul_half_pow (x : ℝ≥0∞) : x ^ (1/2 : ℝ) * x ^ (1/2 : ℝ) = x := by
  rw [← ENNReal.rpow_add_of_nonneg (1/2 : ℝ) (1/2 : ℝ) (by norm_num) (by norm_num)]
  norm_num

private theorem lintegral_mul_const_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} (h : (∫⁻ x, f x ∂μ) ≤ C) (w : ℝ≥0∞) :
    (∫⁻ x, f x * w ∂μ) ≤ C * w := by
  rw [lintegral_mul_const'' w hf.aemeasurable]
  exact mul_le_mul' h le_rfl

private theorem measurable_kernel_enorm_row (N : KernelRS 2 2) (i j : Spins 2)
    (hN : Measurable (fun z : Shell 2 × Shell 2 => N z.1 z.2 i j)) (p : Shell 2) :
    Measurable (fun q : Shell 2 => ‖N p q i j‖ₑ) :=
  hN.enorm.comp (measurable_const.prodMk measurable_id)

private theorem measurable_kernel_enorm_column (N : KernelRS 2 2) (i j : Spins 2)
    (hN : Measurable (fun z : Shell 2 × Shell 2 => N z.1 z.2 i j)) (q : Shell 2) :
    Measurable (fun p : Shell 2 => ‖N p q i j‖ₑ) :=
  hN.enorm.comp (measurable_id.prodMk measurable_const)

set_option maxHeartbeats 650000 in
private theorem fixedTotalTrialPairEntry_count_bound (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {E W : ℝ}
    (hrows : ∀ (i j : Spins 2) (Q : Four), Q.1 ≤ E →
      let M := pairEnergyNormalizedKernel (trialPrescribedBlock A c β 2 2)
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W))
    {P : Four} (hP : P ∈ futureCone) (hPE : P.1 ≤ E) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP) (i j : Spins 2) :
    let d := Fintype.card (Fin 2 ↪ Fin (2+(0+n)))
    let B := ENNReal.ofReal W * ENNReal.ofReal (2 * ((n+1 : ℕ) : ℝ) * P.1)
    (d : ℝ≥0∞) *
      (∫⁻ z, ‖fixedTotalEntry (trialPrescribedBlock A c β) 0 0 n
        (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j z‖ₑ
        ∂fixedTotalSpectatorMeasure 0 0 n P) ≤
      B * ENNReal.ofReal ‖u (0+n)‖ * ENNReal.ofReal ‖v (0+n)‖ := by
  intro d B
  let M := trialPrescribedBlock A c β
  let N := pairEnergyNormalizedKernel (M 2 2)
  let e (p : Shell 2) := ENNReal.ofReal (total p).1
  let K (z : Shell 2 × Shell 2) := ‖N z.1 z.2 i j‖ₑ * e z.1
  let L (z : Shell 2 × Shell 2) := ‖N z.1 z.2 i j‖ₑ * e z.2
  let U := fixedTotalOccupationSumWave u
  let V := fixedTotalOccupationSumWave v
  have he : Measurable e := by unfold e total nullVec; fun_prop
  have hn : Measurable (fun z : Shell 2 × Shell 2 => N z.1 z.2 i j) :=
    measurable_pairEnergyNormalizedKernel (measurable_trialPairBlock A c β hβ) i j
  have hk : Measurable K := hn.enorm.mul (he.comp measurable_fst)
  have hl : Measurable L := hn.enorm.mul (he.comp measurable_snd)
  have hfactor : ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 0 n P,
      let p := spectatorActiveShell 0 n z.1
      let q := spectatorActiveShell 0 n z.2
      ‖M 2 2 p q i j‖ₑ ≤ K (p,q) ^ (1/2 : ℝ) * L (p,q) ^ (1/2 : ℝ) := by
    have htim := (fixedTotalSpectatorMeasure_fst_quasi 0 0 n P).ae (ae_occupationFibre_activePair_future (0+n) P)
    filter_upwards [htim, ae_fixedTotalSpectatorMeasure_active_total 0 0 n P] with z hzt hz
    let p := spectatorActiveShell 0 n z.1
    let q := spectatorActiveShell 0 n z.2
    have hp : total p ∈ futureCone := by
      simpa only [p, spectatorActiveShell_quartic_eq] using hzt
    have ht : total p = total q := hz
    have hep : 0 < (total p).1 := (norm_nonneg _).trans_lt hp
    change ‖M 2 2 p q i j‖ₑ ≤ (‖N p q i j‖ₑ * e p) ^ (1/2 : ℝ) *
      (‖N p q i j‖ₑ * e q) ^ (1/2 : ℝ)
    have hEq : e q = e p := congrArg (fun x : Four => ENNReal.ofReal x.1) ht.symm
    rw [hEq, half_pow_mul_half_pow]
    have hNorm : e p = ‖((total p).1 : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hep.le]
    rw [hNorm, ← enorm_mul]
    change ‖M 2 2 p q i j‖ₑ ≤ ‖M 2 2 p q i j / ((total p).1 : ℂ) * ((total p).1 : ℂ)‖ₑ
    rw [div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hep.ne')]
  have hleft (Q : Four) (hQ : Q.1 ≤ E) : ∀ᵐ p ∂occupationFibreMeasure 0 Q,
      (∫⁻ q, K (p,q) ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W * e p := by
    filter_upwards [(hrows i j Q hQ).1] with p hp
    change (∫⁻ q, ‖N p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W at hp
    change (∫⁻ q, ‖N p q i j‖ₑ * e p ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W * e p
    exact lintegral_mul_const_le (measurable_kernel_enorm_row N i j hn p) hp (e p)
  have hright (Q : Four) (hQ : Q.1 ≤ E) : ∀ᵐ q ∂occupationFibreMeasure 0 Q,
      (∫⁻ p, L (p,q) ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W * e q := by
    filter_upwards [(hrows i j Q hQ).2] with q hq
    change (∫⁻ p, ‖N p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W at hq
    change (∫⁻ p, ‖N p q i j‖ₑ * e q ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W * e q
    exact lintegral_mul_const_le (measurable_kernel_enorm_column N i j hn q) hq (e q)
  have hEntry := fixedTotalOccupationEntry_weighted_bound M 0 0 n hPE U V i j hk hl hfactor
    (measurable_const.mul he) (measurable_const.mul he) hleft hright
    (measurable_fixedTotalOccupationWave (u (0+n))) (measurable_fixedTotalOccupationWave (v (0+n)))
  have hbudget (x : FixedTotalOccupationSum P hP) :
      (d : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal W * e (spectatorActiveShell 0 n p) *
        mixedFibreDensity (fixedTotalOccupationSumWave x (0+n)) p ∂occupationFibreMeasure (0+n) P) =
        B * ENNReal.ofReal (‖x (0+n)‖ ^ 2) := by
    let F := mixedFibreDensity (fixedTotalOccupationSumWave x (0+n))
    have hFm : Measurable F := measurable_mixedFibreDensity (measurable_fixedTotalOccupationWave (x (0+n)))
    have hFs := mixedFibreDensity_perm (fixedTotalOccupationWave_perm (x (0+n)))
    let G (p : Shell (2+(0+n))) := e (spectatorActiveShell 0 n p) * F p
    have hG : Measurable G := (he.comp (measurable_spectatorActiveShell 0 n)).mul hFm
    have hA := lintegral_fixedTotal_pair_energy n hP hFm hFs
    change (d : ℝ≥0∞) * (∫⁻ p, G p ∂occupationFibreMeasure (0+n) P) = _ at hA
    change (d : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal W * e (spectatorActiveShell 0 n p) * F p
      ∂occupationFibreMeasure (0+n) P) = _
    simp_rw [mul_assoc (ENNReal.ofReal W)]
    change (d : ℝ≥0∞) * (∫⁻ p, ENNReal.ofReal W * G p ∂occupationFibreMeasure (0+n) P) = _
    rw [lintegral_const_mul _ hG, mul_left_comm (d : ℝ≥0∞), hA]
    have hnorm : (∫⁻ q, F q ∂occupationFibreMeasure (0+n) P) = ENNReal.ofReal (‖x (0+n)‖ ^ 2) :=
      fixedTotalOccupationWave_norm (x (0+n))
    rw [hnorm, ← mul_assoc]
  have hroot (r : ℝ) (hr : 0 ≤ r) :
      (B * ENNReal.ofReal (r ^ 2)) ^ (1/2 : ℝ) = B ^ (1/2 : ℝ) * ENNReal.ofReal r := by
    rw [ENNReal.mul_rpow_of_nonneg B _ (by norm_num), ENNReal.ofReal_pow hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (mul_le_mul_of_nonneg_left hEntry (by positivity)).trans_eq ?_
  dsimp only [Pi.mul_apply, U, V]
  rw [← half_pow_mul_half_pow (d : ℝ≥0∞)]
  have hscale (x y : ℝ≥0∞) :
      (d : ℝ≥0∞) ^ (1/2 : ℝ) * (d : ℝ≥0∞) ^ (1/2 : ℝ) * (x ^ (1/2 : ℝ) * y ^ (1/2 : ℝ)) =
        ((d : ℝ≥0∞) * x) ^ (1/2 : ℝ) * ((d : ℝ≥0∞) * y) ^ (1/2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    ac_rfl
  rw [hscale, hbudget u, hbudget v, hroot _ (norm_nonneg _), hroot _ (norm_nonneg _)]
  calc
    _ = (B ^ (1/2 : ℝ) * B ^ (1/2 : ℝ)) * ENNReal.ofReal ‖u (0+n)‖ * ENNReal.ofReal ‖v (0+n)‖ := by ac_rfl
    _ = _ := by rw [half_pow_mul_half_pow]

set_option maxHeartbeats 500000 in
/-- Retain the given absolute, energy-normalized Schur price in the
fixed-total quartic bound on each occupation. -/
theorem fixedTotalTrialPairLifted_count_bound_of_rows (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) {E W : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hrows : ∀ (i j : Spins 2) (Q : Four), Q.1 ≤ E →
      let M := pairEnergyNormalizedKernel (trialPrescribedBlock A c β 2 2)
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W))
    {P : Four} (hP : P ∈ futureCone) (hPE : P.1 ≤ E) (n : ℕ)
    (u v : FixedTotalOccupationSum P hP) :
    ‖fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n
      (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
      ((Fintype.card (Spins 2) : ℝ)^2 * (W * (2 * E))) *
        ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  let d := Fintype.card (Spins 2)
  let C := (d : ℝ)^2 * (W * (2 * E))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let D := Fintype.card (Fin 2 ↪ Fin (2+n))
  let F (i j : Spins 2) := fixedTotalEntry (trialPrescribedBlock A c β) 0 0 n
    (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) i j
  let μ := fixedTotalSpectatorMeasure 0 0 n P
  let B' := ENNReal.ofReal W * ENNReal.ofReal (2 * ((n+1 : ℕ) : ℝ) * E) *
    ENNReal.ofReal ‖u (0+n)‖ * ENNReal.ofReal ‖v (0+n)‖
  have hB' : B' ≤ ENNReal.ofReal (W * (2 * E) * ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (0+n)‖) := by
    dsimp only [B']
    rw [← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    rfl
  have hD : ENNReal.ofReal ((D : ℝ) / 2) ≤ (D : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (div_le_self (Nat.cast_nonneg _) (by norm_num))
  have hIj (i j : Spins 2) : ENNReal.ofReal ((D : ℝ) / 2) * ‖∫ z, F i j z ∂μ‖ₑ ≤ B' := by
    calc
      _ ≤ (D : ℝ≥0∞) * ∫⁻ z, ‖F i j z‖ₑ ∂μ :=
        mul_le_mul' hD (enorm_integral_le_lintegral_enorm _)
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal (2 * ((n+1 : ℕ) : ℝ) * P.1) *
          ENNReal.ofReal ‖u (0+n)‖ * ENNReal.ofReal ‖v (0+n)‖ := by
        simpa only [Nat.zero_add, D, F, μ] using
          fixedTotalTrialPairEntry_count_bound A c β hβ hrows hP hPE n u v i j
      _ ≤ B' := by
        apply mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl) le_rfl
        exact mul_le_mul_of_nonneg_left hPE (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm, fixedTotalLifted]
  change ‖(((√(((2+(0+n)).factorial : ℝ) * (2+(0+n)).factorial) /
      (n.factorial * √((Nat.factorial 2 : ℝ) * Nat.factorial 2))) : ℝ) : ℂ) *
        ∑ i, ∑ j, ∫ z, F i j z ∂μ‖ₑ ≤ _
  have hwick : √(((2+(0+n)).factorial : ℝ) * (2+(0+n)).factorial) /
      (n.factorial * √((Nat.factorial 2 : ℝ) * Nat.factorial 2)) = (D : ℝ) / 2 := by
    simpa only [Nat.zero_add, D] using pair_wick_factor n
  rw [hwick, enorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  change ENNReal.ofReal ((D : ℝ) / 2) * ‖∑ i, ∑ j, ∫ z, F i j z ∂μ‖ₑ ≤ _
  calc
    _ ≤ ∑ i : Spins 2, ∑ j : Spins 2, ENNReal.ofReal ((D : ℝ) / 2) * ‖∫ z, F i j z ∂μ‖ₑ := by
      simp only [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => enorm_sum_le _ _)
    _ ≤ ∑ _i : Spins 2, ∑ _j : Spins 2, B' :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hIj i j
    _ = (d : ℝ≥0∞)^2 * B' := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [pow_two, mul_assoc]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hB' (by positivity)).trans_eq ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      dsimp [C]
      ring

set_option maxHeartbeats 500000 in
/-- The fixed-total trial quartic contributes at most linearly in the
incoming occupation. The constant is uniform in the cutoff and all totals
below the chosen laboratory energy ceiling. -/
theorem fixedTotalTrialPairLifted_count_bound (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) {E : ℝ} (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ E →
      ∀ n (u v : FixedTotalOccupationSum P hP),
        ‖fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
          C * ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  obtain ⟨W, hW, hrows⟩ := fixedTotalPairRows A c β hβ hB hE
  let d := Fintype.card (Spins 2)
  let C := (d : ℝ)^2 * (W * (2 * E))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact ⟨C, hC, fun hP hPE n u v =>
    fixedTotalTrialPairLifted_count_bound_of_rows A c β hβ hW hE hrows hP hPE n u v⟩

end QG.Scalar.Scattering
