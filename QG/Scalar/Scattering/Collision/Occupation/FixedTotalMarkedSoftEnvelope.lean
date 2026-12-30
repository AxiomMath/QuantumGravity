import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedRows
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Square-integrable soft-energy envelope on the exact three-particle fibre. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private invariantMass_total_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
open private measurable_restSoftEnergy from QG.Scalar.Scattering.SoftLimits.Packets.SoftHilbertSchmidt

private theorem restSoftEnergy_shellAt {r s : ℕ} (p : Shell r) (q : Shell s) (a : Fin s)
    (hp : total p ∈ futureCone) {P : Four} (hP : P ∈ futureCone) :
    restSoftEnergy (total (shellAt p (invariantMass P) P))
      (shellAt q (invariantMass P) P a) =
      invariantMass P * restSoftEnergy (total p) (q a) := by
  have hm := invariantMass_pos_of_future P hP
  have hmp := invariantMass_pos_of_future _ hp
  let L := pairBoost P hP
  have hmass := invariantMass_total_shellAt p hP
  unfold restSoftEnergy
  rw [hmass, shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP,
    ordinary_total_momentumMap, total_smul _ hm.le]
  change -minkowski (L.L (invariantMass P • total p))
    (nullVec (momentumMap L (invariantMass P • q a))) / _ = _
  rw [← momentum_null L, L.metric, nullVec_smul_nonneg hm.le]
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right]
  field_simp [hm.ne', hmp.ne']

private theorem soft_log_power_bound (B : ℝ) (hB : 0 < B) (b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m ε : ℝ), 0 < m → B * m ≤ 1 →
      m * (B * m)^6 ≤ ε →
      m^3 * (1 + Real.log (1 / (B * m)))^b / ε ≤ K * ε ^ (-(3/4) : ℝ) := by
  let α : ℝ := 5/4
  let β : ℝ := 1/4
  let J := Real.exp α * (b.factorial : ℝ) / α^b
  refine ⟨J / (B^α * (B^6)^β), by unfold J α β; positivity, ?_⟩
  intro m ε hm hBm hε
  have hB₀ := mul_pos hB hm
  have hε₀ := (mul_pos hm (pow_pos hB₀ 6)).trans_le hε
  have hα : 0 < α := by norm_num [α]
  have hβ : 0 ≤ β := by norm_num [β]
  have hpos : 0 < B^α * (B^6)^β := by positivity
  have hlog := rpow_log_mass_le hα hB₀ hBm le_rfl b
  have hlog₀ : 0 ≤ 1 + Real.log (1 / (B * m)) := by
    have h := Real.log_nonneg ((one_le_div hB₀).mpr hBm)
    linarith
  have hlog' : (B*m)^α * (1 + Real.log (1 / (B*m)))^b ≤ J := by
    simpa only [J, Real.one_rpow, Real.log_one, abs_zero, add_zero, one_pow, mul_one] using hlog
  have hroot : (m * (B*m)^6)^β ≤ ε^β := Real.rpow_le_rpow (by positivity) hε hβ
  have hfactor : (B*m)^α * (m * (B*m)^6)^β = (B^α * (B^6)^β) * m^3 := by
    rw [Real.mul_rpow hB.le hm.le, mul_pow,
      show m * (B^6 * m^6) = B^6 * (m * m^6) by ring,
      Real.mul_rpow (by positivity : 0 ≤ B^6) (by positivity)]
    rw [show m * m^6 = m^7 by ring, ← Real.rpow_natCast m 7, ← Real.rpow_mul hm.le]
    have hx : α + ((7 : ℕ) : ℝ) * β = 3 := by norm_num [α, β]
    rw [mul_mul_mul_comm, ← Real.rpow_add hm, hx, Real.rpow_ofNat]
  have he : ε^β / ε = ε ^ (-(3/4) : ℝ) := by
    rw [show -(3/4) = β - 1 by norm_num [β], Real.rpow_sub hε₀, Real.rpow_one]
  calc
    _ = ((B*m)^α * (1 + Real.log (1/(B*m)))^b * (m*(B*m)^6)^β) /
        (B^α * (B^6)^β) / ε := by
          rw [mul_right_comm, hfactor]
          field_simp [hpos.ne']
    _ ≤ (J * ε^β) / (B^α * (B^6)^β) / ε := by
      gcongr
    _ = _ := by rw [← he]; ring

/-- The Fourier-normalized one-leg measure has a finite inverse
three-halves moment on a bounded ball. -/
private theorem lintegral_softRadial_threeHalves_ne_top :
    (∫⁻ k : Space3, ENNReal.ofReal (legMeasure k * (Ioc (0 : ℝ) 1).indicator
      (fun r : ℝ => r ^ (-(3/2) : ℝ)) ‖k‖)) ≠ ⊤ := by
  let C := ((2 * Real.pi)^3 * 2)
  let g (r : ℝ) := (Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/2) : ℝ)) r
  let F (k : Space3) := ENNReal.ofReal (legMeasure k * g ‖k‖)
  have hg : Measurable g := by
    have he : g = (Ioc (0 : ℝ) 1).indicator (fun r => Real.exp (Real.log r * (-(3/2)))) :=
      indicator_congr fun r hr => Real.rpow_def_of_pos hr.1 _
    rw [he]
    exact (Real.continuous_exp.measurable.comp (Real.measurable_log.mul_const _)).indicator
      measurableSet_Ioc
  have hF : Measurable F := by
    unfold F
    exact ((show Measurable legMeasure by unfold legMeasure; fun_prop).mul
      (hg.comp continuous_norm.measurable)).ennreal_ofReal
  have hrad (n : Angle) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) * F (r • n.val)) =
        ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (C⁻¹ * r^(-(1/2) : ℝ)) := by
    have hn : ‖n.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using n.property
    rw [← show (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 1) =
      volume.restrict (Ioc 0 1) by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr Ioc_subset_Ioi_self], ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    have hr' : 0 < r := hr
    have hnorm : ‖r • n.val‖ = r := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr'.le]
    unfold F g
    rw [hnorm]
    by_cases h : r ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (sq_nonneg r)]
      congr 1
      have he : r * r^(-(3/2) : ℝ) = r^(-(1/2) : ℝ) := by
        nth_rw 1 [← Real.rpow_one r]
        rw [← Real.rpow_add hr']
        congr 1
        norm_num
      rw [← he]
      unfold C legMeasure
      rw [hnorm]
      field_simp [hr'.ne', Real.pi_ne_zero]
    · simp only [indicator_of_notMem h, mul_zero, ENNReal.ofReal_zero]
  have hI : IntegrableOn (fun r : ℝ => C⁻¹ * r^(-(1/2) : ℝ)) (Ioc 0 1) := by
    apply Integrable.const_mul
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < (-(1/2) : ℝ) by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h
  change (∫⁻ k, F k) ≠ ⊤
  rw [lintegral_momentum_polar hF]
  simp_rw [hrad, lintegral_const]
  apply ENNReal.mul_ne_top _ (by unfold solid; finiteness)
  apply ne_top_of_le_ne_top ((hasFiniteIntegral_iff_enorm.mp hI.2).ne)
  exact lintegral_mono fun r => by rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem lintegral_restSoftEnergy_threeHalves (P : Four) (hP : P ∈ futureCone) :
    (∫⁻ k : Space3, ENNReal.ofReal (legMeasure k *
      (Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/2) : ℝ)) (restSoftEnergy P k))) =
    ∫⁻ k : Space3, ENNReal.ofReal (legMeasure k *
      (Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/2) : ℝ)) ‖k‖) := by
  let f (r : ℝ) := (Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/2) : ℝ)) r
  have hsplit (k : Space3) (x : ℝ) : ENNReal.ofReal (legMeasure k * f x) =
      ENNReal.ofReal (legMeasure k) * ENNReal.ofReal (f x) :=
    ENNReal.ofReal_mul (by unfold legMeasure; positivity)
  change (∫⁻ k, ENNReal.ofReal (legMeasure k * f (restSoftEnergy P k))) =
    ∫⁻ k : Space3, ENNReal.ofReal (legMeasure k * f ‖k‖)
  simp_rw [hsplit]
  rw [← lintegral_legMeasure_boostMomentum P hP (fun k => ENNReal.ofReal (f (restSoftEnergy P k)))]
  simp_rw [restSoftEnergy_boostMomentum P hP]

/-- Inverse three-quarters rest soft energy, truncated at unit energy. -/
def fixedTotalMarkedSoftEnvelope (a : Fin 3) (z : Shell 2 × Shell 3) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/4) : ℝ))
    (restSoftEnergy (total z.1) (z.2 a))

theorem nonneg_fixedTotalMarkedSoftEnvelope (a : Fin 3) (z : Shell 2 × Shell 3) :
    0 ≤ fixedTotalMarkedSoftEnvelope a z :=
  indicator_nonneg (fun _ hr => Real.rpow_nonneg (show 0 ≤ _ from hr.1.le) _) _

theorem measurable_fixedTotalMarkedSoftEnvelope (a : Fin 3) :
    Measurable (fixedTotalMarkedSoftEnvelope a) := by
  have h : Measurable (fun z : Shell 2 × Shell 3 => restSoftEnergy (total z.1) (z.2 a)) := by
    unfold restSoftEnergy invariantMass minkowski total nullVec
    fun_prop
  unfold fixedTotalMarkedSoftEnvelope
  change Measurable ((Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/4) : ℝ)) ∘
    (fun z : Shell 2 × Shell 3 => restSoftEnergy (total z.1) (z.2 a)))
  refine Measurable.comp ?_ h
  have he : ((Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/4) : ℝ))) =
      (Ioc (0 : ℝ) 1).indicator (fun r => Real.exp (Real.log r * (-(3/4)))) :=
    indicator_congr fun r hr => Real.rpow_def_of_pos hr.1 _
  rw [he]
  exact (Real.continuous_exp.measurable.comp (Real.measurable_log.mul_const _)).indicator
    measurableSet_Ioc

theorem exists_fixedTotalMarkedSoftEnvelope_square_row :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (D : ℝ) (a : Fin 3),
      FixedTotalMarkedSquareRow (fun z => (fixedTotalMarkedSoftEnvelope a z : ℂ)) D C := by
  let F (r : ℝ) := (Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/2) : ℝ)) r
  let C := phaseTwo univ * (∫⁻ k : Space3, ENNReal.ofReal (legMeasure k * F ‖k‖))
  have : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hTwo : phaseTwo univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨C, ENNReal.mul_ne_top hTwo lintegral_softRadial_threeHalves_ne_top, fun D a => ?_⟩
  let K (z : Shell 2 × Shell 3) := (fixedTotalMarkedSoftEnvelope 2 z : ℂ)
  have hK : Measurable K := Complex.continuous_ofReal.measurable.comp
    (measurable_fixedTotalMarkedSoftEnvelope 2)
  have he : (fun z : Shell 2 × Shell 3 => (fixedTotalMarkedSoftEnvelope a z : ℂ)) =
      fun z => K (z.1, z.2 ∘ markedOutputPermutation a) := by
    funext z
    simp [K, fixedTotalMarkedSoftEnvelope]
  rw [he]
  apply FixedTotalMarkedSquareRow.output_permute hK _ (markedOutputPermutation a)
  apply fixedTotalMarkedSquareRow_of_chart hK
  intro Q hQ _ u
  have he (r : ℝ) : ((Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/4) : ℝ)) r)^2 =
      F r := by
    by_cases hr : r ∈ Ioc (0 : ℝ) 1
    · dsimp only [F]
      rw [indicator_of_mem hr, indicator_of_mem hr, ← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]
      congr 1
      norm_num
    · simp only [F, indicator_of_notMem hr, zero_pow (by decide : 2 ≠ 0)]
  simp only [K, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    fixedTotalMarkedSoftEnvelope, total_boostedRestPair Q hQ, show
      ∀ k v, markedTripleAtTotal Q k v 2 = k from fun _ _ => rfl, he, lintegral_const]
  simp_rw [mul_comm _ (phaseTwo univ)]
  refine (lintegral_mono_set (subset_univ (threeBodySoftDomain Q))).trans_eq ?_
  rw [setLIntegral_univ, lintegral_const_mul' _ _ hTwo]
  unfold F
  rw [lintegral_restSoftEnergy_threeHalves Q hQ]

private theorem envelope_at_scaled_energy {ε t L : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hL : 0 < L) (ht : L ≤ t) :
    (t * ε) ^ (-(3/4) : ℝ) ≤ L ^ (-(3/4) : ℝ) *
      (Ioc (0 : ℝ) 1).indicator (fun r : ℝ => r ^ (-(3/4) : ℝ)) ε := by
  rw [Real.mul_rpow (hL.le.trans ht) hε.1.le, indicator_of_mem hε]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hL ht (by norm_num))
    (Real.rpow_nonneg hε.1.le _)

/-- The actual added mark is bounded on each common shape by a single
square-integrable weight for all transporting masses bounded away from zero. -/
theorem exists_addedMarkSlot_shellAt_softEnvelope (c : Constants) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : CollisionData) (_ : A.Rs ≤ 1/2)
      (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3),
      total p ∈ futureCone → total p = total q → invariantMass (total p) ≤ 1 →
      ∀ P ∈ futureCone, L ≤ invariantMass P →
      ‖addedMarkSlot A c (shellAt p (invariantMass P) P) (shellAt q (invariantMass P) P) a i j‖ ≤
        C * fixedTotalMarkedSoftEnvelope a (p,q) := by
  obtain ⟨B, hB, b, hbound⟩ := exists_markedWindow_tree_boosted_bound c
  obtain ⟨J, hJ, hlog⟩ := soft_log_power_bound c.vertex (vertex_pos c) b
  let C := B * J * L^(-(3/4) : ℝ)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro A hA p q a i j hp hpq hm₀ P hP hLP
  let t := invariantMass P
  let u := shellAt p t P
  let v := shellAt q t P
  let m := invariantMass (total u)
  let ε := restSoftEnergy (total u) (v a)
  let ε₀ := restSoftEnergy (total p) (q a)
  have ht := invariantMass_pos_of_future P hP
  have hm_eq : m = t * invariantMass (total p) := invariantMass_total_shellAt p hP
  have hm : 0 < m := hm_eq ▸ mul_pos ht (invariantMass_pos_of_future _ hp)
  have hu : total u ∈ futureCone := ordinary_total_future_of_mass_pos u hm
  have huv : total u = total v := by
    dsimp only [u, v, t]
    rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP,
      ordinary_total_momentumMap, ordinary_total_momentumMap, total_smul _ ht.le, total_smul _ ht.le, hpq]
  have hε_eq : ε = t * ε₀ := restSoftEnergy_shellAt p q a hp hP
  by_cases hw : markedWindow A c u v a = 0
  · rw [addedMarkSlot_eq_zero_of_window_zero A c u v a i j hw, norm_zero]
    exact mul_nonneg (by unfold C; positivity) (nonneg_fixedTotalMarkedSoftEnvelope a (p,q))
  have cuts := markedWindow_cuts A c u v a hm hw
  have hz : c.vertex * m < 1 := cuts.ceiling.trans_le (hA.trans (by norm_num))
  have hρ : markedRho u v a = ε / m := markedRho_eq_restSoftEnergy u v a
  have hcut₁ := cuts.softLower
  rw [hρ] at hcut₁
  have hlow : m * (c.vertex * m)^6 < ε := by
    simpa only [mul_comm m, markedZ, ← show m = invariantMass (total u) from rfl] using
      (lt_div_iff₀ hm).mp hcut₁
  have hε : 0 < ε := (mul_pos hm (pow_pos (mul_pos (vertex_pos c) hm) 6)).trans hlow
  have hcut₂ := cuts.softUpper
  rw [hρ] at hcut₂
  have hup : ε < m := ((div_lt_iff₀ hm).mp hcut₂).trans_le
    (mul_le_of_le_one_left hm.le (pow_le_one₀ (mul_pos (vertex_pos c) hm).le hz.le))
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 1 := by
    rw [hε_eq] at hε
    rw [hε_eq, hm_eq] at hup
    exact ⟨pos_of_mul_pos_right hε ht.le, ((mul_lt_mul_iff_right₀ ht).mp hup).le.trans hm₀⟩
  have hs : ‖addedMarkSlot A c u v a i j‖ ≤
      ‖(markedWindow A c u v a : ℂ) * treeEntry c u v i j‖ := by
    unfold addedMarkSlot
    rcases j a with ⟨x,y⟩ | ⟨⟩
    · by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
      · simpa only [ite_eq_left h, norm_zero] using
          (norm_nonneg ((markedWindow A c u v a : ℂ) * treeEntry c u v i j))
      · rw [ite_eq_right h, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))
    · exact (norm_zero : ‖(0 : ℂ)‖ = 0).trans_le (norm_nonneg _)
  calc
    _ ≤ ‖(markedWindow A c u v a : ℂ) * treeEntry c u v i j‖ := hs
    _ ≤ B * m^3 * (1 + Real.log (1/(c.vertex*m)))^b / ε :=
      hbound A u v a i j hA hz huv hu hε
    _ ≤ B * (J * ε^(-(3/4) : ℝ)) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hlog m ε hm hz.le hlow.le) hB
    _ ≤ C * fixedTotalMarkedSoftEnvelope a (p,q) := by
      rw [hε_eq, ← mul_assoc]
      unfold C
      rw [mul_assoc (B * J)]
      exact mul_le_mul_of_nonneg_left (envelope_at_scaled_energy hε₀ hL hLP) (mul_nonneg hB hJ)

end QG.Scalar.Scattering
