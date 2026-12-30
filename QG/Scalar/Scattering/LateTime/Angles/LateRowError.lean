import QG.Scalar.Scattering.LateTime.Angles.LateLabChart
import QG.Scalar.Scattering.LateTime.Angles.LateRowVolume
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Transfer a squared angular majorant to the Cartesian scalar row error. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.LogMass

open private late_row_nonzero from QG.Scalar.Scattering.LateTime.Angles.LateLabSupport
open private late_append_floor from QG.Scalar.Scattering.LateTime.Groups.LateIncidentLine

private theorem lateRowError_integral_sq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {f : X → ℂ} (hf : Measurable f) :
    ENNReal.ofReal (‖∫ u, f u ∂ν‖ ^ 2) ≤
      ν univ * ∫⁻ u, ENNReal.ofReal (‖f u‖ ^ 2) ∂ν := by
  have hTwo : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hTwo
    hf.enorm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul] at h
  have hPow (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc
    _ ≤ (∫⁻ u, ‖f u‖ₑ ∂ν) ^ (2 : ℕ) := by
      gcongr
      exact enorm_integral_le_lintegral_enorm f
    _ ≤ (((∫⁻ u, ‖f u‖ₑ ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ)) *
        (ν univ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow, hPow, hPow, mul_comm]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem lateRowError_support {c : Constants} {ϑ : Cutoff} {m l n : ℕ}
    {κ δ μ E D w t : ℝ} {K : KernelRS (2 + m) (2 + l)} {U : Sector (2 + m + n)}
    {a : Spins n} {i : Spins (2 + m)} {j : Spins (2 + l)} {z : Shell n × Shell (2 + l)}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hμ : μ ∈ Ioc (0 : ℝ) 1) (hFloor : δ ≤ lateLegFloor c μ)
    (hE : E ≤ 1) (hU : LateWaveJet c U E μ D) (hK : LateLabFloor κ K)
    (hz : lateConservingRow c ϑ w t K a i j U z ≠ 0) :
    let q := c.hbar • z.2
    ‖z.1‖ ≤ 1 ∧ total q ∈ futureCone ∧ (total q).1 ≤ E ∧ δ ≤ invariantMass (total q) ∧
      ∀ b, κ * δ ^ 8 ≤ ‖q b‖ := by
  intro q
  obtain ⟨p, hp, hu, hk⟩ := late_row_nonzero hz
  obtain ⟨hs, he, hm, _⟩ := late_append_floor hU hμ hu
  have hMass := hFloor.trans hm
  have hP := ordinary_total_future_of_mass_pos p (hδ.trans_le hMass)
  have hLeg := hK p q hp hP (he.trans hE) i j hk
  refine ⟨hs, hp ▸ hP, hp ▸ he, hp ▸ hMass, fun b => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hMass 8) hκ).trans (hLeg b)

/-- An angular squared error on the fixed unit-rest product controls the
Cartesian squared error of the two conserving scalar rows. -/
theorem late_row_error (c : Constants) (ϑ : Cutoff) (m l n : ℕ) {κ : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) 1) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {δ μ E D B : ℝ} {K H : KernelRS (2 + m) (2 + l)} {U : Sector (2 + m + n)}
        {F : Shell (2 + m) × Shell (2 + l) → ℝ≥0∞},
        δ ∈ Ioc (0 : ℝ) 1 → μ ∈ Ioc (0 : ℝ) 1 → δ ≤ lateLegFloor c μ →
        E ≤ 1 → E ≤ c.hbar → 0 ≤ D → 0 ≤ B → LateWaveJet c U E μ D →
        LateLabFloor κ K → LateLabFloor κ H →
        (∀ i j, Measurable (fun z : Shell (2 + m) × Shell (2 + l) => K z.1 z.2 i j)) →
        (∀ i j, Measurable (fun z : Shell (2 + m) × Shell (2 + l) => H z.1 z.2 i j)) →
        Measurable F →
        (∀ p q, total p = total q → total p ∈ futureCone → (total p).1 ≤ E →
          δ ≤ invariantMass (total p) → (∀ a, p a ≠ 0) → (∀ a, q a ≠ 0) →
          ∀ i j, ‖K p q i j‖ ≤ B ∧ ‖H p q i j‖ ≤ B ∧
            ENNReal.ofReal (‖K p q i j - H p q i j‖ ^ 2) ≤ F (restShape p, restShape q)) →
        ∀ (w t : ℝ) (a : Spins n) (i : Spins (2 + m)) (j : Spins (2 + l)),
          (∫⁻ z, ENNReal.ofReal (‖lateConservingRow c ϑ w t K a i j U z -
              lateConservingRow c ϑ w t H a i j U z‖ ^ 2)
            ∂(volume : Measure (Shell n)).prod volume) ≤
            ENNReal.ofReal (C * D ^ 2 / δ ^ b) *
              ∫⁻ z, F z ∂(occupationRestMeasure m).prod (occupationRestMeasure l) := by
  obtain ⟨b, A, hA, hWeight⟩ := late_lab_weight_jet c ϑ m l
  obtain ⟨J, hJ, hVolume⟩ := late_row_volume c l n
  let ν := occupationRestMeasure m
  let V := ν.real univ
  let L := A / κ ^ b
  have hL : 0 ≤ L := div_nonneg hA (pow_nonneg hκ.1.le _)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨16 * b, J * (V * L ^ 2), by positivity, ?_⟩
  intro δ μ E D B K H U F hδ hμ hFloor hE _ hD hB hU hK hH hKm hHm hFm hKer w t a i j
  let η := κ * δ ^ 8
  have hη₀ : 0 < η := mul_pos hκ.1 (pow_pos hδ.1 _)
  have hηδ : η ≤ δ :=
    (mul_le_of_le_one_left (pow_nonneg hδ.1.le _) hκ.2).trans
      (pow_le_of_le_one hδ.1.le hδ.2 (by decide : 8 ≠ 0))
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨hη₀, hηδ.trans hδ.2⟩
  let W := L / δ ^ (8 * b)
  have hW : 0 ≤ W := div_nonneg hL (pow_nonneg hδ.1.le _)
  have hWeightPrice : A / η ^ b = W := by
    dsimp only [W, L, η]
    rw [mul_pow, ← pow_mul, div_div]
  let T := (V * L ^ 2) * D ^ 2 / δ ^ (16 * b)
  have hT : V * (W ^ 2 * D ^ 2) = T := by
    dsimp only [W, T]
    rw [div_pow, ← pow_mul, show (8 * b) * 2 = 16 * b by omega]
    ring
  let Q := fun v : Shell (2 + l) => ∫⁻ u, F (u, v) ∂ν
  have hQ : Measurable Q := hFm.lintegral_prod_left' (μ := ν)
  let G := fun v : Shell (2 + l) => ENNReal.ofReal T * Q v
  have hG : Measurable G := measurable_const.mul hQ
  let d := fun z => lateConservingRow c ϑ w t K a i j U z - lateConservingRow c ϑ w t H a i j U z
  have hPoint (z : Shell n × Shell (2 + l)) (hz : ENNReal.ofReal (‖d z‖ ^ 2) ≠ 0) :
      let q := c.hbar • z.2
      ‖z.1‖ ≤ 1 ∧ total q ∈ futureCone ∧ (total q).1 ≤ 1 ∧ ENNReal.ofReal (‖d z‖ ^ 2) ≤
        G (restShape q) := by
    intro q
    have hdz : d z ≠ 0 := fun he => hz (by simp [he])
    have hSupp : ‖z.1‖ ≤ 1 ∧ total q ∈ futureCone ∧ (total q).1 ≤ E ∧
        δ ≤ invariantMass (total q) ∧ ∀ b, η ≤ ‖q b‖ := by
      by_cases hk : lateConservingRow c ϑ w t K a i j U z = 0
      · have hh : lateConservingRow c ϑ w t H a i j U z ≠ 0 :=
          fun hh => hdz (by simp [d, hk, hh])
        exact lateRowError_support hκ.1.le hδ.1 hμ hFloor hE hU hH hh
      · exact lateRowError_support hκ.1.le hδ.1 hμ hFloor hE hU hK hk
    obtain ⟨hz₁, hP, hqE, hqM, hqLeg⟩ := hSupp
    refine ⟨hz₁, hP, hqE.trans hE, ?_⟩
    let p (u : Shell (2 + m)) (v : Shell (2 + l)) :=
      shellAt u (invariantMass (total v)) (total v)
    let f (u : Shell (2 + m)) := lateSlotInput U a i (z.1, c.hbar⁻¹ • p u q)
    let W₀ (u : Shell (2 + m)) := lateLabWeight c ϑ w t m l (p u q, q)
    let term (R : KernelRS (2 + m) (2 + l)) (u : Shell (2 + m)) :=
      lateLabTerm c ϑ w t R a i j U (p u) z
    have hf (u) : ‖f u‖ ≤ D := hU.size _ _
    have hpMeas (v : Shell (2 + l)) : Measurable (fun u => p u v) := measurable_shellAt_fixed _ _
    have hMeasure : LateLabMeasure (fun u => p u q) (total q) :=
      late_lab_measure hP (MeasurePreserving.id ν)
    have hAt {u : Shell (2 + m)} (hu : total u = (1, 0)) (hfu : f u ≠ 0) :
        ‖W₀ u‖ ≤ W ∧ ‖K (p u q) q i j‖ ≤ B ∧ ‖H (p u q) q i j‖ ≤ B ∧
          ENNReal.ofReal (‖K (p u q) q i j - H (p u q) q i j‖ ^ 2) ≤ F (u, restShape q) := by
      have hnu : U (Fin.append (c.hbar⁻¹ • p u q) z.1) ≠ 0 :=
        fun he => hfu (congrFun he (Fin.append i a))
      have hp := total_shellAt u hu (total q) hP
      have hpLeg (b) : δ ≤ ‖p u q b‖ := hFloor.trans ((late_append_floor hU hμ hnu).2.2.2 b)
      have hpNe (b) : p u q b ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hpLeg b))
      have hqNe (b) : q b ≠ 0 := norm_pos_iff.mp (hη₀.trans_le (hqLeg b))
      have hw := (hWeight η hη (p u q) q hp hP (hqE.trans hE)
        (hηδ.trans hqM) (fun b => hηδ.trans (hpLeg b)) hqLeg w t).2.1
      obtain ⟨hk, hh, hdiff⟩ := hKer (p u q) q hp (hp ▸ hP) (hp ▸ hqE)
        (hp ▸ hqM) hpNe hqNe i j
      exact ⟨hw.trans_eq hWeightPrice, hk, hh, by
        rwa [restShape_shellAt u hu (total q) hP] at hdiff⟩
    have hTermMeas (R : KernelRS (2 + m) (2 + l))
        (hR : Measurable (fun z : Shell (2 + m) × Shell (2 + l) => R z.1 z.2 i j)) :
        Measurable (term R) :=
      measurable_lateLabTerm ϑ w t a i j hU hR hpMeas z
    have hTermInt (R : KernelRS (2 + m) (2 + l))
        (hR : Measurable (fun z : Shell (2 + m) × Shell (2 + l) => R z.1 z.2 i j))
        (hRB : ∀ u, total u = (1, 0) → f u ≠ 0 → ‖R (p u q) q i j‖ ≤ B) :
        Integrable (term R) ν := by
      refine Integrable.of_bound (hTermMeas R hR).aestronglyMeasurable (W * B * D) ?_
      filter_upwards [ae_occupationRestMeasure_total m] with u hu
      change ‖W₀ u * R (p u q) q i j * f u‖ ≤ W * B * D
      by_cases hf₀ : f u = 0
      · simp only [hf₀, mul_zero, norm_zero]
        positivity
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hAt hu hf₀).1 (hRB u hu hf₀) (norm_nonneg _) hW)
        (hf u) (norm_nonneg _) (mul_nonneg hW hB)
    have hiK := hTermInt K (hKm i j) (fun _ hu hf₀ => (hAt hu hf₀).2.1)
    have hiH := hTermInt H (hHm i j) (fun _ hu hf₀ => (hAt hu hf₀).2.2.1)
    have hd : d z = ∫ u, (term K - term H) u ∂ν := by
      change lateConservingRow c ϑ w t K a i j U z - lateConservingRow c ϑ w t H a i j U z = _
      rw [late_lab_integral ϑ w t a i j hU (hKm i j) (hpMeas q) hMeasure,
        late_lab_integral ϑ w t a i j hU (hHm i j) (hpMeas q) hMeasure]
      exact (integral_sub hiK hiH).symm
    have hSq : ∀ᵐ u ∂ν, ENNReal.ofReal (‖(term K - term H) u‖ ^ 2) ≤
        ENNReal.ofReal (W ^ 2 * D ^ 2) * F (u, restShape q) := by
      filter_upwards [ae_occupationRestMeasure_total m] with u hu
      let e := K (p u q) q i j - H (p u q) q i j
      have hTerm : (term K - term H) u = W₀ u * e * f u := by
        change W₀ u * K (p u q) q i j * f u - W₀ u * H (p u q) q i j * f u = _
        simp only [e]
        ring
      rw [hTerm]
      by_cases hf₀ : f u = 0
      · simp [hf₀]
      obtain ⟨hw, _, _, he⟩ := hAt hu hf₀
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      calc
        _ ≤ ENNReal.ofReal (W ^ 2 * ‖e‖ ^ 2 * D ^ 2) := by
          gcongr
          exact hf u
        _ = ENNReal.ofReal (W ^ 2 * D ^ 2) * ENNReal.ofReal (‖e‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          congr 1
          ring
        _ ≤ _ := by gcongr
    rw [hd]
    calc
      _ ≤ ν univ * ∫⁻ u, ENNReal.ofReal (‖(term K - term H) u‖ ^ 2) ∂ν :=
        lateRowError_integral_sq ν ((hTermMeas K (hKm i j)).sub (hTermMeas H (hHm i j)))
      _ ≤ ν univ * ∫⁻ u, ENNReal.ofReal (W ^ 2 * D ^ 2) * F (u, restShape q) ∂ν :=
        mul_le_mul_of_nonneg_left (lintegral_mono_ae hSq) zero_le
      _ = G (restShape q) := by
        have hSlice : Measurable (fun u => F (u, restShape q)) :=
          hFm.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hSlice]
        change ν univ * (ENNReal.ofReal (W ^ 2 * D ^ 2) * Q (restShape q)) =
          ENNReal.ofReal T * Q (restShape q)
        have hν : ENNReal.ofReal V = ν univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
        rw [← hν, ← mul_assoc, ← ENNReal.ofReal_mul hV, hT]
  calc
    _ ≤ ENNReal.ofReal J * ∫⁻ v, G v ∂occupationRestMeasure l :=
      hVolume G hG (fun z => ENNReal.ofReal (‖d z‖ ^ 2)) hPoint
    _ = _ := by
      change ENNReal.ofReal J * (∫⁻ v, ENNReal.ofReal T * Q v ∂occupationRestMeasure l) = _
      rw [lintegral_const_mul'' _ hQ.aemeasurable, ← mul_assoc, ← ENNReal.ofReal_mul hJ]
      change ENNReal.ofReal (J * T) * (∫⁻ v, ∫⁻ u, F (u, v) ∂ν ∂occupationRestMeasure l) = _
      rw [← lintegral_prod_symm' F hFm]
      congr 2
      dsimp only [T]
      ring

end QG.Scalar.Scattering
