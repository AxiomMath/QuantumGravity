import QG.Scalar.Scattering.LateTime.Angles.LateAngularWeight
import QG.Scalar.Scattering.LateTime.Angles.LateCutControl

/-! Transfer of the squared rest-shape majorant to the Cartesian angular row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private measurable_jac from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private lateRowError_integral_sq from QG.Scalar.Scattering.LateTime.Angles.LateRowError

private theorem lateAngularError_support {c : Constants} {m l n : ℕ}
    {κ δ : ℝ} {K : KernelRS (2+m) (2+l)} {U : Shell n × Shell (2+m) → ℂ}
    {i : Spins (2+m)} {j : Spins (2+l)} {z : Shell n × Shell (2+l)}
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hK : LateLabFloor κ K)
    (hU : ∀ z, U z ≠ 0 → ‖z.1‖ ≤ 1 ∧ LateLabRegion δ 1 (c.hbar • z.2))
    (hz : lateAngularRow c K i j U z ≠ 0) :
    let q := c.hbar • z.2
    ‖z.1‖ ≤ 1 ∧ total q ∈ futureCone ∧ (total q).1 ≤ 1 ∧ δ ≤ invariantMass (total q) ∧
      ∀ a, κ * δ^8 ≤ ‖q a‖ := by
  intro q
  have hWitness : ∃ p : Shell (2+m), total p = total q ∧
      U (z.1,c.hbar⁻¹ • p) ≠ 0 ∧ K p q i j ≠ 0 := by
    by_contra! h
    apply hz
    unfold lateAngularRow
    refine div_eq_zero_iff.mpr (Or.inl (integral_eq_zero_of_ae ?_))
    filter_upwards [ae_occupationFibreMeasure_total m (total q)] with p hp
    change K p q i j * ((jac c p : ℂ) * U (z.1,c.hbar⁻¹ • p)) = 0
    by_cases hU₀ : U (z.1,c.hbar⁻¹ • p) = 0
    · rw [hU₀, mul_zero, mul_zero]
    · rw [h p hp hU₀, zero_mul]
  obtain ⟨p, hp, hu, hk⟩ := hWitness
  obtain ⟨hs, hRegion⟩ := hU (z.1,c.hbar⁻¹ • p) hu
  simp only [smul_inv_smul₀ c.quantum.ne'] at hRegion
  have hP := hRegion.future hδ
  have hLeg := hK p q hp hP hRegion.energy i j hk
  refine ⟨hs, hp ▸ hP, hp ▸ hRegion.energy, hp ▸ hRegion.mass, fun a => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hRegion.mass 8) hκ).trans (hLeg a)

theorem late_angular_error (c : Constants) (m l n : ℕ) {κ : ℝ} (hκ : κ ∈ Ioc (0:ℝ) 1) :
    ∃ b : ℕ, ∃ C ≥ (0:ℝ),
      ∀ {δ D L : ℝ} {K H : KernelRS (2+m) (2+l)} {U : Shell n × Shell (2+m) → ℂ},
        δ ∈ Ioc (0:ℝ) 1 → 0 ≤ D → 0 ≤ L → Measurable U → (∀ z, ‖U z‖ ≤ D) →
        (∀ z, U z ≠ 0 → ‖z.1‖ ≤ 1 ∧ LateLabRegion δ 1 (c.hbar • z.2)) →
        LateCutKernel κ K → LateCutKernel κ H → LateCutError K H δ L →
        ∀ (i : Spins (2+m)) (j : Spins (2+l)),
          (∫⁻ z, ENNReal.ofReal (‖lateAngularRow c K i j U z - lateAngularRow c H i j U z‖^2)
            ∂(volume : Measure (Shell n)).prod volume) ≤ ENNReal.ofReal (C * D^2 * L / δ^b) := by
  obtain ⟨b, A, hA, hWeight⟩ := late_angular_weight_jet c m l
  obtain ⟨J, hJ, hVolume⟩ := late_row_volume c l n
  let ν := occupationRestMeasure m
  let V := ν.real univ
  let Aκ := A / κ^b
  have hAκ : 0 ≤ Aκ := div_nonneg hA (pow_nonneg hκ.1.le _)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨16 * b, J * (V * Aκ^2), by positivity, ?_⟩
  intro δ D L K H U hδ hD hL hUm hU hSupp hK hH hErr i j
  obtain ⟨B, hB, F, hFm, hErrIntegral, hKer⟩ := hErr
  let η := κ * δ^8
  have hη₀ : 0 < η := mul_pos hκ.1 (pow_pos hδ.1 _)
  have hηδ : η ≤ δ :=
    (mul_le_of_le_one_left (pow_nonneg hδ.1.le _) hκ.2).trans
      (pow_le_of_le_one hδ.1.le hδ.2 (by decide : 8 ≠ 0))
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨hη₀, hηδ.trans hδ.2⟩
  let W := Aκ / δ^(8 * b)
  have hW : 0 ≤ W := div_nonneg hAκ (pow_nonneg hδ.1.le _)
  have hWeightPrice : A / η^b = W := by
    dsimp only [W, Aκ, η]
    rw [mul_pow, ← pow_mul, div_div]
  let T := (V * Aκ^2) * D^2 / δ^(16 * b)
  have hT : V * (W^2 * D^2) = T := by
    dsimp only [W, T]
    rw [div_pow, ← pow_mul, show (8 * b) * 2 = 16 * b by omega]
    ring
  let Q := fun v : Shell (2+l) => ∫⁻ u, F (u,v) ∂ν
  have hQ : Measurable Q := hFm.lintegral_prod_left' (μ := ν)
  let G := fun v : Shell (2+l) => ENNReal.ofReal T * Q v
  have hG : Measurable G := measurable_const.mul hQ
  let d := fun z => lateAngularRow c K i j U z - lateAngularRow c H i j U z
  have hPoint (z : Shell n × Shell (2+l)) (hz : ENNReal.ofReal (‖d z‖^2) ≠ 0) :
      let q := c.hbar • z.2
      ‖z.1‖ ≤ 1 ∧ total q ∈ futureCone ∧ (total q).1 ≤ 1 ∧
        ENNReal.ofReal (‖d z‖^2) ≤ G (restShape q) := by
    intro q
    have hdz : d z ≠ 0 := fun he => hz (by simp [he])
    have hOut : ‖z.1‖ ≤ 1 ∧ total q ∈ futureCone ∧ (total q).1 ≤ 1 ∧
        δ ≤ invariantMass (total q) ∧ ∀ a, η ≤ ‖q a‖ := by
      by_cases hk : lateAngularRow c K i j U z = 0
      · have hh : lateAngularRow c H i j U z ≠ 0 := fun hh => hdz (by simp [d, hk, hh])
        exact lateAngularError_support hκ.1.le hδ.1 hH.forward hSupp hh
      · exact lateAngularError_support hκ.1.le hδ.1 hK.forward hSupp hk
    obtain ⟨hz₁, hP, hqE, hqM, hqLeg⟩ := hOut
    refine ⟨hz₁, hP, hqE, ?_⟩
    let p (u : Shell (2+m)) := shellAt u (invariantMass (total q)) (total q)
    let f (u : Shell (2+m)) := U (z.1,c.hbar⁻¹ • p u)
    let weight (u : Shell (2+m)) := lateAngularWeightLab c m l (p u,q)
    let term (R : KernelRS (2+m) (2+l)) (u : Shell (2+m)) := weight u * R (p u) q i j * f u
    have hpMeas : Measurable p := measurable_shellAt_fixed _ _
    have hMeasure : LateLabMeasure p (total q) := late_lab_measure hP (MeasurePreserving.id ν)
    have hAt {u : Shell (2+m)} (hu : total u = (1,0)) (hfu : f u ≠ 0) :
        ‖weight u‖ ≤ W ∧ ‖K (p u) q i j‖ ≤ B ∧ ‖H (p u) q i j‖ ≤ B ∧
          ENNReal.ofReal (‖K (p u) q i j - H (p u) q i j‖^2) ≤ F (u,restShape q) := by
      have hp := total_shellAt u hu (total q) hP
      have hRegion := (hSupp (z.1,c.hbar⁻¹ • p u) hfu).2
      simp only [smul_inv_smul₀ c.quantum.ne'] at hRegion
      have hpNe (a) : p u a ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hRegion.leg a))
      have hqNe (a) : q a ≠ 0 := norm_pos_iff.mp (hη₀.trans_le (hqLeg a))
      have hw := (hWeight η hη (p u) q hp hP hqE (hηδ.trans hqM)
        (fun a => hηδ.trans (hRegion.leg a)) hqLeg).2.1
      obtain ⟨hk, hh, he⟩ := hKer (p u) q hp (hp ▸ hP) (hp ▸ hqE)
        (hp ▸ hqM) hpNe hqNe i j
      exact ⟨hw.trans_eq hWeightPrice, hk, hh, by
        rwa [restShape_shellAt u hu (total q) hP] at he⟩

    let numerator (R : KernelRS (2+m) (2+l)) (v : Shell (2+m)) :=
      R v q i j * ((jac c v : ℂ) * U (z.1,c.hbar⁻¹ • v))
    have hNumerator (R : KernelRS (2+m) (2+l))
        (hR : Measurable (fun z : Shell (2+m) × Shell (2+l) => R z.1 z.2 i j)) :
        Measurable (numerator R) :=
      (hR.comp (measurable_id'.prodMk measurable_const)).mul
        ((Complex.measurable_ofReal.comp (measurable_jac c (2+m))).mul
          (hUm.comp (measurable_const.prodMk (measurable_id'.const_smul c.hbar⁻¹))))
    let massFactor : ℂ := ((invariantMass (total q)^(2*m) : ℝ) : ℂ)
    have hTerm (R : KernelRS (2+m) (2+l)) (u : Shell (2+m)) :
        term R u = massFactor * numerator R (p u) / (jac c q : ℂ) := by
      simp only [term, weight, massFactor, lateAngularWeightLab, numerator, f,
        Complex.ofReal_inv, div_eq_mul_inv]
      ring
    have hRow (R : KernelRS (2+m) (2+l))
        (hR : Measurable (fun z : Shell (2+m) × Shell (2+l) => R z.1 z.2 i j)) :
        lateAngularRow c R i j U z = ∫ u, term R u ∂ν := by
      have hMass : 0 ≤ invariantMass (total q) := Real.sqrt_nonneg _
      change (∫ v, numerator R v ∂occupationFibreMeasure m (total q)) / (jac c q : ℂ) = _
      change occupationFibreMeasure m (total q) = _ at hMeasure
      rw [hMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hMass _),
        integral_map hpMeas.aemeasurable (hNumerator R hR).aestronglyMeasurable,
        Complex.real_smul, ← integral_const_mul, ← integral_div]
      simp only [hTerm, massFactor, ν]
    have hTermMeas (R : KernelRS (2+m) (2+l))
        (hR : Measurable (fun z : Shell (2+m) × Shell (2+l) => R z.1 z.2 i j)) :
        Measurable (term R) := by
      have he : term R = fun u => massFactor * numerator R (p u) / (jac c q : ℂ) :=
        funext (hTerm R)
      rw [he]
      exact (((hNumerator R hR).comp hpMeas).const_mul massFactor).div_const _
    have hTermInt (R : KernelRS (2+m) (2+l))
        (hR : Measurable (fun z : Shell (2+m) × Shell (2+l) => R z.1 z.2 i j))
        (hRB : ∀ u, total u = (1,0) → f u ≠ 0 → ‖R (p u) q i j‖ ≤ B) :
        Integrable (term R) ν := by
      refine Integrable.of_bound (hTermMeas R hR).aestronglyMeasurable (W * B * D) ?_
      filter_upwards [ae_occupationRestMeasure_total m] with u hu
      change ‖weight u * R (p u) q i j * f u‖ ≤ W * B * D
      by_cases hf₀ : f u = 0
      · simp only [hf₀, mul_zero, norm_zero]
        positivity
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hAt hu hf₀).1 (hRB u hu hf₀) (norm_nonneg _) hW)
        (hU _) (norm_nonneg _) (mul_nonneg hW hB)
    have hiK := hTermInt K (hK.measurable i j) (fun _ hu hf₀ => (hAt hu hf₀).2.1)
    have hiH := hTermInt H (hH.measurable i j) (fun _ hu hf₀ => (hAt hu hf₀).2.2.1)
    have hd : d z = ∫ u, (term K - term H) u ∂ν := by
      change lateAngularRow c K i j U z - lateAngularRow c H i j U z = _
      rw [hRow K (hK.measurable i j), hRow H (hH.measurable i j)]
      exact (integral_sub hiK hiH).symm
    have hSq : ∀ᵐ u ∂ν, ENNReal.ofReal (‖(term K - term H) u‖^2) ≤
        ENNReal.ofReal (W^2 * D^2) * F (u,restShape q) := by
      filter_upwards [ae_occupationRestMeasure_total m] with u hu
      let e := K (p u) q i j - H (p u) q i j
      have hDiff : (term K - term H) u = weight u * e * f u := by
        change weight u * K (p u) q i j * f u - weight u * H (p u) q i j * f u = _
        dsimp only [e]
        ring
      rw [hDiff]
      by_cases hf₀ : f u = 0
      · simp [hf₀]
      obtain ⟨hw, _, _, he⟩ := hAt hu hf₀
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      calc
        _ ≤ ENNReal.ofReal (W^2 * ‖e‖^2 * D^2) := by
          gcongr
          exact hU _
        _ = ENNReal.ofReal (W^2 * D^2) * ENNReal.ofReal (‖e‖^2) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          congr 1
          ring
        _ ≤ _ := by gcongr
    rw [hd]
    calc
      _ ≤ ν univ * ∫⁻ u, ENNReal.ofReal (‖(term K - term H) u‖^2) ∂ν :=
        lateRowError_integral_sq ν ((hTermMeas K (hK.measurable i j)).sub (hTermMeas H (hH.measurable i j)))
      _ ≤ ν univ * ∫⁻ u, ENNReal.ofReal (W^2 * D^2) * F (u,restShape q) ∂ν :=
        mul_le_mul_of_nonneg_left (lintegral_mono_ae hSq) zero_le
      _ = G (restShape q) := by
        have hSlice : Measurable (fun u => F (u,restShape q)) :=
          hFm.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hSlice]
        change ν univ * (ENNReal.ofReal (W^2 * D^2) * Q (restShape q)) =
          ENNReal.ofReal T * Q (restShape q)
        have hν : ENNReal.ofReal V = ν univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
        rw [← hν, ← mul_assoc, ← ENNReal.ofReal_mul hV, hT]
  have hT₀ : 0 ≤ T := div_nonneg (mul_nonneg (mul_nonneg hV (sq_nonneg _)) (sq_nonneg _))
    (pow_nonneg hδ.1.le _)
  calc
    _ ≤ ENNReal.ofReal J * ∫⁻ v, G v ∂occupationRestMeasure l :=
      hVolume G hG (fun z => ENNReal.ofReal (‖d z‖^2)) hPoint
    _ = ENNReal.ofReal (J * T) * ∫⁻ z, F z ∂ν.prod (occupationRestMeasure l) := by
      change ENNReal.ofReal J * (∫⁻ v, ENNReal.ofReal T * Q v ∂occupationRestMeasure l) = _
      rw [lintegral_const_mul'' _ hQ.aemeasurable, ← mul_assoc, ← ENNReal.ofReal_mul hJ]
      congr 1
      exact (lintegral_prod_symm' F hFm).symm
    _ ≤ ENNReal.ofReal (J * T) * ENNReal.ofReal L :=
      mul_le_mul_of_nonneg_left hErrIntegral zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hJ hT₀)]
      congr 1
      dsimp only [T]
      ring

end QG.Scalar.Scattering
