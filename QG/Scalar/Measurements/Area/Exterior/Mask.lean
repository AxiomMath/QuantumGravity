import QG.Scalar.Measurements.Area.Exterior.Packet

/-! Restriction to the infrared and bounded-frequency inputs. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Area.Exterior

private theorem bounded_radial_integrable {B : ℝ} {q w : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioi 0))) (hqS : ∀ p ∈ Ioi 0, B < p → q p = 0)
    (hw : Continuous w) : IntegrableOn (fun p => w p*q p) (Ioi 0) := by
  have hSub : Ioc (0 : ℝ) B ⊆ Ioi 0 := fun _ hp => hp.1
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hQ : IntegrableOn q (Ioc 0 B) :=
    (hq.mono_measure (Measure.restrict_mono hSub le_rfl)).integrable (by norm_num)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) B) hw.continuousOn
  have hL : IntegrableOn (fun p => w p*q p) (Ioc 0 B) :=
    hQ.bdd_mul hw.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact hD p ⟨hp.1.le,hp.2⟩)
  have hIt : Integrable ((Ioc (0 : ℝ) B).indicator (fun p => w p*q p)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 hL
  apply hIt.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  by_cases hP : p ≤ B
  · exact indicator_of_mem (show p ∈ Ioc (0 : ℝ) B from ⟨hp,hP⟩) _
  · rw [indicator_of_notMem (fun h : p ∈ Ioc 0 B => hP h.2), hqS p hp (lt_of_not_ge hP), mul_zero]

private def radialBudget (R : ℝ) (n : ℕ) (q : ℝ → ℝ) : ℝ :=
  ∫ p in Ioi (0 : ℝ), ‖Real.sqrt p*q p‖*(p^n*Real.exp (R*p))

private theorem radialBudget_integrable (R : ℝ) (n : ℕ) {B : ℝ} {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioi 0))) (hqS : ∀ p ∈ Ioi 0, B < p → q p = 0) :
    IntegrableOn (fun p : ℝ => ‖Real.sqrt p*q p‖*(p^n*Real.exp (R*p))) (Ioi 0) := by
  have hw : Continuous (fun p : ℝ => Real.sqrt p*(p^n*Real.exp (R*p))) := by fun_prop
  have h := bounded_radial_integrable hq.norm (fun p hp h => by rw [hqS p hp h, norm_zero]) hw
  simpa only [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_right_comm, mul_assoc,
    mul_comm, mul_left_comm] using h

private theorem radialBudget_le (R : ℝ) (hR : 0 ≤ R) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioi 0))) (hqS : ∀ p ∈ Ioi 0, B < p → q p = 0) :
    radialBudget R n q ≤ B^(n+1)*Real.exp (R*B)*Real.sqrt (∫ p in Ioi (0 : ℝ), q p^2) := by
  let F (p : ℝ) := ‖Real.sqrt p*q p‖*(p^n*Real.exp (R*p))
  let K := Ioc (0 : ℝ) B
  let μ := (volume : Measure ℝ).restrict K
  have hK : K ⊆ Ioi 0 := fun _ h => h.1
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hQ : MemLp q 2 μ := hq.mono_measure (Measure.restrict_mono hK le_rfl)
  have hI : Integrable F μ := Integrable.mono_measure (radialBudget_integrable R n hq hqS) (Measure.restrict_mono hK le_rfl)
  have hSupp (p : ℝ) (hp : p ∈ Ioi (0 : ℝ) \ K) : q p = 0 :=
    hqS p hp.1 (lt_of_not_ge fun h => hp.2 ⟨hp.1,h⟩)
  have hNorm : (∫ p, q p^2 ∂μ) = ∫ p in Ioi (0 : ℝ), q p^2 :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hK
      (fun p hp => by rw [hSupp p hp, zero_pow (by decide)])).symm
  have hRestrict : (∫ p, F p ∂μ) = radialBudget R n q :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hK
      (fun p hp => by simp [F, hSupp p hp])).symm
  have hMass : (∫ _ : ℝ, (1 : ℝ)^2 ∂μ) = B := by
    simp [μ, K, Measure.real, hB]
  have hCS₀ := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun p => ‖q p‖)
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _)
    (memLp_const _) (by simpa using hQ.norm)
  have hCS : (∫ p, ‖q p‖ ∂μ) ≤ Real.sqrt B * Real.sqrt (∫ p in Ioi (0 : ℝ), q p^2) := by
    simpa only [one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow, hMass, Real.norm_eq_abs, sq_abs, hNorm,
      show (∫ _ : ℝ, (1 : ℝ) ∂μ) = B by simpa only [one_pow] using hMass] using hCS₀
  rw [← hRestrict]
  calc
    _ ≤ ∫ p, (Real.sqrt B*(B^n*Real.exp (R*B)))*‖q p‖ ∂μ := by
      apply integral_mono_ae hI ((hQ.integrable (by norm_num)).norm.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      have hp₀ := (show 0 < p from hp.1).le
      have hpB : p ≤ B := hp.2
      simp only [F, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      gcongr
    _ ≤ (Real.sqrt B*(B^n*Real.exp (R*B)))*
        (Real.sqrt B*Real.sqrt (∫ p in Ioi (0 : ℝ), q p^2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = (Real.sqrt B)^2*B^n*Real.exp (R*B)*Real.sqrt (∫ p in Ioi (0 : ℝ), q p^2) := by ring
    _ = _ := by rw [Real.sq_sqrt hB, pow_succ]; ring

/-- The small-frequency cost has the factor `β^(M+2)` on the mask
kernel, including scalar degrees above `M` by using order `M+1`. -/
theorem infrared_correction_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (odd : Bool) (M n : ℕ) (β : ℝ) (q : ℝ → ℝ),
      0 ≤ β → Measurable q → MemLp q 2 (volume.restrict (Ioi 0)) →
      (∀ p ∈ Ioi 0, β < p → q p = 0) →
      (n = M+1 ∨ (n = 0 ∧ ∀ m ≤ M, (∫ p in Ioi (0 : ℝ), p^m*(Real.sqrt p*q p)) = 0)) →
      let G (p : ℝ) := (1+p)*(correctedPacket R odd n q p-q p)^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C*(R^(M+1)/((M+1).factorial : ℝ) * (β^(M+2)*Real.exp (R*β) *
          Real.sqrt (∫ p in Ioi (0 : ℝ), q p^2)))^2 := by
  obtain ⟨C,hC,hBound⟩ := correctedPacket_weighted_bound R hR
  refine ⟨C,hC,?_⟩
  intro odd M n β q hβ hq hL hSupp hN
  have hI := bounded_radial_integrable hL hSupp Real.continuous_sqrt
  have hMom (m : ℕ) : IntegrableOn (fun p : ℝ => p^m*(Real.sqrt p*q p)) (Ioi 0) := by
    have hW : Continuous (fun p : ℝ => p^m*Real.sqrt p) := by fun_prop
    simpa only [mul_assoc] using bounded_radial_integrable hL hSupp hW
  have hN' : n = M+1 ∨ n = 0 ∧ ∀ m < M+1,
      IntegrableOn (fun p : ℝ => p^m*(Real.sqrt p*q p)) (Ioi 0) ∧
        (∫ p in Ioi (0 : ℝ), p^m*(Real.sqrt p*q p)) = 0 := by
    rcases hN with h | ⟨h,hm⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, fun m hlt => ⟨hMom m,hm m (Nat.le_of_lt_succ hlt)⟩⟩
  obtain ⟨hG,hB⟩ := hBound odd n (M+1) q hq hI (radialBudget_integrable R _ hL hSupp) hN'
  have hB₀ : 0 ≤ radialBudget R (M+1) q := by
    unfold radialBudget
    apply setIntegral_nonneg measurableSet_Ioi
    intro p hp
    have hp₀ := (show 0 < p from hp).le
    positivity
  have hMono := mul_le_mul_of_nonneg_left (radialBudget_le R hR (M+1) hβ hL hSupp)
    (show 0 ≤ R^(M+1)/((M+1).factorial : ℝ) by positivity)
  refine ⟨hG, hB.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hMono 2) hC.le)⟩

/-- Separate the large-frequency input from the infrared moment fit before
paying the Taylor budget of their difference. -/
theorem difference_correction_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (odd : Bool) (m : ℕ) (T β : ℝ) (y z : ℝ → ℝ),
      0 ≤ β → β ≤ T → Measurable y → Measurable z →
      MemLp y 2 (volume.restrict (Ioi 0)) → MemLp z 2 (volume.restrict (Ioi 0)) →
      (∀ p ∈ Ioi 0, T < p → y p = 0) → (∀ p ∈ Ioi 0, β < p → z p = 0) →
      (∀ j ≤ m, (∫ p in Ioi (0 : ℝ), p^j*(Real.sqrt p*(y p-z p))) = 0) →
      let G (p : ℝ) := (1+p)*(correctedPacket R odd 0 (y-z) p-(y p-z p))^2
      IntegrableOn G (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), G p) ≤
        C*(R^(m+1)/((m+1).factorial : ℝ)*
          (T^(m+2)*Real.exp (R*T)*Real.sqrt (∫ p in Ioi (0 : ℝ), y p^2) +
            β^(m+2)*Real.exp (R*β)*Real.sqrt (∫ p in Ioi (0 : ℝ), z p^2)))^2 := by
  obtain ⟨C,hC,hBound⟩ := correctedPacket_weighted_bound R hR
  refine ⟨C,hC,?_⟩
  intro odd m T β y z hβ hT hy hz hyL hzL hyS hzS hMom
  let q := y-z
  have hqL : MemLp q 2 (volume.restrict (Ioi 0)) := hyL.sub hzL
  have hqS (p : ℝ) (hp : p ∈ Ioi (0 : ℝ)) (h : T < p) : q p = 0 := by
    simp [q, hyS p hp h, hzS p hp (hT.trans_lt h)]
  have hI := bounded_radial_integrable hqL hqS Real.continuous_sqrt
  have hMom' (j : ℕ) (hj : j < m+1) :
      IntegrableOn (fun p : ℝ => p^j*(Real.sqrt p*q p)) (Ioi 0) ∧
      (∫ p in Ioi (0 : ℝ), p^j*(Real.sqrt p*q p)) = 0 := by
    have hW : Continuous (fun p : ℝ => p^j*Real.sqrt p) := by fun_prop
    exact ⟨by simpa only [mul_assoc] using bounded_radial_integrable hqL hqS hW,
      hMom j (Nat.le_of_lt_succ hj)⟩
  obtain ⟨hG,hB⟩ := hBound odd 0 (m+1) q (hy.sub hz) hI
    (radialBudget_integrable R _ hqL hqS) (Or.inr ⟨rfl,hMom'⟩)
  have hDiff : radialBudget R (m+1) q ≤ radialBudget R (m+1) y + radialBudget R (m+1) z := by
    unfold radialBudget
    rw [← integral_add (radialBudget_integrable R _ hyL hyS) (radialBudget_integrable R _ hzL hzS)]
    apply integral_mono_ae (radialBudget_integrable R _ hqL hqS)
      ((radialBudget_integrable R _ hyL hyS).add (radialBudget_integrable R _ hzL hzS))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hp₀ := (show 0 < p from hp).le
    change ‖Real.sqrt p*(y p-z p)‖*(p^(m+1)*Real.exp (R*p)) ≤
      ‖Real.sqrt p*y p‖*(p^(m+1)*Real.exp (R*p)) + ‖Real.sqrt p*z p‖*(p^(m+1)*Real.exp (R*p))
    rw [mul_sub, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  have hB₀ : 0 ≤ radialBudget R (m+1) q := by
    unfold radialBudget
    apply setIntegral_nonneg measurableSet_Ioi
    intro p hp
    have hp₀ := (show 0 < p from hp).le
    positivity
  have hMono := mul_le_mul_of_nonneg_left
    (hDiff.trans (add_le_add (radialBudget_le R hR _ (hβ.trans hT) hyL hyS)
      (radialBudget_le R hR _ hβ hzL hzS))) (show 0 ≤ R^(m+1)/((m+1).factorial : ℝ) by positivity)
  exact ⟨hG, hB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMono 2) hC.le)⟩

end QG.Scalar.Measurements.Area.Exterior
