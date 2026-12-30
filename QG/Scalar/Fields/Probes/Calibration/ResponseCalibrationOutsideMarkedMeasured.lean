import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMarkedCount
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMeasurable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Integrate the measured remainder on the signed outside rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition Scattering

private theorem outsideOrthonormalBand_countable {I : Type*} {A : Set Space3}
    (e : I → QG.Scalar.Laboratory.faceOneBodyBand A) (he : Orthonormal ℂ e) : Countable I := by
  let _ : SecondCountableTopology RealFrameAmbient := inferInstance
  let _ : SecondCountableTopology (QG.Scalar.Laboratory.faceOneBodyBand A) := inferInstance
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (e i) (1/2)) ?_ (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  have hdist : ‖e i - e j‖ < 1 := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (e i) z + dist z (e j) := dist_triangle _ _ _
      _ < _ := by
        rw [dist_comm (e i) z]
        linarith [Metric.mem_ball.mp hi, Metric.mem_ball.mp hj]
  have hsq : ‖e i - e j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), he.inner_eq_zero hij, he.norm_eq_one i, he.norm_eq_one j]
    norm_num
  have hLt := pow_lt_pow_left₀ hdist (norm_nonneg (e i - e j)) (by decide : (2 : ℕ) ≠ 0)
  rw [hsq] at hLt
  norm_num at hLt

/-- The five-leg remainder paired with the signed outside columns. For the incoming
insertion take `markX = some false` and `markY = none`. For the outgoing insertion take
`markX = none` and `markY = some true`. The retained inside counts are exact after removal.
Separability of the physical band supplies countable orthonormal indices for measurability.
-/
theorem responseCalibration_integrateMeasuredFiveTail_markedOutside (c : Constants)
    {L₀ H₀ : ℝ} (hL : 0 < L₀) (hH : 0 ≤ H₀)
    (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    {t : ℝ} (ht : 0 < t) (s : Fin 3 → ℝ)
    (h₀ : L₀ ≤ s 0) (h₀H : 2 * s 0 ≤ H₀) (h₁ : L₀ ≤ s 1) (h₁H : 2 * s 1 ≤ H₀)
    (h₂ : 0 < s 2) (h₂H : s 2 ≤ H₀) (mark : Fin 5 → Option Bool)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (ho : ∀ a, Orthonormal ℂ (e a)) (ε : ℝ) (hε : 0 < ε)
    {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) (hdeg : k + l = 5)
    {H : Hilbert} (S : Sectors H) :
    let J := ResponseCalibrationFiveAnnuli t s
    let B (a : J) := responseCalibrationBand a.val
    let hB (a : J) : MeasurableSet (B a) := measurableSet_Ico.preimage measurable_norm
    let P (i : Fin k) := responseCalibrationFiveAnnulus t s (ω (.inr i))
    let Q (i : Fin l) := responseCalibrationFiveAnnulus t s (ω (.inl i))
    (∀ a b : J, a ≠ b → Disjoint (B a) (B b)) →
    ∃ T : ∀ a, Finset (I a), ∀ {r a₀ : ℝ} (hr : 0 < r) (ha₀ : 0 < a₀)
      {A₀ : Set Space3} (hA₀ : MeasurableSet A₀) (m K K' : ℕ) (n n' : J → ℕ) (x y : H.E) (markX markY : Option Bool),
      (∀ a : J, a.val ≠ a₀ → Disjoint (responseCalibrationOutsideAnnulus a₀) (B a)) →
      (∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P
        {((n a + if a.val = a₀ then 1 else 0 : ℕ) : ℝ)} x = x) →
      (∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P
        {((n' a + if a.val = a₀ then 1 else 0 : ℕ) : ℝ)} y = y) →
      (((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus a₀)
        (responseCalibration_outsideAnnulus_measurable a₀)).spectral S).P {(K : ℝ)} x = x) →
      (((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus a₀)
        (responseCalibration_outsideAnnulus_measurable a₀)).spectral S).P {(K' : ℝ)} y = y) →
      let U := responseCalibrationOutsideMarkedRow S (m+k) c ha₀ hr.le hA₀ markX x
      let V := responseCalibrationOutsideMarkedRow S (m+l) c ha₀ hr.le hA₀ markY y
      let F (i : Spins 1) (b : Space3) :=
        responseCalibrationMeasuredFiveFormTail c j ρ μ g b r t s mark e T ω S m (U i b) (V i b)
      let D := ε * (Real.sqrt (∏ i, (n (P i) : ℝ) / r^2) *
        Real.sqrt (∏ i, (n' (Q i) : ℝ) / r^2))
      (∀ i, Integrable (F i)) ∧
      ‖∑ i : Spins 1, ∫ b, F i b‖ ≤
        (responseCalibrationMarkCost c a₀ markX * responseCalibrationMarkCost c a₀ markY) *
          (D * Real.sqrt ((2 * c.hbar * (min 1 a₀⁻¹ * a₀) / r^2) * K *
            (sectorInner (S.wave (1+(m+k)) x) (S.wave (1+(m+k)) x)).re) *
          Real.sqrt ((2 * c.hbar * (min 1 a₀⁻¹ * a₀) / r^2) * K' *
            (sectorInner (S.wave (1+(m+l)) y) (S.wave (1+(m+l)) y)).re)) := by
  classical
  intro J B hB P Q hd
  obtain ⟨T, hT⟩ := responseCalibration_measured_five_remainder_le c hL hH j hρ hμ hρ₁ hμ₁
    hg hG hgi ht s h₀ h₀H h₁ h₁H h₂ h₂H mark e ho ε hε ω hdeg S hd
  refine ⟨T, ?_⟩
  intro r a₀ hr ha₀ A₀ hA₀ m K K' n n' x y markX markY hd₀ hx' hy' hx hy U V F D
  let _ (a : ℝ) : Countable (I a) := outsideOrthonormalBand_countable (e a) (ho a)
  have hm (i : Spins 1) : AEStronglyMeasurable (F i) volume :=
    (responseCalibration_measuredFiveFormTail_measurable c j ρ μ g r t s mark e T ω S m
      (responseCalibration_outsideMarkedRow_continuous S (m+k) c ha₀ hr.le hA₀ markX x i)
      (responseCalibration_outsideMarkedRow_continuous S (m+l) c ha₀ hr.le hA₀ markY y i)).aestronglyMeasurable
  apply responseCalibration_integrateMarkedOutsidePair S (m+k) (m+l) K K'
    c ha₀ hr hA₀ x y markX markY hx hy (by positivity : 0 ≤ D) hm
  intro i
  filter_upwards with b
  have hpost (N : ℕ) (u : H.E) (d : J → ℕ) (endpointMark : Option Bool)
      (hu : ∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P
        {((d a + if a.val = a₀ then 1 else 0 : ℕ) : ℝ)} u = u) (a : J) :
      let R := responseCalibrationOutsideMarkedRow S N c ha₀ hr.le hA₀ endpointMark u i b
      ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P {(d a : ℝ)} R = R := by
    intro R
    by_cases ha : a.val = a₀
    · have he : B a = responseCalibrationOutsideAnnulus a₀ := by
        change responseCalibrationBand a.val = _
        rw [ha]
        rfl
      have hv := hu a
      simp only [ite_eq_left ha] at hv
      simpa only [he] using responseCalibration_outsideMarkedRow_active_count S N c ha₀ hr.le
        hA₀ endpointMark u i b (d a) (by simpa only [he] using hv)
    · have hv := hu a
      simp only [ite_eq_right ha, add_zero] at hv
      exact responseCalibration_outsideMarkedRow_spectator_count S N c ha₀ hr.le
        hA₀ endpointMark u i b (hB a) (hd₀ a ha) (d a) hv
  have h := (hT b r hr m n n' (U i b) (V i b)
    (responseCalibration_outsideMarkedRow_total S (m+k) c ha₀ hr.le hA₀ markX x i b)
    (responseCalibration_outsideMarkedRow_total S (m+l) c ha₀ hr.le hA₀ markY y i b)
    (hpost (m+k) x n markX hx') (hpost (m+l) y n' markY hy')).2
  change ‖F i b‖ ≤ _ at h
  convert h using 1; dsimp only [D]; ring

end QG.Scalar.Fields
