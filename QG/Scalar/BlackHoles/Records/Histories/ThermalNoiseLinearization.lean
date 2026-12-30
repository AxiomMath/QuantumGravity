import QG.Scalar.BlackHoles.Records.Histories.ThermalNoiseLimit
import QG.Scalar.BlackHoles.Records.Histories.HistorySurprisal

/-! Linearization of the actual mass and prefix surprisal on the live round calendar. -/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Classical Topology Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private def roundDate (k : ℕ) : ℝ := thermalPrefixDate t (t.slots * k)

private def roundMass (π : Path t) (k : ℕ) : ℝ :=
  massLevel d R (prior t π (t.slots * k)) / R

/-- The actual fluctuations at a complete round in signed mass and
surprisal, in the normalization of the transported contact noise. -/
def thermalNoiseActualFluctuation (k : ℕ) (π : Path t) : Fin 2 → ℝ :=
  ![R * (roundMass t π k - t.flow (roundDate t k)),
    (-Real.log (pathLaw t π (t.slots * k)) - thermalEntropyReference t (t.slots * k)) / R]

private def thermalRoundVector (a : ℝ) (r : Fin t.rounds) (π : Path t) : Fin 2 → ℝ :=
  ![thermalRoundCenteredProjection t 1 0 (thermalRoundAbove t a) r Finset.univ π,
    thermalRoundCenteredProjection t 0 1 (thermalRoundAbove t a) r Finset.univ π]

private def thermalRoundBias (a : ℝ) (r : Fin t.rounds) (π : Path t) : Fin 2 → ℝ :=
  ![thermalRoundDriftError t 1 0 a r π, thermalRoundDriftError t 0 1 a r π]

private def thermalDriftVector (d : Mesh) (F : Barrier) (x : ℝ) : Fin 2 → ℝ :=
  ![-drift d F x, production d F x]

private def thermalReferenceIncrement (k : ℕ) : Fin 2 → ℝ :=
  ![t.flow (roundDate t (k+1)) - t.flow (roundDate t k),
    (thermalEntropyReference t (t.slots * (k+1)) - thermalEntropyReference t (t.slots * k)) / R ^ 2]

private theorem roundMass_eq (π : Path t) (r : Fin t.rounds) :
    thermalRoundMass t r π 0 = roundMass t π r.val := by
  simp only [thermalRoundMass, add_zero, roundMass]

private theorem roundMass_step (hR : 0 < R) (r : Fin t.rounds) (π : Path t)
    (hπ : probability t π ≠ 0) (i : Fin t.slots) :
    let u := thermalRoundPort t r i
    thermalRoundMass t r π (i.val + 1) - thermalRoundMass t r π i.val =
      contactLevelIncrement t d.δ u (prior t π u.val) (π u) / R ^ 2 := by
  let u := thermalRoundPort t r i
  have hb : t.slots * r.val + i.val = u.val := by simp only [u, thermalRoundPort_val, Nat.add_comm]
  have ha : t.slots * r.val + (i.val + 1) = u.val + 1 := by rw [← Nat.add_assoc, hb]
  have hpos : contactLaw t u (prior t π u.val) (π u).val ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hπ u (Finset.mem_univ u)
  have hsup := contactLaw_support t u hpos
  simp only [thermalRoundMass, ha, hb, prior_succ t π u, massLevel, gap, Nat.cast_sub hsup,
    contactLevelIncrement]
  field_simp [hR.ne']
  ring

private theorem sum_roundPrefix_succ (f : t.Port → ℝ) (r : Fin t.rounds) :
    (∑ u : t.Port, if u.val < t.slots * (r.val + 1) then f u else 0) -
      (∑ u : t.Port, if u.val < t.slots * r.val then f u else 0) =
      ∑ i : Fin t.slots, f (thermalRoundPort t r i) := by
  let g (u : ℕ) := if h : u < t.slots * t.rounds then f ⟨u,h⟩ else 0
  have hg (u : t.Port) : g u.val = f u := by simp only [g, dite_eq_left u.isLt]
  have hsplit (k : ℕ) (hk : k ≤ t.rounds) :
      (∑ u : t.Port, if u.val < t.slots * k then f u else 0) =
        ∑ j ∈ Finset.range k, ∑ i : Fin t.slots, g (i.val + t.slots * j) := by
    simp only [← hg]
    rw [thermalPrefix_sum_rounds t g (t.slots * k) (Nat.mul_le_mul_left _ hk),
      Nat.mul_div_cancel_left _ t.nonempty, Nat.mul_mod_right, Finset.range_zero,
      Finset.sum_empty, add_zero]
  rw [hsplit _ r.isLt, hsplit _ r.isLt.le, Finset.sum_range_succ, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← thermalRoundPort_val, hg]

private theorem roundMass_eq_raw (hR : 0 < R) (r : Fin t.rounds) (π : Path t)
    (hπ : probability t π ≠ 0) (a : ℝ)
    (hlive : ∀ i : Fin t.slots, a ≤ thermalRoundMass t r π i.val) :
    roundMass t π (r.val + 1) - roundMass t π r.val =
      thermalRoundRawProjection t 1 0 (thermalRoundAbove t a) r π / R ^ 2 := by
  have hh (i : Fin t.slots) : thermalRoundAbove t a (thermalRoundPort t r i)
      (prior t π (thermalRoundPort t r i).val) := by
    simpa only [thermalRoundAbove, thermalRoundMass, thermalRoundPort_val, Nat.add_comm] using hlive i
  unfold thermalRoundRawProjection
  simp only [hh, ite_true, contactCovarianceIncrement, one_mul, zero_mul, add_zero, Finset.sum_div]
  have he : roundMass t π (r.val + 1) = thermalRoundMass t r π t.slots := by
    rw [roundMass, thermalRoundMass, Nat.mul_succ]
  rw [he, ← roundMass_eq t π r]
  calc
    _ = ∑ k ∈ Finset.range t.slots,
        (thermalRoundMass t r π (k + 1) - thermalRoundMass t r π k) := by
      induction t.slots with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => roundMass_step t hR r π hπ i

private theorem roundSurprisal_eq_raw (r : Fin t.rounds) (π : Path t)
    (hπ : probability t π ≠ 0) (a : ℝ)
    (hlive : ∀ i : Fin t.slots, a ≤ thermalRoundMass t r π i.val) :
    -Real.log (pathLaw t π (t.slots * (r.val+1))) - -Real.log (pathLaw t π (t.slots * r.val)) =
      thermalRoundRawProjection t 0 1 (thermalRoundAbove t a) r π := by
  rw [pathLaw_neg_log_eq_contactSurprisal t π _ hπ, pathLaw_neg_log_eq_contactSurprisal t π _ hπ,
    sum_roundPrefix_succ]
  have hh (i : Fin t.slots) : thermalRoundAbove t a (thermalRoundPort t r i)
      (prior t π (thermalRoundPort t r i).val) := by
    simpa only [thermalRoundAbove, thermalRoundMass, thermalRoundPort_val, Nat.add_comm] using hlive i
  simp only [thermalRoundRawProjection, hh, ite_true, contactCovarianceIncrement,
    zero_mul, one_mul, zero_add]

private theorem thermalNoiseActualFluctuation_zero :
    ∀ π : Path t, thermalNoiseActualFluctuation t 0 π = 0 := by
  intro π
  ext i
  fin_cases i <;>
    simp [thermalNoiseActualFluctuation, roundDate, roundMass, prior, pathLaw,
      thermalEntropyReference, thermalPrefixDate, t.solution.2.1]

private theorem thermalNoiseActualFluctuation_increment (hR : 0 < R) (r : Fin t.rounds)
    (π : Path t) (hπ : probability t π ≠ 0) (a : ℝ)
    (hlive : ∀ i : Fin t.slots, a ≤ thermalRoundMass t r π i.val) :
    thermalNoiseActualFluctuation t (r.val + 1) π - thermalNoiseActualFluctuation t r.val π =
      R⁻¹ • (thermalRoundVector t a r π + thermalRoundBias t a r π) +
      R • ((τ₀ d / R ^ 2) • thermalDriftVector d F (roundMass t π r.val) -
        thermalReferenceIncrement t r.val) := by
  have raw (A B : ℝ) :
      thermalRoundRawProjection t A B (thermalRoundAbove t a) r π =
        thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π +
          thermalRoundDriftError t A B a r π +
          thermalRoundDriftReference d F A B (roundMass t π r.val) := by
    rw [thermalRoundRawProjection_eq, thermalRoundDriftError, roundMass_eq]
    ring
  have hm := roundMass_eq_raw t hR r π hπ a hlive
  have hs := roundSurprisal_eq_raw t r π hπ a hlive
  ext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [thermalNoiseActualFluctuation, thermalRoundVector, thermalRoundBias,
      thermalDriftVector, thermalReferenceIncrement, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      cons_val_zero, smul_eq_mul]
    rw [← mul_sub R]
    rw [show (roundMass t π (r.val + 1) - t.flow (roundDate t (r.val+1))) -
        (roundMass t π r.val - t.flow (roundDate t r.val)) =
        (roundMass t π (r.val+1) - roundMass t π r.val) -
          (t.flow (roundDate t (r.val+1)) - t.flow (roundDate t r.val)) by ring]
    rw [hm, raw]
    simp only [thermalRoundDriftReference, one_mul, zero_mul, add_zero]
    field_simp [hR.ne']
    ring
  · simp only [thermalNoiseActualFluctuation, thermalRoundVector, thermalRoundBias,
      thermalDriftVector, thermalReferenceIncrement, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      cons_val_one, cons_val_zero, smul_eq_mul]
    rw [← sub_div, show (-Real.log (pathLaw t π (t.slots * (r.val + 1))) -
        thermalEntropyReference t (t.slots * (r.val+1))) -
        (-Real.log (pathLaw t π (t.slots * r.val)) - thermalEntropyReference t (t.slots * r.val)) =
        (-Real.log (pathLaw t π (t.slots * (r.val+1))) - -Real.log (pathLaw t π (t.slots * r.val))) -
        (thermalEntropyReference t (t.slots * (r.val+1)) -
          thermalEntropyReference t (t.slots * r.val)) by ring]
    rw [hs, raw]
    simp only [thermalRoundDriftReference, one_mul, zero_mul, zero_add]
    field_simp [hR.ne']
    ring


private theorem firstOrder_uniform {a M : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a M, HasDerivAt g (deriv g x) x)
    (hg' : ContinuousOn (deriv g) (Icc a M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Icc a M, ∀ y ∈ Icc a M, |x - y| < η →
      |g x - g y - deriv g y * (x - y)| ≤ ε * |x - y| := by
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg') ε hε
  refine ⟨η, hη, fun x hx y hy hxy => ?_⟩
  let q (z : ℝ) := g z - deriv g y * (z - y)
  have hs := uIcc_subset_Icc hx hy
  have hder (z : ℝ) (hz : z ∈ uIcc x y) :
      HasDerivWithinAt q (deriv g z - deriv g y) (uIcc x y) z := by
    refine ((hg z (hs hz)).sub (((hasDerivAt_id z).sub_const y).const_mul _)).hasDerivWithinAt.congr_deriv ?_
    ring
  have hbound (z : ℝ) (hz : z ∈ uIcc x y) : ‖deriv g z - deriv g y‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hmod _ (hs hz) _ hy ((Real.dist_right_le_of_mem_uIcc hz).trans_lt
      (by simpa only [Real.dist_eq] using hxy))).le
  have h := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound right_mem_uIcc left_mem_uIcc
  simpa only [q, Real.norm_eq_abs, sub_self, mul_zero, sub_zero, sub_right_comm] using h

private theorem thermalDriftVector_firstOrder_uniform (d : Mesh) (F : Barrier)
    {a M ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Icc a M, ∀ y ∈ Icc a M, |x - y| < η →
      ‖thermalDriftVector d F x - thermalDriftVector d F y -
        thermalNoiseJacobian d F y *ᵥ ![x-y, 0]‖ ≤ ε * |x-y| := by
  have hsub : Icc a M ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  obtain ⟨hf, hf'⟩ := thermalDrift_differentiableOn_continuousDeriv d F
  obtain ⟨hg, hg'⟩ := thermalProduction_differentiableOn_continuousDeriv d F
  have hfd (x : ℝ) (hx : x ∈ Icc a M) :
      HasDerivAt (drift d F) (deriv (drift d F) x) x :=
    ((hf x (hsub hx)).differentiableAt (Ioi_mem_nhds (hsub hx))).hasDerivAt
  have hgd (x : ℝ) (hx : x ∈ Icc a M) :
      HasDerivAt (production d F) (deriv (production d F) x) x :=
    ((hg x (hsub hx)).differentiableAt (Ioi_mem_nhds (hsub hx))).hasDerivAt
  obtain ⟨ηf, hηf, hF⟩ := firstOrder_uniform hfd (hf'.mono hsub) hε
  obtain ⟨ηg, hηg, hG⟩ := firstOrder_uniform hgd (hg'.mono hsub) hε
  refine ⟨min ηf ηg, lt_min hηf hηg, fun x hx y hy hxy => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (abs_nonneg _))).2
  intro i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [thermalDriftVector, thermalNoiseJacobian, Pi.sub_apply,
      cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      cons_val_one, zero_mul, add_zero, neg_mul, Real.norm_eq_abs]
    rw [show -drift d F x - -drift d F y - -(deriv (drift d F) y * (x - y)) =
      -(drift d F x - drift d F y - deriv (drift d F) y * (x-y)) by ring, abs_neg]
    exact hF x hx y hy (hxy.trans_le (min_le_left _ _))
  · simp only [thermalDriftVector, thermalNoiseJacobian, Pi.sub_apply,
      cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      cons_val_one, zero_mul, add_zero, Real.norm_eq_abs]
    exact hG x hx y hy (hxy.trans_le (min_le_right _ _))

private theorem thermalReferenceIncrement_error (d : Mesh) (F : Barrier) {M : ℝ}
    (hM : d.θ ≤ M) :
    ∃ C ≥ 0, ∀ {R s₀} (t : Schedule F d R s₀), 0 < R →
      massLevel d R s₀ / R ≤ M → ∀ k : ℕ, roundDate t (k+1) ≤ t.endDate →
      ‖thermalReferenceIncrement t k - (τ₀ d / R ^ 2) •
        thermalDriftVector d F (t.flow (roundDate t k))‖ ≤ C * (τ₀ d / R ^ 2) ^ 2 := by
  have hθ := d.positive.2.2.2.1.1
  obtain ⟨C, hC, hbound⟩ := scheduleFlow_uniform_bound (d := d) (F := F) hM
  obtain ⟨Lf, hLf₀⟩ := drift_lipschitzOnWith d F hθ
  have hLf : LipschitzOnWith Lf (drift d F) (Icc d.θ M) := hLf₀.mono fun _ hx => hx.1
  obtain ⟨Lg, hLg⟩ := production_lipschitzOnWith d F hθ hM
  let K := max (Lf : ℝ) (Lg : ℝ) * C
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro R s₀ t hR hcap k hdate
  let v := roundDate t k
  let y := roundDate t (k+1)
  let h := τ₀ d / R ^ 2
  have hkv : t.slots * k ≤ t.slots * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hv : v ∈ Icc 120 t.endDate := thermalPrefixDate_mem t hR hkv hdate
  have hy : y ∈ Icc 120 t.endDate := thermalPrefixDate_mem t hR le_rfl hdate
  have hvy : v ≤ y := thermalPrefixDate_monotone t hR hkv
  have hh : y - v = h := thermalPrefixDate_step t k
  have hstep : 0 ≤ h := hh ▸ sub_nonneg.mpr hvy
  have hf := scheduleFlow_euler_remainder_le t hcap hbound hLf hv hy hvy
  rw [hh] at hf
  let g (z : ℝ) := production d F (t.flow z)
  have hsub (z : ℝ) (hz : z ∈ Icc v y) : z ∈ Icc 120 t.endDate :=
    ⟨hv.1.trans hz.1, hz.2.trans hy.2⟩
  have hg : IntervalIntegrable g volume v y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hvy]
    exact (production_continuousOn d F).comp
      (fun z hz => ((t.solution.2.2.2 z (hsub z hz)).2.continuousWithinAt).mono hsub)
      (fun z hz => hθ.trans_le (t.solution.2.2.2 z (hsub z hz)).1)
  have hlocal (z : ℝ) (hz : z ∈ Ι v y) : ‖g z - g v‖ ≤ (Lg : ℝ) * C * h := by
    rw [uIoc_of_le hvy] at hz
    have hz' := hsub z ⟨hz.1.le, hz.2⟩
    have hd := hLg.dist_le_mul _ (scheduleFlow_mem_massInterval t hcap hz') _
      (scheduleFlow_mem_massInterval t hcap hv)
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hzm := scheduleFlow_abs_sub_le t hcap hbound hv hz'
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le)] at hzm
    rw [Real.norm_eq_abs, mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left (hzm.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hh, hz.2]) hC.le)) Lg.coe_nonneg)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hlocal
  rw [intervalIntegral.integral_sub hg intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs, hh, abs_of_nonneg hstep] at hb
  have hEnt := thermalEntropyReference_sub t hR hkv hdate
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (sq_nonneg _))).2
  intro i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [thermalReferenceIncrement, thermalDriftVector, Pi.sub_apply, Pi.smul_apply,
      cons_val_zero, Real.norm_eq_abs, smul_eq_mul, mul_neg, sub_neg_eq_add]
    exact hf.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hC.le) (sq_nonneg h))
  · simp only [thermalReferenceIncrement, thermalDriftVector, Pi.sub_apply, Pi.smul_apply,
      cons_val_one, cons_val_zero, Real.norm_eq_abs, smul_eq_mul]
    rw [hEnt, mul_div_cancel_left₀ _ ((pow_ne_zero 2 hR.ne'))]
    exact (hb.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hC.le) (sq_nonneg h))


private theorem thermalRoundVector_project (A B a : ℝ) (r : Fin t.rounds) (π : Path t) :
    thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π =
      A * thermalRoundVector t a r π 0 + B * thermalRoundVector t a r π 1 := by
  simp only [thermalRoundVector, cons_val_zero, cons_val_one, thermalRoundCenteredProjection,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc (u : t.Port) (s : ℕ) (l : Fin (s₀+1)) :
      contactCentered t (contactCovarianceIncrement t A B) u s l =
        A * contactCentered t (contactCovarianceIncrement t 1 0) u s l +
          B * contactCentered t (contactCovarianceIncrement t 0 1) u s l := by
    simp only [contactCentered, contactCovarianceIncrement, mul_add, one_mul, zero_mul, zero_add,
      add_zero, Finset.sum_add_distrib, mul_left_comm (contactLaw t u s _), ← Finset.mul_sum]
    ring
  simp only [thermalRoundCenteredContact, hc]
  split_ifs <;> simp only [mul_zero, add_zero]

private def thermalLinearizedTransport (r : Fin t.rounds) : Matrix (Fin 2) (Fin 2) ℝ :=
  thermalNoiseTransport t (roundDate t (r.val+1)) (roundDate t r.val)

private def thermalLinearizedEuler (r : Fin t.rounds) : Matrix (Fin 2) (Fin 2) ℝ :=
  thermalNoiseEulerStep d F (t.flow (roundDate t r.val)) (τ₀ d / R ^ 2)

private def thermalMassFluctuationVector (r : Fin t.rounds) (π : Path t) : Fin 2 → ℝ :=
  ![thermalNoiseActualFluctuation t r.val π 0, 0]

private theorem linearMap_massOnly (f : Matrix (Fin 2) (Fin 2) ℝ) (hf : ∀ i, f i 1 = 0)
    (z : Fin 2 → ℝ) : f *ᵥ z = f *ᵥ ![z 0, 0] := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    hf, zero_mul, add_zero]

private theorem transportMinusEuler_massOnly (r : Fin t.rounds) (z : Fin 2 → ℝ) :
    (thermalLinearizedEuler t r - thermalLinearizedTransport t r) *ᵥ z =
      (thermalLinearizedEuler t r - thermalLinearizedTransport t r) *ᵥ ![z 0, 0] := by
  apply linearMap_massOnly
  intro i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    simp [thermalLinearizedEuler, thermalLinearizedTransport, thermalNoiseEulerStep,
      thermalNoiseTransport, thermalNoiseJacobian]

private theorem norm_massFluctuationVector (r : Fin t.rounds) (π : Path t) :
    ‖thermalMassFluctuationVector t r π‖ = |thermalNoiseActualFluctuation t r.val π 0| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [thermalMassFluctuationVector, Real.norm_eq_abs]
  · simpa only [thermalMassFluctuationVector, cons_val_zero, Real.norm_eq_abs] using
      (norm_le_pi_norm (thermalMassFluctuationVector t r π) 0)

private def thermalNonlinearDrift (r : Fin t.rounds) (π : Path t) : Fin 2 → ℝ :=
  let x := roundMass t π r.val
  let y := t.flow (roundDate t r.val)
  thermalDriftVector d F x - thermalDriftVector d F y -
    thermalNoiseJacobian d F y *ᵥ ![x - y, 0]

/-- The residual in the one-round recurrence with exact flow transport,
including actual predictable drift, first-order Taylor, and time integration errors. -/
def thermalNoiseLinearizationResidual (a : ℝ) (r : Fin t.rounds) (π : Path t) : Fin 2 → ℝ :=
  let h := τ₀ d / R ^ 2
  R⁻¹ • thermalRoundBias t a r π +
    R • (h • thermalNonlinearDrift t r π) +
    R • (h • thermalDriftVector d F (t.flow (roundDate t r.val)) -
      thermalReferenceIncrement t r.val) +
    (thermalLinearizedEuler t r - thermalLinearizedTransport t r) *ᵥ
      thermalMassFluctuationVector t r π

private theorem thermalNoiseActualFluctuation_step (hR : 0 < R) (r : Fin t.rounds)
    (π : Path t) (hπ : probability t π ≠ 0) (a : ℝ)
    (hlive : ∀ i : Fin t.slots, a ≤ thermalRoundMass t r π i.val) :
    thermalNoiseActualFluctuation t (r.val+1) π =
      thermalLinearizedTransport t r *ᵥ thermalNoiseActualFluctuation t r.val π +
        (R⁻¹ • thermalRoundVector t a r π + thermalNoiseLinearizationResidual t a r π) := by
  let Z := thermalNoiseActualFluctuation t r.val π
  let A := thermalNoiseJacobian d F (t.flow (roundDate t r.val))
  let e := roundMass t π r.val - t.flow (roundDate t r.val)
  let step := τ₀ d / R ^ 2
  have hAz : A *ᵥ Z = R • (A *ᵥ ![e, 0]) := by
    rw [← Matrix.mulVec_smul]
    have hcol (i : Fin 2) : A i 1 = 0 := by
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> rfl
    have heq : (![Z 0, 0] : Fin 2 → ℝ) = R • ![e, 0] := by
      funext i
      fin_cases i <;> simp [Z, e, thermalNoiseActualFluctuation]
    exact (linearMap_massOnly A hcol Z).trans (congrArg (A *ᵥ ·) heq)
  have hStep := thermalNoiseActualFluctuation_increment t hR r π hπ a hlive
  rw [sub_eq_iff_eq_add] at hStep
  rw [hStep]
  unfold thermalNoiseLinearizationResidual
  change _ = thermalLinearizedTransport t r *ᵥ Z +
    (R⁻¹ • thermalRoundVector t a r π + (R⁻¹ • thermalRoundBias t a r π +
      R • (step • thermalNonlinearDrift t r π) +
      R • (step • thermalDriftVector d F (t.flow (roundDate t r.val)) -
        thermalReferenceIncrement t r.val) +
      (thermalLinearizedEuler t r - thermalLinearizedTransport t r) *ᵥ ![Z 0,0]))
  rw [← transportMinusEuler_massOnly]
  simp only [thermalLinearizedEuler, thermalNoiseEulerStep, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change _ = thermalLinearizedTransport t r *ᵥ Z + (R⁻¹ • thermalRoundVector t a r π +
    (R⁻¹ • thermalRoundBias t a r π + R • (step • thermalNonlinearDrift t r π) +
      R • (step • thermalDriftVector d F (t.flow (roundDate t r.val)) - thermalReferenceIncrement t r.val) +
      (Z + step • (A *ᵥ Z) - thermalLinearizedTransport t r *ᵥ Z)))
  rw [hAz]
  simp only [thermalNonlinearDrift, smul_add, smul_sub, smul_smul]
  rw [mul_comm step R]
  module

private theorem thermalNoisePropagatedPair_from_roundVector {n : ℕ} (hn : n ≤ t.rounds)
    (a : ℝ) (π : Path t) :
    (fun i => thermalNoisePropagatedPair t hn a π i) =
      ∑ k : Fin n, thermalNoiseTransport t (roundDate t n) (roundDate t (k.val+1)) *ᵥ
        (R⁻¹ • thermalRoundVector t a (Fin.castLE hn k) π) := by
  ext i
  have h (k : Fin n) (j : Fin 2) :
      thermalNoiseRoundTransportRow t (fun j => if i = j then 1 else 0)
        (thermalPrefixDate t (t.slots * n)) (Fin.castLE hn k) j =
      thermalNoiseTransport t (roundDate t n) (roundDate t (k.val+1)) i j := by
    simp only [thermalNoiseRoundTransportRow, one_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, roundDate, Fin.val_castLE]
  change thermalNoisePropagatedProjection t hn a (fun j => if i = j then 1 else 0) π = _
  simp only [thermalNoisePropagatedProjection, h, Finset.sum_apply,
    thermalRoundVector_project, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- On a supported path that survives every contact through the terminal
round, the actual fluctuation differs from the stopped transported pair by
exact transport of the local residuals. -/
theorem thermalNoiseActualFluctuation_eq_propagated_add_residual (hR : 0 < R)
    {n : ℕ} (hn : n ≤ t.rounds) (hdate : thermalPrefixDate t (t.slots * n) ≤ t.endDate)
    (a : ℝ) (π : Path t) (hπ : probability t π ≠ 0)
    (hlive : ∀ j < t.slots * n, a ≤ massLevel d R (prior t π j) / R) :
    thermalNoiseActualFluctuation t n π =
      (fun i => thermalNoisePropagatedPair t hn a π i) +
      ∑ k : Fin n, thermalNoiseTransport t (roundDate t n) (roundDate t (k.val+1)) *ᵥ
        thermalNoiseLinearizationResidual t a (Fin.castLE hn k) π := by
  let I (k : ℕ) : Fin 2 → ℝ := if hk : k < t.rounds then
    R⁻¹ • thermalRoundVector t a ⟨k, hk⟩ π + thermalNoiseLinearizationResidual t a ⟨k, hk⟩ π
    else 0
  have ht (k : ℕ) (hk : k ≤ n) : roundDate t k ∈ Icc 120 t.endDate :=
    thermalPrefixDate_mem t hR (Nat.mul_le_mul_left _ hk) hdate
  have hstep (k : ℕ) (hk : k < n) :
      thermalNoiseActualFluctuation t (k+1) π =
        thermalNoiseTransport t (roundDate t (k+1)) (roundDate t k) *ᵥ
          thermalNoiseActualFluctuation t k π + I k := by
    have hkr := hk.trans_le hn
    have ha (i : Fin t.slots) : a ≤ thermalRoundMass t ⟨k,hkr⟩ π i.val := by
      apply hlive
      have hj := Nat.add_lt_add_left i.isLt (t.slots * k)
      rw [← Nat.mul_succ] at hj
      exact hj.trans_le (Nat.mul_le_mul_left _ hk)
    simpa only [I, dite_eq_left hkr, thermalLinearizedTransport] using
      thermalNoiseActualFluctuation_step t hR ⟨k,hkr⟩ π hπ a ha
  rw [thermalNoiseTransport_recurrence t (roundDate t) (fun k => thermalNoiseActualFluctuation t k π)
    I n ht hstep, thermalNoiseActualFluctuation_zero, Matrix.mulVec_zero, zero_add,
    thermalNoisePropagatedPair_from_roundVector]
  rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [I, dite_eq_left (k.isLt.trans_le hn), Matrix.mulVec_add]
    rfl)


private theorem thermalNoiseLinearizationResidual_bound (hR : 0 < R) (r : Fin t.rounds)
    (π : Path t) (a : ℝ) {ε C : ℝ} (hh : 0 ≤ τ₀ d / R ^ 2)
    (hTaylor : ‖thermalNonlinearDrift t r π‖ ≤
      ε * |roundMass t π r.val - t.flow (roundDate t r.val)|)
    (hTime : ‖thermalReferenceIncrement t r.val - (τ₀ d / R ^ 2) •
      thermalDriftVector d F (t.flow (roundDate t r.val))‖ ≤ C * (τ₀ d / R ^ 2) ^ 2)
    (hStep : ‖(thermalLinearizedTransport t r - thermalLinearizedEuler t r) *ᵥ
      thermalMassFluctuationVector t r π‖ ≤
      ε * (τ₀ d / R ^ 2) * ‖thermalMassFluctuationVector t r π‖) :
    ‖thermalNoiseLinearizationResidual t a r π‖ ≤
      (|thermalRoundDriftError t 1 0 a r π| + |thermalRoundDriftError t 0 1 a r π|) / R +
      (2 * ε * (τ₀ d / R ^ 2)) * |thermalNoiseActualFluctuation t r.val π 0| +
      R * C * (τ₀ d / R ^ 2) ^ 2 := by
  let h := τ₀ d / R ^ 2
  let E := |thermalNoiseActualFluctuation t r.val π 0|
  have hT : ‖R • (h • thermalNonlinearDrift t r π)‖ ≤ ε * h * E := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hh]
    have hE : E = R * |roundMass t π r.val - t.flow (roundDate t r.val)| := by
      simp only [E, thermalNoiseActualFluctuation, cons_val_zero, abs_mul, abs_of_pos hR]
    rw [hE]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTaylor hh) hR.le).trans_eq (by ring)
  have hF : ‖R • (h • thermalDriftVector d F (t.flow (roundDate t r.val)) -
      thermalReferenceIncrement t r.val)‖ ≤ R * C * h ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hTime hR.le).trans_eq (by ring)
  have hL : ‖(thermalLinearizedEuler t r - thermalLinearizedTransport t r) *ᵥ
      thermalMassFluctuationVector t r π‖ ≤ ε * h * E := by
    rw [← neg_sub, Matrix.neg_mulVec, norm_neg]
    exact hStep.trans_eq (by rw [norm_massFluctuationVector])
  have hB :
      ‖R⁻¹ • thermalRoundBias t a r π‖ ≤
        (|thermalRoundDriftError t 1 0 a r π| + |thermalRoundDriftError t 0 1 a r π|) / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).2
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simpa only [thermalRoundBias, cons_val_zero, Real.norm_eq_abs] using
        le_add_of_nonneg_right (abs_nonneg (thermalRoundDriftError t 0 1 a r π))
    · simpa only [thermalRoundBias, cons_val_one, cons_val_zero, Real.norm_eq_abs] using
        le_add_of_nonneg_left (abs_nonneg (thermalRoundDriftError t 1 0 a r π))
  unfold thermalNoiseLinearizationResidual
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hB hT)) hF)) hL)).trans_eq
      (by ring)

private theorem roundMass_le_start (hR : 0 < R) (π : Path t) (k : ℕ) :
    roundMass t π k ≤ massLevel d R s₀ / R := by
  apply div_le_div_of_nonneg_right _ hR.le
  apply mul_le_mul_of_nonneg_right _ (div_nonneg d.positive.2.1.le hR.le)
  exact Nat.cast_le.mpr (Nat.sub_le _ _)

private theorem noisePeriod_pos (d : Mesh) : 0 < τ₀ d := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

/-- At fixed mesh and barrier, the pathwise linearization remainder on a
live window is bounded by accumulated predictable drift, an arbitrarily
small multiple of the time average of scaled mass error, and the vanishing
Euler quadrature term. The transport and quadrature constants are independent
of the tolerance in the first-order estimate. -/
theorem thermalNoiseLinearization_pathwise_uniform (d : Mesh) (F : Barrier)
    {a M H : ℝ} (ha : 0 < a) (haθ : a ≤ d.θ) (hM : d.θ ≤ M) (hH : 0 < H) :
    ∃ C ≥ 1, ∃ D₀ ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∃ η > 0,
      ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀} (t : Schedule F d R s₀),
        massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
        ∀ {n : ℕ} (hn : n ≤ t.rounds), thermalPrefixDate t (t.slots * n) ≤ t.endDate →
        ∀ π : Path t, probability t π ≠ 0 →
        (∀ j < t.slots * n, a ≤ massLevel d R (prior t π j) / R) →
        ¬ thermalNoiseRoundMassError t hn (thermalNoiseRoundReferenceMass t) η π →
        ‖thermalNoiseActualFluctuation t n π - (fun i => thermalNoisePropagatedPair t hn a π i)‖ ≤
          C * ((∑ k : Fin n, (|thermalRoundDriftError t 1 0 a (Fin.castLE hn k) π| +
            |thermalRoundDriftError t 0 1 a (Fin.castLE hn k) π|)) / R +
            ε * (τ₀ d / R ^ 2) * (∑ k : Fin n, |thermalNoiseActualFluctuation t k.val π 0|) +
            D₀ / R) := by
  obtain ⟨C, hC, hTransport⟩ := thermalNoiseTransport_mulVec_bound d F (b := M) ha
  obtain ⟨K, hK, hTime⟩ := thermalReferenceIncrement_error d F hM
  let D₀ := H * K * (τ₀ d) ^ 2
  refine ⟨C, hC, D₀, by dsimp only [D₀]; positivity, ?_⟩
  intro ε hε
  obtain ⟨η, hη, hTaylor⟩ := thermalDriftVector_firstOrder_uniform d F (M := M) ha (half_pos hε)
  obtain ⟨h₀, hh₀, hsmall⟩ := thermalNoiseTransport_euler_consistency d F (b := M) ha (half_pos hε)
  refine ⟨η, hη, ?_⟩
  have hlim : Tendsto (fun R : ℝ => τ₀ d / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hh₀)]
    with R hR hStep
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hround n hn hdate π hπ hlive hclose
  let h := τ₀ d / R ^ 2
  have hh : 0 ≤ h := div_nonneg (noisePeriod_pos d).le (sq_nonneg R)
  have hd (k : ℕ) (hk : k ≤ n) : roundDate t k ∈ Icc 120 t.endDate :=
    thermalPrefixDate_mem t hR (Nat.mul_le_mul_left _ hk) hdate
  have hmass (y : ℝ) (hy : y ∈ Icc 120 t.endDate) : t.flow y ∈ Icc a M :=
    ⟨haθ.trans (scheduleFlow_mem_massInterval t hcap hy).1,
      (scheduleFlow_mem_massInterval t hcap hy).2⟩
  have hport (k : Fin n) : t.slots * k.val < t.slots * n :=
    Nat.mul_lt_mul_of_pos_left k.isLt t.nonempty
  have hres (k : Fin n) :
      ‖thermalNoiseLinearizationResidual t a (Fin.castLE hn k) π‖ ≤
        (|thermalRoundDriftError t 1 0 a (Fin.castLE hn k) π| +
          |thermalRoundDriftError t 0 1 a (Fin.castLE hn k) π|) / R +
        (ε * h) * |thermalNoiseActualFluctuation t k.val π 0| + R * K * h ^ 2 := by
    let r := Fin.castLE hn k
    let x := roundDate t k.val
    let y := roundDate t (k.val+1)
    have hx := hd k.val k.isLt.le
    have hy := hd (k.val+1) k.isLt
    have hxy : x ≤ y := thermalPrefixDate_monotone t hR (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hδ : y - x = h := thermalPrefixDate_step t k.val
    have hactual : roundMass t π k.val ∈ Icc a M :=
      ⟨hlive _ (hport k), (roundMass_le_start t hR π k.val).trans hcap⟩
    have hη : |roundMass t π k.val - t.flow x| < η := by
      apply lt_of_not_ge
      intro hbad
      exact hclose ⟨k, ⟨0,t.nonempty⟩, by
        simpa only [roundMass_eq, Fin.val_castLE, x, roundDate, thermalNoiseRoundReferenceMass]
          using hbad⟩
    have hT := hTaylor _ hactual _ (hmass x hx) hη
    have hU := hTime t hR hcap k.val hy.2
    have hS := hsmall t hxy (hδ.symm ▸ hStep)
      (Icc_subset_Icc hx.1 hy.2)
      (fun q hq => hmass q ⟨hx.1.trans hq.1, hq.2.trans hy.2⟩)
      (thermalMassFluctuationVector t r π)
    rw [hδ] at hS
    exact (thermalNoiseLinearizationResidual_bound t hR r π a hh
      (by exact hT) (by exact hU) (by exact hS)).trans_eq (by
        dsimp only [r, Fin.val_castLE, h]
        ring)
  rw [thermalNoiseActualFluctuation_eq_propagated_add_residual t hR hn hdate a π hπ hlive,
    add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ =>
    hTransport t (hmass _ (hd n le_rfl)) (hmass _ (hd _ k.isLt)) _).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  calc
    _ ≤ ∑ k : Fin n, ((|thermalRoundDriftError t 1 0 a (Fin.castLE hn k) π| +
          |thermalRoundDriftError t 0 1 a (Fin.castLE hn k) π|) / R +
        (ε * h) * |thermalNoiseActualFluctuation t k.val π 0| + R * K * h ^ 2) :=
      Finset.sum_le_sum fun k _ => hres k
    _ = (∑ k : Fin n, (|thermalRoundDriftError t 1 0 a (Fin.castLE hn k) π| +
          |thermalRoundDriftError t 0 1 a (Fin.castLE hn k) π|)) / R +
          ε * h * (∑ k : Fin n, |thermalNoiseActualFluctuation t k.val π 0|) +
          (n : ℝ) * (R * K * h ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      have hcount : (n : ℝ) ≤ H * R ^ 2 := (Nat.cast_le.mpr hn).trans hround
      exact (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq (by
        dsimp only [h, D₀]
        field_simp [hR.ne'])


private theorem stoppedMass_absMean_uniform (d : Mesh) {q H : ℝ} (hq : 0 < q) (_hH : 0 < H) :
    ∃ K > 0, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∀ {F : Barrier} {s₀ : ℕ}
      (t : Schedule F d R s₀), (t.rounds : ℝ) ≤ H * R ^ 2 → ∀ {floor m : ℕ},
      m ≤ t.slots * t.rounds → 1 < D d R floor →
      q ≤ d.rate * massLevel d R floor / R →
      (∑ π : Path t, probability t π *
        |stoppedContactSum t (contactLevelIncrement t d.δ) floor π m|) ≤ K * R := by
  obtain ⟨B, hB, hmoment⟩ := contactLevelCentered_secondExp_decay_uniform (d := d)
    hq (show 0 ≤ q / 4 by positivity) le_rfl
  let r := q / 2
  let Q := (d.list.card : ℝ) * (Real.exp (-r * d.δ) / (1 - Real.exp (-r * d.δ)))
  let C := B * Q * H
  let K := 2 * Real.exp C
  have hr : 0 < r := half_pos hq
  have hδ := d.positive.2.1
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    refine mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_pos _).le ?_)
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hδ]))).le
  have hinv : ∀ᶠ R : ℝ in atTop, R⁻¹ < q / 4 := tendsto_inv_atTop_zero.eventually_lt_const (by positivity)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv] with R hR₁ hRc
  refine ⟨hR₁, ?_⟩
  intro F s₀ t hround floor m hm hd hqfloor
  have hR := zero_lt_one.trans_le hR₁
  let b (u : t.Port) := B * Real.exp (-r * (d.δ * (t.freq u : ℝ)))
  have hb (u : t.Port) : 0 ≤ b u := mul_nonneg hB (Real.exp_pos _).le
  have hlocal (u : t.Port) (s : ℕ) (hfs : floor ≤ s) (hs : s ≤ s₀) :
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t (contactLevelIncrement t d.δ) u s k ^ 2 *
          Real.exp ((q / 4) * |contactCentered t (contactLevelIncrement t d.δ) u s k|))) ≤ b u := by
    have hdim := hd.trans_le (dimension_mono d hR hfs)
    have hs₀ : s ≠ 0 := by
      intro hz
      rw [hz, zeroLevel] at hdim
      exact (Nat.lt_irrefl _) hdim
    have he : ¬ exception t u s := by
      intro he
      rw [he.2.2.2] at hdim
      exact (Nat.lt_irrefl _) hdim
    have hmass : q ≤ d.rate * massLevel d R s / R := by
      refine hqfloor.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
        d.positive.2.2.2.2.2.1.le) hR.le)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfs) (div_nonneg hδ.le hR.le)
    exact hmoment t hR u s hs hs₀ he hmass
  have hsum : (∑ u : t.Port, b u) ≤ C * R ^ 2 := by
    simp only [b, ← Finset.mul_sum]
    have hfreq : (∑ u : t.Port, Real.exp (-r * (d.δ * (t.freq u : ℝ)))) ≤ (t.rounds : ℝ) * Q :=
      by simpa only [Q, ← mul_assoc] using contactFrequency_exp_sum_le t hr
    calc
      _ ≤ B * ((t.rounds : ℝ) * Q) := mul_le_mul_of_nonneg_left hfreq hB
      _ ≤ B * ((H * R^2) * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hround hQ) hB
      _ = _ := by dsimp only [C]; ring
  have hθ : |R⁻¹| ≤ q / 4 := by simpa only [abs_of_pos (inv_pos.mpr hR)] using hRc.le
  let Z := stoppedContactSum t (contactLevelIncrement t d.δ) floor
  have hpos := stoppedContactSum_exp_le t hR _ floor m b hb hθ hlocal hm
  have hneg := stoppedContactSum_exp_le t hR _ floor m b hb
    (show |-R⁻¹| ≤ q / 4 by rwa [abs_neg]) hlocal hm
  rw [neg_sq] at hneg
  have hexp : Real.exp (R⁻¹ ^ 2 * ∑ u : t.Port, b u) ≤ Real.exp C := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by field_simp [hR.ne'])
  have hpoint (z : ℝ) : |z| ≤ R * (Real.exp (R⁻¹ * z) + Real.exp (-R⁻¹ * z)) := by
    have haux : |R⁻¹ * z| ≤ Real.exp (R⁻¹ * z) + Real.exp (-R⁻¹ * z) := by
      by_cases hz : 0 ≤ R⁻¹ * z
      · rw [abs_of_nonneg hz]
        linarith only [Real.add_one_le_exp (R⁻¹ * z), Real.exp_nonneg (-R⁻¹ * z)]
      · rw [abs_of_neg (lt_of_not_ge hz)]
        have ha := Real.add_one_le_exp (-R⁻¹ * z)
        rw [neg_mul] at ha ⊢
        linarith only [ha, Real.exp_nonneg (R⁻¹ * z)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left haux hR.le)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hR), ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  calc
    _ ≤ ∑ π : Path t, probability t π *
        (R * (Real.exp (R⁻¹ * Z π m) + Real.exp (-R⁻¹ * Z π m))) :=
      Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpoint _) (path_probability_nonneg t hR π)
    _ = R * ((∑ π : Path t, probability t π * Real.exp (R⁻¹ * Z π m)) +
          ∑ π : Path t, probability t π * Real.exp (-R⁻¹ * Z π m)) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ R * (Real.exp C + Real.exp C) :=
      mul_le_mul_of_nonneg_left (add_le_add (hpos.trans hexp) (hneg.trans hexp)) hR.le
    _ = _ := by dsimp only [K]; ring

private theorem discrete_absMean_gronwall {u L : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hL : ∀ j, 0 ≤ L j) (hu : ∀ j, 0 ≤ u j) {m : ℕ}
    (hrec : ∀ j ≤ m, u j ≤ A + ∑ i ∈ Finset.range j, L i * u i) :
    ∀ j ≤ m, u j ≤ A * Real.exp (∑ i ∈ Finset.range j, L i) := by
  let v (j : ℕ) := A + ∑ i ∈ Finset.range (min j m), L i * u i
  have hv (j : ℕ) : 0 ≤ v j :=
    add_nonneg hA (Finset.sum_nonneg fun i _ => mul_nonneg (hL i) (hu i))
  have hle (j : ℕ) (hj : j ≤ m) : u j ≤ v j := by simpa only [v, min_eq_left hj] using hrec j hj
  have hstep (j : ℕ) (_ : 0 ≤ j) : v (j+1) ≤ (1 + L j) * v j + 0 := by
    rw [add_zero, add_mul, one_mul]
    by_cases hj : j < m
    · have he : v (j + 1) = v j + L j * u j := by
        simp only [v, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj),
          Finset.sum_range_succ, add_assoc]
      rw [he]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle j hj.le) (hL j))
    · have he : v (j+1) = v j := by
        simp only [v, min_eq_right (by omega : m ≤ j+1), min_eq_right (by omega : m ≤ j)]
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (hL j) (hv j))
  intro j hj
  exact (hle j hj).trans (by
    simpa only [v, Nat.zero_min, Finset.range_zero, Finset.sum_empty,
      Finset.sum_const_zero, add_zero, Nat.Ico_zero_eq_range] using
      discrete_gronwall (b := fun _ => 0) (hv 0) hstep (fun j _ => hL j) (fun _ _ => le_rfl)
        (Nat.zero_le j))


private theorem massFloor_le_of_mass_ge (d : Mesh) {R a : ℝ} (hR : 0 < R) {s : ℕ}
    (h : a ≤ massLevel d R s / R) : thermalMassFloor d a R ≤ s := by
  rw [thermalMassFloor, Nat.ceil_le]
  have hδ := d.positive.2.1
  apply (div_le_iff₀ hδ).mpr
  have he : massLevel d R s / R = (s : ℝ) * d.δ / R^2 := by
    unfold massLevel gap
    field_simp [hR.ne']
  rw [he] at h
  exact (le_div_iff₀ (sq_pos_of_pos hR)).mp h

private def pathWindowMean (E : Path t → Prop) (X : Path t → ℝ) : ℝ :=
  ∑ π : Path t, probability t π * (if E π then X π else 0)

/-- The fluctuation-scale absolute mass error has uniformly bounded mean
on any event whose histories survive the numerical floor through the tested
prefix. The bound uses individual stopped prefix exponential tests and the
summable deterministic tracking weights, so there is no union over dates. -/
theorem thermalNoiseLive_massFluctuation_absMean_uniform (d : Mesh) (F : Barrier)
    {a M H : ℝ} (ha : 0 < a) (hM : d.θ ≤ M) (hH : 0 < H) :
    ∃ J ≥ 0, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∀ {s₀} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ {m : ℕ}, m ≤ t.slots * t.rounds → thermalPrefixDate t m ≤ t.endDate →
      ∀ (E : Path t → Prop),
      (∀ π, E π → ∀ j < m, a ≤ massLevel d R (prior t π j) / R) →
      ∀ k ≤ m, pathWindowMean t E
        (fun π => |R * (massLevel d R (prior t π k) / R - t.flow (thermalPrefixDate t k))|) ≤ J := by
  let q := d.rate * a
  have hq : 0 < q := mul_pos d.positive.2.2.2.2.2.1 ha
  obtain ⟨K, hK, hMom⟩ := stoppedMass_absMean_uniform d hq hH
  let a₀ := min a d.θ
  have ha₀ : 0 < a₀ := lt_min ha d.positive.2.2.2.1.1
  obtain ⟨A, hA, E₀, W, hE₀, hW, hTrack⟩ :=
    thermalContactTracking_uniform (d := d) (F := F) ha₀ (min_le_right _ _) hM hH.le
  let J := (K + E₀) * Real.exp W
  refine ⟨J, by dsimp only [J]; positivity, ?_⟩
  filter_upwards [hMom, hTrack, thermalMassFloor_dimension d ha]
    with R ⟨hR₁, hMom⟩ hTrack ⟨hfloorDim, _⟩
  refine ⟨hR₁, ?_⟩
  intro s₀ t hcap hround m hm hdate E hE k hk
  have hR := zero_lt_one.trans_le hR₁
  let floor := thermalMassFloor d a R
  let L := thermalContactLipschitzWeight t A
  let ref := thermalPrefixReference t
  let weight (π : Path t) := if E π then probability t π else 0
  let dist (π : Path t) (j : ℕ) := |d.δ * (prior t π j : ℝ) - ref j|
  let u (j : ℕ) := ∑ π : Path t, weight π * dist π j
  have hweight (π : Path t) : 0 ≤ weight π ∧ weight π ≤ probability t π := by
    by_cases he : E π
    · simp only [weight, ite_eq_left he, le_refl, and_true]
      exact path_probability_nonneg t hR π
    · simp only [weight, ite_eq_right he, le_refl, true_and]
      exact path_probability_nonneg t hR π
  have hsum : (∑ π : Path t, weight π) ≤ 1 := by
    rw [← path_probability_sum t hR]
    exact Finset.sum_le_sum fun π _ => (hweight π).2
  have hu (j : ℕ) : 0 ≤ u j :=
    Finset.sum_nonneg fun π _ => mul_nonneg (hweight π).1 (abs_nonneg _)
  have hL (j : ℕ) : 0 ≤ L j := thermalContactLipschitzWeight_nonneg t hA j
  have hfloor := (thermalMassFloor_bounds d ha.le hR).1
  have hqfloor : q ≤ d.rate * massLevel d R floor / R := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfloor d.positive.2.2.2.2.2.1.le
  have htrack (j : ℕ) (hj : j ≤ m) := hTrack t hcap hround (hj.trans hm)
    ((thermalPrefixDate_monotone t hR hj).trans hdate)
  have hrec (j : ℕ) (hj : j ≤ m) : u j ≤ K * R + E₀ +
      ∑ i ∈ Finset.range j, L i * u i := by
    let S (π : Path t) := stoppedContactSum t (contactLevelIncrement t d.δ) floor π j
    have hloc (π : Path t) (hπ : weight π ≠ 0) :
        dist π j ≤ |S π| + E₀ + ∑ i ∈ Finset.range j, L i * dist π i := by
      have hp : probability t π ≠ 0 := fun he => hπ (by simp [weight, he])
      have he : E π := by
        by_contra! h
        exact hπ (by simp [weight, h])
      have hstay (i : ℕ) (hi : i < j) : floor ≤ prior t π i :=
        massFloor_le_of_mass_ge d hR (hE π he i (hi.trans_le hj))
      have hsign : d.δ * (prior t π j : ℝ) - ref j = S π +
          (d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π j - ref j) := by
        rw [stoppedContactSum_level_eq t d.δ floor π hp (hj.trans hm) hstay]
        dsimp only [S]
        ring
      change |d.δ * (prior t π j : ℝ) - ref j| ≤ _
      rw [hsign]
      exact ((abs_add_le _ _).trans (add_le_add le_rfl
        ((htrack j hj).2 floor π hfloorDim ((min_le_left a d.θ).trans hfloor) hstay))).trans_eq (by ring)
    have hS : (∑ π : Path t, weight π * |S π|) ≤ K * R :=
      (Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (hweight π).2
        (abs_nonneg (S π))).trans (hMom t hround (hj.trans hm) hfloorDim hqfloor)
    calc
      _ ≤ ∑ π : Path t, weight π * (|S π| + E₀ + ∑ i ∈ Finset.range j, L i * dist π i) := by
        refine Finset.sum_le_sum fun π _ => ?_
        by_cases hπ : weight π = 0
        · simp only [hπ, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hloc π hπ) (hweight π).1
      _ = (∑ π : Path t, weight π * |S π|) + (∑ π : Path t, weight π) * E₀ +
          ∑ i ∈ Finset.range j, L i * u i := by
        simp only [u, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := add_le_add (add_le_add hS ((mul_le_mul_of_nonneg_right hsum hE₀).trans_eq (one_mul _))) le_rfl
  have huK : u k ≤ (K * R + E₀) * Real.exp W := by
    refine (discrete_absMean_gronwall (by positivity) hL hu hrec k hk).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (htrack k hk).1) (by positivity)
  have he (π : Path t) :
      |R * (massLevel d R (prior t π k) / R - t.flow (thermalPrefixDate t k))| =
        dist π k / R := by
    have hh : R * (massLevel d R (prior t π k) / R - t.flow (thermalPrefixDate t k)) =
        (d.δ * (prior t π k : ℝ) - ref k) / R := by
      unfold massLevel gap ref thermalPrefixReference
      field_simp [hR.ne']
    rw [hh, abs_div, abs_of_pos hR]
  calc
    _ = u k / R := by
      simp only [pathWindowMean, he, u, Finset.sum_div]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [weight]
      split_ifs <;> ring
    _ ≤ ((K * R + E₀) * Real.exp W) / R := div_le_div_of_nonneg_right huK hR.le
    _ ≤ J := by
      apply (div_le_iff₀ hR).mpr
      have hE₁ : E₀ ≤ E₀ * R := le_mul_of_one_le_right hE₀ hR₁
      unfold J
      calc
        _ ≤ (K * R + E₀ * R) * Real.exp W :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hE₁) (Real.exp_pos _).le
        _ = _ := by ring


private theorem pathWindowMean_mono (hR : 0 < R) (E : Path t → Prop)
    {X Y : Path t → ℝ} (h : ∀ π, E π → probability t π ≠ 0 → X π ≤ Y π) :
    pathWindowMean t E X ≤ pathWindowMean t E Y := by
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hp : probability t π = 0
  · simp only [hp, zero_mul, le_refl]
  · by_cases he : E π
    · simp only [ite_eq_left he]
      exact mul_le_mul_of_nonneg_left (h π he hp) (path_probability_nonneg t hR π)
    · simp only [ite_eq_right he, le_refl]

private theorem pathWindowMean_add (E : Path t → Prop) (X Y : Path t → ℝ) :
    pathWindowMean t E (fun π => X π + Y π) = pathWindowMean t E X + pathWindowMean t E Y := by
  simp only [pathWindowMean, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs <;> ring

private theorem pathWindowMean_const_mul (E : Path t → Prop) (a : ℝ) (X : Path t → ℝ) :
    pathWindowMean t E (fun π => a * X π) = a * pathWindowMean t E X := by
  simp only [pathWindowMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs <;> ring

private theorem pathWindowMean_sum {ι : Type*} [Fintype ι] (E : Path t → Prop)
    (X : ι → Path t → ℝ) :
    pathWindowMean t E (fun π => ∑ i, X i π) = ∑ i, pathWindowMean t E (X i) := by
  simp only [pathWindowMean]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  split_ifs <;> simp

private theorem pathWindowMean_const_le (hR : 0 < R) (E : Path t → Prop)
    {a : ℝ} (ha : 0 ≤ a) : pathWindowMean t E (fun _ => a) ≤ a := by
  calc
    _ ≤ ∑ π : Path t, probability t π * a := by
      refine Finset.sum_le_sum fun π _ => ?_
      apply mul_le_mul_of_nonneg_left _ (path_probability_nonneg t hR π)
      by_cases he : E π
      · rw [ite_eq_left he]
      · rw [ite_eq_right he]
        exact ha
    _ = _ := by rw [← Finset.sum_mul, path_probability_sum t hR, one_mul]

private theorem pathEventWeight_le_window (hR : 0 < R) (E : Path t → Prop)
    (X : Path t → ℝ) (hX : ∀ π, 0 ≤ X π) {threshold : ℝ} (hthreshold : 0 < threshold) :
    pathEventWeight t (fun π => threshold < X π) ≤
      pathEventWeight t (fun π => ¬ E π) + pathWindowMean t E X / threshold := by
  simp only [pathEventWeight, pathWindowMean, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hE : E π
  · simp only [hE, not_true_eq_false, ite_false, ite_true, zero_add]
    by_cases h : threshold < X π
    · rw [ite_eq_left h]
      exact (le_div_iff₀ hthreshold).mpr (mul_le_mul_of_nonneg_left h.le (path_probability_nonneg t hR π))
    · rw [ite_eq_right h]
      exact div_nonneg (mul_nonneg (path_probability_nonneg t hR π) (hX π)) hthreshold.le
  · simp only [hE, not_false_eq_true, ite_true, ite_false, mul_zero, zero_div, add_zero]
    by_cases ht : threshold < X π
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      exact path_probability_nonneg t hR π

private theorem sum_fin_castLE_le {m n : ℕ} (h : m ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) : (∑ i : Fin m, f (Fin.castLE h i)) ≤ ∑ i : Fin n, f i := by
  rw [← Fin.coe_castLEEmb, ← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

private theorem thermalNoiseDrift_window_sublinear (d : Mesh) (F : Barrier)
    {a c M H ε : ℝ} (ha : 0 < a) (hac : a < c) (hcM : c ≤ M) (hε : 0 < ε) (A B : ℝ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ {n : ℕ} (hn : n ≤ t.rounds) (E : Path t → Prop),
        (∀ (k : Fin n) (π : Path t), E π → c ≤ thermalRoundMass t (Fin.castLE hn k) π 0) →
        (∑ k : Fin n, pathWindowMean t E
          (fun π => |thermalRoundDriftError t A B a (Fin.castLE hn k) π|)) / R ≤ ε := by
  filter_upwards [thermalRoundDriftError_accumulated_sublinear d F (H := H) ha hac hcM hε A B]
    with R ⟨hR, hDrift⟩
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hround n hn E hE
  let w (r : Fin t.rounds) (π : Path t) :=
    if thermalRoundMass t r π 0 ∈ Icc c M then (1 : ℝ) else 0
  have hw (r : Fin t.rounds) (π : Path t) : w r π ∈ Icc (0 : ℝ) 1 := by
    dsimp only [w]
    split_ifs <;> simp
  have had (r : Fin t.rounds) (π π' : Path t)
      (h : ∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) : w r π = w r π' := by
    simp only [w, thermalRoundMass, add_zero, prior_eq_of_prefix_agrees t h]
  have hband (r : Fin t.rounds) (π : Path t) (h : w r π ≠ 0) :
      thermalRoundMass t r π 0 ∈ Icc c M := by
    by_contra! hh
    exact h (by simp only [w, ite_eq_right hh])
  have hsum := hDrift t hcap hround w hw had hband
  let U (r : Fin t.rounds) :=
    ∑ π : Path t, (probability t π * w r π) * |thermalRoundDriftError t A B a r π|
  have hU (r : Fin t.rounds) : 0 ≤ U r := Finset.sum_nonneg fun π _ =>
    mul_nonneg (mul_nonneg (path_probability_nonneg t hR π) (hw r π).1) (abs_nonneg _)
  refine le_trans ?_ hsum
  apply div_le_div_of_nonneg_right _ hR.le
  refine (Finset.sum_le_sum ?_).trans (sum_fin_castLE_le hn U hU)
  intro k _
  unfold pathWindowMean U
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases he : E π
  · have hb : thermalRoundMass t (Fin.castLE hn k) π 0 ∈ Icc c M :=
      ⟨hE k π he, (roundMass_le_start t hR π k.val).trans hcap⟩
    simp only [ite_eq_left he, w, ite_eq_left hb, mul_one, le_refl]
  · simp only [ite_eq_right he, mul_zero]
    exact mul_nonneg (mul_nonneg (path_probability_nonneg t hR π) (hw _ π).1) (abs_nonneg _)

/-- The actual scaled mass and prefix-surprisal errors agree in probability
with the stopped chronological innovations under exact thermal transport.
The estimate is uniform on the complete live prefixes with a fixed terminal
mass margin, at fixed mesh and barrier and a quadratic round budget. -/
theorem thermalNoiseActualFluctuation_propagated_uniform (d : Mesh) (F : Barrier)
    {a b M H threshold ε : ℝ} (ha : 0 < a) (haθ : a ≤ d.θ) (hab : a < b)
    (hbM : b ≤ M) (hM : d.θ ≤ M) (hH : 0 < H)
    (hthreshold : 0 < threshold) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ {n : ℕ} (hn : n ≤ t.rounds), thermalPrefixDate t (t.slots * n) ≤ t.endDate →
      b ≤ t.flow (thermalPrefixDate t (t.slots * n)) →
      pathEventWeight t (fun π => threshold <
        ‖thermalNoiseActualFluctuation t n π -
          (fun i => thermalNoisePropagatedPair t hn a π i)‖) ≤ ε := by
  let c := (a + b) / 2
  have hac : a < c := by dsimp only [c]; linarith only [hab]
  have hcb : c < b := by dsimp only [c]; linarith only [hab]
  have hcM := hcb.le.trans hbM
  have hτ := noisePeriod_pos d
  obtain ⟨J, hJ, hmean⟩ := thermalNoiseLive_massFluctuation_absMean_uniform d F ha hM hH
  obtain ⟨C, hC, K, hK, hlin⟩ := thermalNoiseLinearization_pathwise_uniform d F ha haθ hM hH
  have hCpos := zero_lt_one.trans_le hC
  let budget := threshold * ε / (8 * C)
  have hbudget : 0 < budget := by dsimp only [budget]; positivity
  let l := budget / (1 + H * τ₀ d * J)
  have hl : 0 < l := by dsimp only [l]; positivity
  have hlbudget : l * (H * τ₀ d * J) ≤ budget := by
    have hh : l * (1 + H * τ₀ d * J) = budget := by
      dsimp only [l]
      exact div_mul_cancel₀ _ (by positivity)
    linarith only [hh, hl.le]
  obtain ⟨η, hη, hlin⟩ := hlin hl
  let η' := min η ((b - c) / 2)
  have hη' : 0 < η' := lt_min hη (half_pos (sub_pos.mpr hcb))
  have hηc : c + η' ≤ b := by
    have h := min_le_right η ((b-c)/2)
    linarith only [h,hcb]
  have hKlim : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hmean, hlin, hKlim.eventually (gt_mem_nhds hbudget),
    thermalNoiseDrift_window_sublinear d F (H := H) ha hac hcM hbudget 1 0,
    thermalNoiseDrift_window_sublinear d F (H := H) ha hac hcM hbudget 0 1,
    thermalNoiseRoundMassError_eventually_small d F (b := b) (η := η') (ha.trans hab) hM hH
      hη' (half_pos hε)] with R ⟨hR₁, hmean⟩ ⟨hR, hlin⟩ hRbig ⟨_, hD₀⟩ ⟨_, hD₁⟩ ⟨_, hbad⟩
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hround n hn hdate hterminal
  let E (π : Path t) := ¬ thermalNoiseRoundMassError t hn (thermalNoiseRoundReferenceMass t) η' π
  let X (π : Path t) := ‖thermalNoiseActualFluctuation t n π -
    (fun i => thermalNoisePropagatedPair t hn a π i)‖
  let h := τ₀ d / R ^ 2
  let m := t.slots * n
  have hm : m ≤ t.slots * t.rounds := Nat.mul_le_mul_left _ hn
  have hh : 0 ≤ h := div_nonneg hτ.le (sq_nonneg R)
  have hgood (π : Path t) (he : E π) (k : Fin n) (i : Fin t.slots) :
      c ≤ thermalRoundMass t (Fin.castLE hn k) π i.val := by
    have hy := thermalPrefixDate_mem t hR (Nat.mul_le_mul_left _ k.isLt.le) hdate
    have hend := thermalPrefixDate_mem t hR le_rfl hdate
    have hflow : b ≤ t.flow (roundDate t k.val) :=
      hterminal.trans (scheduleFlow_antitoneOn t hy hend
        (thermalPrefixDate_monotone t hR (Nat.mul_le_mul_left _ k.isLt.le)))
    let r := Fin.castLE hn k
    have hc' : |thermalRoundMass t r π i.val - t.flow (roundDate t k.val)| < η' :=
      lt_of_not_ge fun hh => he ⟨k,i,hh⟩
    linarith only [(abs_lt.mp hc').1, hηc, hflow]
  have hlive (π : Path t) (he : E π) (j : ℕ) (hj : j < m) :
      a ≤ massLevel d R (prior t π j) / R := by
    let k : Fin n := ⟨j / t.slots, (Nat.div_lt_iff_lt_mul t.nonempty).mpr
      (by simpa only [m, Nat.mul_comm] using hj)⟩
    let i : Fin t.slots := ⟨j % t.slots, Nat.mod_lt _ t.nonempty⟩
    have hp := hgood π he k i
    exact hac.le.trans (by
      simpa only [thermalRoundMass, Fin.val_castLE, k, i, Nat.add_comm (t.slots * _),
        Nat.mod_add_div] using hp)
  have hdiff (π : Path t) (he : E π) :
      ¬ thermalNoiseRoundMassError t hn (thermalNoiseRoundReferenceMass t) η π := by
    rintro ⟨k, i, hi⟩
    exact he ⟨k, i, (min_le_left _ _).trans hi⟩
  let Df (k : Fin n) (π : Path t) := |thermalRoundDriftError t 1 0 a (Fin.castLE hn k) π|
  let Dg (k : Fin n) (π : Path t) := |thermalRoundDriftError t 0 1 a (Fin.castLE hn k) π|
  let V (k : Fin n) (π : Path t) := |thermalNoiseActualFluctuation t k.val π 0|
  have hbD₀ : (∑ k : Fin n, pathWindowMean t E (Df k)) / R ≤ budget :=
    hD₀ t hcap hround hn E fun k π he => hgood π he k ⟨0,t.nonempty⟩
  have hbD₁ : (∑ k : Fin n, pathWindowMean t E (Dg k)) / R ≤ budget :=
    hD₁ t hcap hround hn E fun k π he => hgood π he k ⟨0,t.nonempty⟩
  have hV (k : Fin n) : pathWindowMean t E (V k) ≤ J := by
    have ht : t.slots * k.val ≤ m := Nat.mul_le_mul_left _ k.isLt.le
    simpa only [V, thermalNoiseActualFluctuation, cons_val_zero, roundMass, roundDate] using
      hmean t hcap hround hm hdate E hlive _ ht
  have hVsum : (∑ k : Fin n, pathWindowMean t E (V k)) ≤ (H * R ^ 2) * J := by
    calc
      _ ≤ ∑ _ : Fin n, J := Finset.sum_le_sum fun k _ => hV k
      _ = (n : ℝ) * J := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans hround) hJ
  have hweighted : pathWindowMean t E X ≤ threshold * (ε / 2) := by
    calc
      _ ≤ pathWindowMean t E (fun π =>
          C * ((∑ k : Fin n, (Df k π + Dg k π)) / R +
            l * h * (∑ k : Fin n, V k π) + K / R)) :=
        pathWindowMean_mono t hR E (fun π he hp =>
          hlin t hcap hround hn hdate π hp (hlive π he) (hdiff π he))
      _ = C * ((∑ k : Fin n, pathWindowMean t E (Df k)) / R +
          (∑ k : Fin n, pathWindowMean t E (Dg k)) / R +
          (l * h) * (∑ k : Fin n, pathWindowMean t E (V k)) +
          pathWindowMean t E (fun _ => K / R)) := by
        simp only [pathWindowMean_add, pathWindowMean_const_mul, pathWindowMean_sum,
          div_eq_inv_mul, Finset.sum_add_distrib, mul_add]
      _ ≤ C * (budget + budget + budget + budget) := by
        apply mul_le_mul_of_nonneg_left _ hCpos.le
        refine add_le_add (add_le_add (add_le_add hbD₀ hbD₁) ?_) ?_
        · refine (mul_le_mul_of_nonneg_left hVsum (mul_nonneg hl.le hh)).trans ?_
          convert hlbudget using 1
          dsimp only [h]
          field_simp [hR.ne']
        · exact (pathWindowMean_const_le t hR E (div_nonneg hK hR.le)).trans hRbig.le
      _ = _ := by
        dsimp only [budget]
        field_simp [hCpos.ne']
        ring
  have hbad' : pathEventWeight t (fun π => ¬ E π) ≤ ε / 2 := by
    simpa only [E, not_not] using hbad t hcap hround hn hdate hterminal
  refine (pathEventWeight_le_window t hR E X (fun _ => norm_nonneg _) hthreshold).trans ?_
  calc
    _ ≤ ε / 2 + (threshold * (ε / 2)) / threshold :=
      add_le_add hbad' (div_le_div_of_nonneg_right hweighted hthreshold.le)
    _ = ε := by
      field_simp [hthreshold.ne']
      ring

end QG.Scalar.Records
