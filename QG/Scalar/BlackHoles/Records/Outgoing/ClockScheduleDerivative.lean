import QG.Scalar.BlackHoles.Records.Outgoing.ClockProjectionResidual
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Differentiating a smooth piece of the installed schedule in the
finite Fourier carrier gives the clock commutator, with its boundary term. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

/-- Integration by parts on one smooth piece. The boundary vectors are
kept so the identity can also be used between individual switching dates. -/
theorem clock_phase_interval_derivative {H : Hilbert} (f f' : ℝ → H.E) (h f₀ f₁ : ℝ)
    (hc : ContinuousOn f (uIcc f₀ f₁))
    (hd : ∀ q ∈ Ioo (min f₀ f₁) (max f₀ f₁), HasDerivAt f (f' q) q)
    (hi : IntervalIntegrable f' volume f₀ f₁) :
    (∫ q in f₀..f₁, cis (h * q) • f' q) =
      cis (h * f₁) • f f₁ - cis (h * f₀) • f f₀ -
        (Complex.I * (h : ℂ)) • (∫ q in f₀..f₁, cis (h * q) • f q) := by
  have hcis : Continuous (fun q : ℝ => cis (h * q)) := by unfold cis; fun_prop
  have hcis' : Continuous (fun q : ℝ => Complex.I * (h : ℂ) * cis (h * q)) :=
    continuous_const.mul hcis
  have hb := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    hcis.continuousOn hc (fun q _ => QG.Scalar.Barriers.hasDerivAt_cis h q) hd
    (hcis'.intervalIntegrable f₀ f₁) hi
  simpa only [mul_smul, intervalIntegral.integral_smul] using hb

/-- The boundary terms telescope at the joins of a continuous schedule. -/
theorem clock_phase_partition_derivative {H : Hilbert} (f f' : ℝ → H.E) (h : ℝ)
    (a : ℕ → ℝ) (N : ℕ) (hc : Continuous f)
    (hd : ∀ k < N, ∀ q ∈ Ioo (min (a k) (a (k + 1))) (max (a k) (a (k + 1))),
      HasDerivAt f (f' q) q)
    (hi : ∀ k < N, IntervalIntegrable (fun q => cis (h * q) • f' q) volume (a k) (a (k + 1)))
    (hi' : ∀ k < N, IntervalIntegrable f' volume (a k) (a (k + 1))) :
    (∫ q in a 0..a N, cis (h * q) • f' q) =
      cis (h * a N) • f (a N) - cis (h * a 0) • f (a 0) -
        (Complex.I * (h : ℂ)) • (∫ q in a 0..a N, cis (h * q) • f q) := by
  have hcontinuous : Continuous (fun q : ℝ => cis (h * q) • f q) := by unfold cis; fun_prop
  rw [← intervalIntegral.sum_integral_adjacent_intervals hi,
    ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
      hcontinuous.intervalIntegrable (a k) (a (k + 1)))]
  calc
    _ = ∑ k ∈ Finset.range N,
        (cis (h * a (k + 1)) • f (a (k + 1)) - cis (h * a k) • f (a k) -
          (Complex.I * (h : ℂ)) • ∫ q in a k..a (k + 1), cis (h * q) • f q) :=
      Finset.sum_congr rfl fun k hk =>
        clock_phase_interval_derivative f f' h (a k) (a (k + 1)) hc.continuousOn
          (hd k (Finset.mem_range.mp hk)) (hi' k (Finset.mem_range.mp hk))
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => cis (h * a k) • f (a k)) N,
        Finset.smul_sum]

private theorem bounded_intervalIntegrable {H : Hilbert} {f : ℝ → H.E} {M : ℝ}
    (hm : AEStronglyMeasurable f volume) (hb : ∀ q, ‖f q‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have hIoc (x y : ℝ) : IntegrableOn f (Ioc x y) volume := by
    exact (integrable_const (μ := volume.restrict (Ioc x y)) M).mono'
      (hm.mono_measure Measure.restrict_le_self) (ae_of_all _ hb)
  exact ⟨hIoc a b, hIoc b a⟩

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- Within the actual engine the signed clock force has the matrix entry
of the negatively differentiated schedule under the same cutoff. -/
theorem autonomous_clock_force_entry_of_schedule_pieces (Y : Engine E) (hR : 0 < R)
    (K' : ℝ → Op E.kit.H) (hK' : AEStronglyMeasurable K' volume)
    {L : ℝ} (hL : ∀ q, ‖K' q‖ ≤ L)
    (a : ℕ → ℝ) (N : ℕ) (ha : a 0 = 0) (hT : a N = Y.dial.T)
    (hD : ∀ v k, k < N → ∀ q ∈ Ioo (min (a k) (a (k + 1))) (max (a k) (a (k + 1))),
      HasDerivAt (fun s => Y.schedule s v) (K' q v) q)
    (i j : Fin (dimension R Y.dial.T)) (u v : E.kit.H.E) :
    ⟪Y.parts.pair u (ket i), (Complex.I • clockCommutator Y) (Y.parts.pair v (ket j))⟫_ℂ =
      -⟪u, cutoff K' Y.dial.T i.val j.val v⟫_ℂ := by
  let T := Y.dial.T
  let α := modePrice T j.val - modePrice T i.val
  have hfirst : Y.schedule 0 = 0 := by
    apply Function.notMem_support.mp
    intro h
    have hh := Y.positive.2.2 (subset_tsupport _ h)
    exact (not_le_of_gt (mul_pos (by norm_num) (pow_pos hR 3))) hh.1
  have hlast : Y.schedule Y.dial.T = 0 := by
    apply Function.notMem_support.mp
    intro h
    have hh := Y.positive.2.2 (subset_tsupport _ h)
    have hs : Y.dial.T ≤ Y.stop := hh.2
    linarith [Y.dial.pos, Y.after.2]
  have hc : Continuous (fun q => Y.schedule q v) := Y.positive.2.1.clm_apply continuous_const
  have hce : Continuous (fun A : Op E.kit.H => A v) := continuous_id.clm_apply continuous_const
  have hm : AEStronglyMeasurable (fun q => K' q v) volume := hce.comp_aestronglyMeasurable hK'
  have hb' (q : ℝ) : ‖K' q v‖ ≤ L * ‖v‖ := (K' q).le_of_opNorm_le (hL q) v
  have hphase : Continuous (fun q : ℝ => cis (α * q)) := by unfold cis; fun_prop
  have hm' : AEStronglyMeasurable (fun q => cis (α * q) • K' q v) volume :=
    hphase.aestronglyMeasurable.smul hm
  have hb := clock_phase_partition_derivative (fun q => Y.schedule q v) (fun q => K' q v)
    α a N hc (hD v)
    (fun k _ => bounded_intervalIntegrable hm' (fun q => by
      rw [norm_smul, QG.Scalar.Barriers.norm_cis, one_mul]; exact hb' q) _ _)
    (fun k _ => bounded_intervalIntegrable hm hb' (a k) (a (k + 1)))
  rw [ha, hT] at hb
  simp only [hfirst, hlast, zero_apply, smul_zero, sub_self, zero_sub] at hb
  have hcut : cutoff K' T i.val j.val v =
      -(Complex.I * (α : ℂ)) • cutoff Y.schedule T i.val j.val v := by
    unfold cutoff
    rw [hb, smul_neg, smul_comm T⁻¹, neg_smul]
  rw [smul_apply, inner_smul_right, autonomous_clock_commutator_entry Y, hcut,
    inner_smul_right, neg_mul, neg_neg, mul_assoc]

/-- The force on the full measured engine is exactly the adjoint
compression of the negatively differentiated schedule. -/
theorem autonomous_clock_force_compression_of_schedule_pieces (Y : Engine E) (hR : 0 < R)
    (K' : ℝ → Op E.kit.H) (hK' : AEStronglyMeasurable K' volume)
    {L : ℝ} (hL : ∀ q, ‖K' q‖ ≤ L)
    (a : ℕ → ℝ) (N : ℕ) (ha : a 0 = 0) (hT : a N = Y.dial.T)
    (hD : ∀ v k, k < N → ∀ q ∈ Ioo (min (a k) (a (k + 1))) (max (a k) (a (k + 1))),
      HasDerivAt (fun s => Y.schedule s v) (K' q v) q)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v) :
    Complex.I • clockCommutator Y =
      -sandwich U.toContinuousLinearMap (clockMultiplyMeasurable K' hK' hL) := by
  apply onTotal (clock_mode_total Y)
  rintro ⟨v, j⟩
  apply eqByTotal (clock_mode_total Y)
  rintro ⟨u, i⟩
  change ⟪Y.parts.pair u (ket i), (Complex.I • clockCommutator Y) (Y.parts.pair v (ket j))⟫_ℂ =
    ⟪Y.parts.pair u (ket i), (-sandwich U.toContinuousLinearMap
      (clockMultiplyMeasurable K' hK' hL)) (Y.parts.pair v (ket j))⟫_ℂ
  rw [autonomous_clock_force_entry_of_schedule_pieces Y hR K' hK' hL a N ha hT hD,
    neg_apply, inner_neg_right, sandwichEntry, neg_inj, L2.inner_def]
  let T := Y.dial.T
  let s : ℂ := (Real.sqrt T : ℂ)⁻¹
  let F (j : Fin (dimension R T)) (q : ℝ) := s * cis (modePrice T j.val * q)
  let W (v : E.kit.H.E) (j : Fin (dimension R T)) := U (Y.parts.pair v (ket j))
  have hmode (v : E.kit.H.E) (j : Fin (dimension R T)) :
      (W v j : ℝ → E.kit.H.E) =ᵐ[volume]
        fun q => (Ioc 0 T).indicator (fun q => F j q • v) q := by
    filter_upwards [hU (ket j) v, dialFourierModeL2_ae Y.dial (T / 2) 0 j] with q ha hb
    change U (Y.parts.pair v (ket j)) q = _
    rw [ha, dialFourierIso_ket]
    change dialFourierModeL2 Y.dial (T / 2) 0 j q • v = _
    rw [hb]
    unfold dialFourierMode
    change ((Ioc (T / 2 - T / 2) (T / 2 + T / 2)).indicator _) q • v = _
    rw [sub_self, add_halves]
    by_cases hq : q ∈ Ioc 0 T
    · rw [indicator_of_mem hq, indicator_of_mem hq, add_zero]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_smul]
  have hs : conj s * s = (T : ℂ)⁻¹ := by
    dsimp only [s]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt Y.dial.pos.le]
  have hphase (q : ℝ) : conj (F i q) * F j q =
      (T : ℂ)⁻¹ * cis ((modePrice T j.val - modePrice T i.val) * q) := by
    simp only [F, map_mul]
    rw [show (conj s * conj (cis (modePrice T i.val * q))) *
        (s * cis (modePrice T j.val * q)) =
        (conj s * s) * (conj (cis (modePrice T i.val * q)) * cis (modePrice T j.val * q)) by ring,
      hs, dial_phase_difference]
  let g (q : ℝ) := cis ((modePrice T j.val - modePrice T i.val) * q) • K' q v

  unfold cutoff
  change ⟪u, T⁻¹ • (∫ q in (0 : ℝ)..T, g q)⟫_ℂ =
    ∫ q : ℝ, ⟪W u i q, clockMultiplyMeasurable K' hK' hL (W v j) q⟫_ℂ
  have hread :
      (∫ q : ℝ, ⟪W u i q, clockMultiplyMeasurable K' hK' hL (W v j) q⟫_ℂ) =
      ∫ q : ℝ, (Ioc 0 T).indicator (fun q => (T : ℂ)⁻¹ * ⟪u, g q⟫_ℂ) q := by
    apply integral_congr_ae
    filter_upwards [hmode u i, hmode v j, clockMultiplyMeasurable_ae K' hK' hL (W v j)] with q ha hb hc
    rw [hc, ha, hb]
    by_cases hq : q ∈ Ioc 0 T
    · rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq, map_smul,
        inner_smul_left, inner_smul_right, ← mul_assoc, hphase]
      dsimp only [g]
      rw [inner_smul_right, mul_assoc]
    · simp only [indicator_of_notMem hq, inner_zero_left]
  rw [hread, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le Y.dial.pos.le,
    intervalIntegral.integral_const_mul, ← Complex.coe_smul, inner_smul_right, Complex.ofReal_inv]
  have hphase' : Continuous (fun q : ℝ => cis ((modePrice T j.val - modePrice T i.val) * q)) := by
    unfold cis
    fun_prop
  have hce : Continuous (fun A : Op E.kit.H => A v) := continuous_id.clm_apply continuous_const
  have hm : AEStronglyMeasurable (fun q => K' q v) volume := hce.comp_aestronglyMeasurable hK'
  have hgi : IntervalIntegrable g volume 0 T :=
    bounded_intervalIntegrable (f := g) (hphase'.aestronglyMeasurable.smul hm) (fun q => by
      dsimp only [g]
      rw [norm_smul, QG.Scalar.Barriers.norm_cis, one_mul]
      exact (K' q).le_of_opNorm_le (hL q) v) 0 T
  have hc := (innerSL ℂ u).intervalIntegral_comp_comm hgi
  exact congrArg ((T : ℂ)⁻¹ * ·) hc.symm

/-- The pointwise derivative acts on the full comparison packet. Returning
to the finite band costs the omitted norm times the global derivative bound. -/
theorem projected_clock_force_le (Y : Engine E) (U : Iso Y.H (ClockL2 E.kit.H))
    (K' : ℝ → Op E.kit.H) (hK' : AEStronglyMeasurable K' volume)
    {L D : ℝ} (hL : ∀ q, ‖K' q‖ ≤ L)
    (hcompress : Complex.I • clockCommutator Y =
      -sandwich U.toContinuousLinearMap (clockMultiplyMeasurable K' hK' hL))
    (φ : (ClockL2 E.kit.H).E)
    (hD : ∀ᵐ q ∂volume, ‖K' q (φ q)‖ ≤ D * ‖φ q‖) :
    ‖clockCommutator Y (U.toContinuousLinearMap.adjoint φ)‖ ≤
      D * ‖φ‖ + L * ‖(1 - projector U) φ‖ := by
  let A := U.toContinuousLinearMap.adjoint
  let M := clockMultiplyMeasurable K' hK' hL
  have hA : ‖A‖ ≤ 1 := by
    dsimp only [A]
    rw [LinearIsometryEquiv.norm_map]
    exact U.norm_toContinuousLinearMap_le
  have hM : ‖M φ‖ ≤ D * ‖φ‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [clockMultiplyMeasurable_ae K' hK' hL φ, hD] with q hq hd
    exact (congrArg norm hq).le.trans hd
  have hspill : projector U φ = φ - (1 - projector U) φ := by
    simp only [sub_apply, one_apply_eq_self, sub_sub_cancel]
  calc
    _ = ‖(Complex.I • clockCommutator Y) (A φ)‖ := by
      rw [smul_apply, norm_smul, Complex.norm_I, one_mul]
    _ = ‖A (M (projector U φ))‖ := by
      rw [hcompress, neg_apply, norm_neg]
      rfl
    _ ≤ ‖M (projector U φ)‖ := by simpa only [one_mul] using A.le_of_opNorm_le hA _
    _ ≤ ‖M φ‖ + ‖M ((1 - projector U) φ)‖ := by
      conv_lhs => rw [hspill]
      rw [map_sub]
      exact norm_sub_le _ _
    _ ≤ _ := add_le_add hM (clockMultiplyMeasurable_norm_le K' hK' hL _)

/-- A packetwise force bound integrated on the physical stop interval.
The discarded-band term uses the same Fourier projection as the dynamics. -/
theorem projected_clock_force_integral_le (Y : Engine E) (U : Iso Y.H (ClockL2 E.kit.H))
    (K' : ℝ → Op E.kit.H) (hK' : AEStronglyMeasurable K' volume)
    {L : ℝ} (hL : ∀ q, ‖K' q‖ ≤ L)
    (hcompress : Complex.I • clockCommutator Y =
      -sandwich U.toContinuousLinearMap (clockMultiplyMeasurable K' hK' hL))
    (φ : ℝ → (ClockL2 E.kit.H).E) (hφ : Continuous φ) (hstop : 0 ≤ Y.stop)
    (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 Y.stop)
    (hpacket : ∀ t ∈ Icc 0 Y.stop, ‖φ t‖ ≤ 1 ∧ 0 ≤ D t ∧
      ∀ᵐ q ∂volume, ‖K' q (φ t q)‖ ≤ D t * ‖φ t q‖) :
    (∫ t in (0 : ℝ)..Y.stop, ‖clockCommutator Y (U.toContinuousLinearMap.adjoint (φ t))‖) ≤
      (∫ t in (0 : ℝ)..Y.stop, D t) +
        L * (∫ t in (0 : ℝ)..Y.stop, ‖(1 - projector U) (φ t)‖) := by
  have hspill : IntervalIntegrable (fun t => ‖(1 - projector U) (φ t)‖) volume 0 Y.stop :=
    (((1 - projector U).continuous.comp hφ).norm).intervalIntegrable 0 Y.stop
  have hforce : Continuous (fun t => ‖clockCommutator Y (U.toContinuousLinearMap.adjoint (φ t))‖) :=
    ((clockCommutator Y).continuous.comp (U.toContinuousLinearMap.adjoint.continuous.comp hφ)).norm
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hD (hspill.const_mul L)]
  apply intervalIntegral.integral_mono_on hstop (hforce.intervalIntegrable 0 Y.stop)
    (hD.add (hspill.const_mul L))
  intro t ht
  obtain ⟨hb, hd, hk⟩ := hpacket t ht
  exact (projected_clock_force_le Y U K' hK' hL hcompress (φ t) hk).trans
    (add_le_add ((mul_le_mul_of_nonneg_left hb hd).trans_eq (mul_one _)) le_rfl)

end QG.Scalar.Records
