import QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The first installed pilot sector is only the free wait and offset phase. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition QG.Witness
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotGrant (sectorStock SectorMoments veto_sector_moments quote_of_sector_moments)
open private xwait_inverse from QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
open private physicalWait_energy_law from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector

private theorem pilotPrimitive_absContinuous {H : Hilbert} {a b : ℝ} {f : ℝ → H.E}
    (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in a..t, f s) a b := by
  let F (t : ℝ) := ∫ s in a..t, f s
  let G (t : ℝ) := ∫ s in a..t, ‖f s‖
  have hG : AbsolutelyContinuousOnInterval G a b :=
    hf.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hb (t : ℝ) (ht : t ∈ uIcc a b) : IntervalIntegrable f volume a t :=
    hf.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left ht))
  have hdist (s t : ℝ) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
      dist (F s) (F t) ≤ dist (G s) (G t) := by
    rw [dist_eq_norm, Real.dist_eq]
    unfold F G
    rw [intervalIntegral.integral_interval_sub_left (hb s hs) (hb t ht),
      intervalIntegral.integral_interval_sub_left (hb s hs).norm (hb t ht).norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hG ε hε
  refine ⟨δ,hδ,fun E hE hlen => ?_⟩
  refine (Finset.sum_le_sum fun k hk => ?_).trans_lt (h E hE hlen)
  exact hdist _ _ (hE.1 k hk).1 (hE.1 k hk).2

private theorem pilot_hasDerivAt_cis (d s : ℝ) :
    HasDerivAt (fun t => cis (d * t)) (Complex.I * d * cis (d * s)) s := by
  have h := (hasDerivAt_const_mul (x := s) d).ofReal_comp
  simpa only [cis, mul_comm (Complex.exp _)] using (h.const_mul Complex.I).cexp

private theorem pilot_norm_cis (s : ℝ) : ‖cis s‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal s

private theorem pilot_cis_lipschitz : LipschitzWith 1 cis := by
  have hd (s : ℝ) : HasDerivAt cis (Complex.I * cis s) s := by
    simpa only [one_mul, Complex.ofReal_one, mul_one] using pilot_hasDerivAt_cis 1 s
  apply lipschitzWith_of_nnnorm_deriv_le (fun s => (hd s).differentiableAt)
  intro s
  rw [(hd s).deriv]
  exact_mod_cast (show ‖Complex.I * cis s‖ ≤ (1 : ℝ) by
    rw [norm_mul, Complex.norm_I, pilot_norm_cis, one_mul])

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

def firstPilotIndex (a : Arm w L) : Fin a.P :=
  ⟨0, a.levels_positive⟩

/-- The literal oscillator index zero has no driven term in the installed Hamiltonian. -/
theorem firstPilot_hamiltonian (a : Arm w L) (t : ℝ) :
    a.H (firstPilotIndex a) t = a.offset t • (1 : Op x.H) := by
  rw [(a.force (firstPilotIndex a) t).1]
  simp [firstPilotIndex]

private def firstPilotColumn (a : Arm w L) (v : x.H.E) (t : ℝ) : x.H.E :=
  x.wait (L * a.start - t) (a.U (firstPilotIndex a) t v)

private theorem firstPilot_integral (a : Arm w L) (v : x.H.E) {t : ℝ}
    (ht : t ∈ Icc (L * a.start) (L * a.stop)) :
    let f (s : ℝ) := (a.offset s : ℂ) • firstPilotColumn a v s
    IntervalIntegrable f volume (L * a.start) t ∧
      firstPilotColumn a v t = v + (-Complex.I / c.hbar) • (∫ s in L * a.start..t, f s) := by
  simpa only [firstPilot_hamiltonian, smul_apply, one_apply_eq_self, ← Complex.coe_smul, map_smul,
    firstPilotColumn] using a.flight (firstPilotIndex a) t ht v

/-- The installed integral already forces the offset to be integrable on
the physical interval, as soon as the carrier has a nonzero column. -/
theorem firstPilot_offset_integrable (a : Arm w L) (hL : 0 < L) {v : x.H.E} (hv : v ≠ 0) :
    IntervalIntegrable a.offset volume (L * a.start) (L * a.stop) := by
  let start := L * a.start
  let stop := L * a.stop
  let V := firstPilotColumn a v
  let F (s : ℝ) := (a.offset s : ℂ) • V s
  have hab : start ≤ stop := mul_le_mul_of_nonneg_left a.forward.le hL.le
  have hF : IntervalIntegrable F volume start stop := (firstPilot_integral a v ⟨hab, le_rfl⟩).1
  have hNorm (s : ℝ) : ‖V s‖ = ‖v‖ := by simp [V, firstPilotColumn]
  have hV : ContinuousOn V (Icc start stop) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hF left_mem_uIcc
    rw [uIcc_of_le hab] at hprim
    exact (continuousOn_const.add (continuousOn_const.smul hprim)).congr
      (fun s hs => (firstPilot_integral a v hs).2)
  let μ := volume.restrict (Ioc start stop)
  have hVm : AEStronglyMeasurable V μ :=
    (hV.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hFm : Integrable F μ := hF.1
  have hid (s : ℝ) : (⟪V s, F s⟫_ℂ).re / ‖v‖ ^ 2 = a.offset s := by
    change (⟪V s, (a.offset s : ℂ) • V s⟫_ℂ).re / ‖v‖ ^ 2 = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hNorm, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_pos_iff.mpr hv).ne')
  have hm : AEStronglyMeasurable a.offset μ := by
    have h := (continuous_id.div_const (‖v‖ ^ 2)).comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable (hVm.inner hFm.aestronglyMeasurable))
    exact h.congr (Eventually.of_forall hid)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  refine (hFm.norm.mul_const (‖v‖⁻¹)).mono' hm (Eventually.of_forall fun s => ?_)
  change ‖a.offset s‖ ≤ ‖(a.offset s : ℂ) • V s‖ * ‖v‖⁻¹
  rw [norm_smul, Complex.norm_real, hNorm, mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr hv).ne', mul_one]

/-- At each stop on the actual arm, index zero is the free wait composed
with the scalar phase accumulated from the actual offset. -/
theorem firstPilot_propagator (a : Arm w L) (hL : 0 < L) {t : ℝ}
    (ht : t ∈ Icc (L * a.start) (L * a.stop)) (v : x.H.E) :
    a.U (firstPilotIndex a) t v =
      cis (-(c.hbar⁻¹ * ∫ s in L * a.start..t, a.offset s)) • x.wait (t - L * a.start) v := by
  by_cases hv : v = 0
  · simp [hv]
  let start := L * a.start
  let stop := L * a.stop
  let q := c.hbar⁻¹
  let k : ℂ := -Complex.I / c.hbar
  let F (s : ℝ) := (a.offset s : ℂ) • firstPilotColumn a v s
  let θ (u : ℝ) := ∫ s in start..u, a.offset s
  let φ (u : ℝ) := cis (q * θ u)
  let V (u : ℝ) := v + k • (∫ s in start..u, F s)
  let G (u : ℝ) := φ u • V u
  have hab : start ≤ stop := mul_le_mul_of_nonneg_left a.forward.le hL.le
  have hF : IntervalIntegrable F volume start stop := (firstPilot_integral a v ⟨hab, le_rfl⟩).1
  have hθ := firstPilot_offset_integrable a hL hv
  have hV (u : ℝ) (hu : u ∈ Icc start stop) : firstPilotColumn a v u = V u :=
    (firstPilot_integral a v hu).2
  have hAcφ : AbsolutelyContinuousOnInterval φ start stop :=
    pilot_cis_lipschitz.comp_absolutelyContinuousOnInterval
      ((hθ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul q)
  have hAcV : AbsolutelyContinuousOnInterval V start stop :=
    (show AbsolutelyContinuousOnInterval (fun _ : ℝ => v) start stop by
      unfold AbsolutelyContinuousOnInterval
      simp only [dist_self, Finset.sum_const_zero]
      exact tendsto_const_nhds).fun_add ((pilotPrimitive_absContinuous hF).const_smul k)
  have hAc : AbsolutelyContinuousOnInterval G start stop := hAcφ.fun_smul hAcV
  have hder : ∀ᵐ u, u ∈ uIcc start stop → HasDerivAt G 0 u := by
    filter_upwards [hF.ae_hasDerivAt_integral, hθ.ae_hasDerivAt_integral] with u hFu hθu hu
    have hDu := ((hFu hu start left_mem_uIcc).const_smul k).const_add v
    have hφu := (pilot_hasDerivAt_cis q (θ u)).scomp u (hθu hu start left_mem_uIcc)
    have hEq : F u = (a.offset u : ℂ) • V u := by
      rw [← hV u (uIcc_of_le hab ▸ hu)]
    apply (hφu.fun_smul hDu).congr_deriv
    change φ u • (k • F u) +
      (a.offset u • (Complex.I * (q : ℂ) * φ u)) • V u = 0
    rw [hEq, ← Complex.coe_smul]
    simp only [smul_eq_mul, smul_smul, ← add_smul]
    have hk : k = -Complex.I * (q : ℂ) := by
      dsimp [k, q]
      rw [Complex.ofReal_inv, div_eq_mul_inv]
    rw [hk]
    suffices he : φ u * ((-Complex.I * (q : ℂ)) * (a.offset u : ℂ)) +
        ((a.offset u : ℂ) * (Complex.I * (q : ℂ) * φ u)) = 0 by
      rw [he, zero_smul]
    ring
  obtain ⟨m,hm⟩ := hAc.const_of_ae_hasDerivAt_zero hder
  have hG0 : G start = v := by simp [G, φ, θ, V, cis]
  have hGt : φ t • V t = v :=
    (hm t (uIcc_of_le hab ▸ ht)).trans ((hm start left_mem_uIcc).symm.trans hG0)
  have hi : cis (-(q * θ t)) * φ t = 1 := by
    rw [show φ t = cis (q * θ t) from rfl, cis, cis, ← Complex.exp_add,
      Complex.ofReal_neg, mul_neg, neg_add_cancel, Complex.exp_zero]
  have hPhase : V t = cis (-(q * θ t)) • v := by
    rw [← hGt, smul_smul, hi, one_smul]
  have hp := congrArg (x.wait (t - start)) ((hV t ht).trans hPhase)
  change x.wait (t - start) (x.wait (start - t) (a.U (firstPilotIndex a) t v)) =
    x.wait (t - start) (cis (-(q * θ t)) • v) at hp
  rw [xwait_inverse, map_smul] at hp
  exact hp

end QG.Scalar.Laboratory.NativePilotAdmission
