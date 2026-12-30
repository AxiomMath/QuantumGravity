import QG.Scalar.Fields.Returns.Sharp.SharpReturnClosingGraphFailure

/-! The raw compressed-row comparison and its finite-annulus graph test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

/-- The normalized compressed bin and its physical free strip comparison
from Volume II. The physical strip includes the bin width and one matching
width on either side. -/
def SharpGuardRows (v : ℕ → x.H.E) : Prop :=
  ∀ᶠ i : ℕ in atTop, let a : ℝ := (i : ℝ)^4
    let δ := a^(-2 : ℝ)
    let I := Icc (c.mass * (a - δ - δ)) (c.mass * (a + δ + δ))
    ‖v i‖ = 1 ∧ ‖x.J (v i) - x.D.energy.P I (x.J (v i))‖ ≤ δ

private theorem sharpGuardRows_wait_error (v : ℕ → x.H.E) (hRows : SharpGuardRows v) :
    ∀ᶠ i : ℕ in atTop, ∀ t : ℝ,
      ‖x.wait t (x.J (v i)) - wave (-t / c.hbar) (c.mass * (i : ℝ)^4) • x.J (v i)‖ ≤
        (2 + 2 * c.mass * |t / c.hbar|) * ((i : ℝ)^4)^(-2 : ℝ) := by
  filter_upwards [hRows] with i hi t
  let a : ℝ := (i : ℝ)^4
  let δ := a^(-2 : ℝ)
  let I := Icc (c.mass * (a - δ - δ)) (c.mass * (a + δ + δ))
  have hwidth : ∀ u ∈ I, |u - c.mass*a| ≤ 2*c.mass*δ := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := hu
    change c.mass * (a - δ - δ) ≤ u at hlo
    change u ≤ c.mass * (a + δ + δ) at hhi
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [Realized.wait, x.D.wait, forwardWave]
  refine (spectralWait_center_error x.D.energy (x.J (v i)) (-t / c.hbar) (c.mass*a)
    (δ := 2*c.mass*δ) (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (by positivity) _)) measurableSet_Icc hwidth).trans ?_
  rw [LinearIsometryEquiv.norm_map, hi.1, mul_one, abs_div, abs_neg, ← abs_div]
  have hstrip := mul_le_mul_of_nonneg_left hi.2 (by norm_num : (0:ℝ) ≤ 2)
  change 2 * ‖x.J (v i) - x.D.energy.P I (x.J (v i))‖ +
    |t/c.hbar| * (2*c.mass*δ) ≤ (2+2*c.mass*|t/c.hbar|)*δ
  linarith

/-- Freeze the bra at the left endpoint on a positive subinterval chosen
from its common norm modulus. Only the scalar averaging weight needs a
derivative. -/
private theorem sharpReturn_frozenPairing_of_guardRows (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) {L b l r : ℝ} (hL : 0 < L) (hlr : l < r)
    (v ξ : ℕ → x.H.E) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hRows : SharpGuardRows v)
    (hfirst : ∀ᶠ i in atTop, w.W ((L*b) • dilate L (amplitude c.hbar z)) (x.J (v i)) =
      (β : ℂ) • x.J (v i) + ξ i)
    (hlow : Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4))) (ξ i)‖)
      atTop (𝓝 0))
    (P : ℕ → Op x.H) (hP : ∀ i, Body.project (P i))
    {C₀ : ℝ}
    (hannular : ∀ᶠ i in atTop, ∀ t ∈ Icc l r,
      μ ≤ ‖P i (sharpReturnSecond w z L b t (x.J (v i)))‖)
    (hmod : ∀ ρ > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ i : ℕ in atTop,
      ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, dist s t < ε →
        ‖(sharpReturnSecond w z L b t).symm (P i (sharpReturnSecond w z L b t (x.J (v i)))) -
          (sharpReturnSecond w z L b s).symm (P i (sharpReturnSecond w z L b s (x.J (v i))))‖ ≤ ρ)
    (hC₀' : 0 ≤ C₀)
    (hC₀ : ∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc l r,
      ‖P i (sharpReturnSecond w z L b t (x.J (v i)))‖ ≤ C₀) :
    ∀ᶠ i in atTop, ∃ t ∈ Icc l r, β*μ^2/4 ≤
      ‖⟪P i (sharpReturnSecond w z L b t (x.J (v i))),
        exitRun w (closingPulse c t z hz) L b (x.J (v i))⟫_ℂ‖ := by
  let a (i : ℕ) : ℝ := (i:ℝ)^4
  let τ := L/c.hbar
  let δ := β*μ^2/2
  let T := max |l| |r|
  let ε (i : ℕ) := (2 + 2*c.mass*(τ*T)) * (a i)^(-2 : ℝ)
  let η (i : ℕ) := ‖x.D.energy.P (Iic (2*(c.mass*a i))) (ξ i)‖
  let V (i : ℕ) (t : ℝ) := sharpReturnSecond w z L b t (x.J (v i))
  let f (i : ℕ) (t : ℝ) := (sharpReturnSecond w z L b t).symm (P i (V i t))
  obtain ⟨ρ,hρ,hmod⟩ := hmod (δ/2) (by dsimp [δ]; positivity)
  let r₀ := min r (l+ρ/2)
  have hlr₀ : l < r₀ := lt_min hlr (by linarith)
  have hsub : Icc l r₀ ⊆ Icc l r := Icc_subset_Icc_right (min_le_left _ _)
  have hl : l ∈ Icc l r := ⟨le_rfl,hlr.le⟩
  have hτ : 0 < τ := div_pos hL c.quantum
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hscale : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2:ℝ))).comp hscale
    simpa only [ε, mul_zero, Function.comp_apply] using h.const_mul (2+2*c.mass*(τ*T))
  have hη : Tendsto η atTop (𝓝 0) := hlow
  have hsmall : ∀ᶠ i in atTop, C₀ * (β * ε i + η i) ≤ δ/2 := by
    have h := ((hε.const_mul β).add hη).const_mul C₀
    have h' : Tendsto (fun i => C₀*(β*ε i+η i)) atTop (𝓝 0) := by simpa only [mul_zero, add_zero] using h
    exact (h'.eventually_lt_const (half_pos hδ)).mono fun _ hi => hi.le
  let ψ (t : ℝ) := (t-l)*(r₀-t)
  let dψ (t : ℝ) := l+r₀-2*t
  have hψ : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hdψ : Continuous dψ := by dsimp only [dψ]; fun_prop
  have hψ' (t : ℝ) : HasDerivAt ψ (dψ t) t := by
    have hleft : HasDerivAt (fun t : ℝ => t-l) 1 t := (hasDerivAt_id t).sub_const l
    have hright : HasDerivAt (fun t : ℝ => r₀-t) (-1) t :=
      (hasDerivAt_id t).const_sub r₀
    convert hleft.mul hright using 1
    dsimp only [dψ]
    ring
  have hψpos (t : ℝ) (ht : t ∈ Icc l r₀) : 0 ≤ ψ t :=
    mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  have hψmass : 0 < ∫ t in l..r₀, ψ t := by
    apply intervalIntegral.integral_pos hlr₀ hψ.continuousOn
    · exact fun t ht => hψpos t ⟨ht.1.le, ht.2⟩
    · refine ⟨(l+r₀)/2, ⟨by linarith, by linarith⟩, ?_⟩
      exact mul_pos (by linarith) (by linarith)
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.bddAbove_image hdψ.norm.continuousOn
  have hD₁' : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ ⟨l, ⟨le_rfl, hlr₀.le⟩, rfl⟩)
  let K := D₁*C₀
  have hK : 0 ≤ K := mul_nonneg hD₁' hC₀'
  let G (i : ℕ) (t : ℝ) := (ψ t : ℂ) • f i l
  let G' (i : ℕ) (t : ℝ) := (dψ t : ℂ) • f i l
  have hG (i : ℕ) (t : ℝ) : HasDerivAt (G i) (G' i t) t :=
    (hψ' t).smul_const (f i l)
  have hG' (i : ℕ) : ContinuousOn (G' i) (Icc l r₀) :=
    ((Complex.continuous_ofReal.comp hdψ).smul continuous_const).continuousOn
  have hM (i : ℕ) (hf : ‖f i l‖ ≤ C₀) (t : ℝ) (ht : t ∈ Icc l r₀) : ‖G' i t‖ ≤ K := by
    change ‖(dψ t : ℂ) • f i l‖ ≤ K
    rw [norm_smul, Complex.norm_real]
    exact mul_le_mul (hD₁ ⟨t, ht, rfl⟩) hf (norm_nonneg _) hD₁'
  have habs (t : ℝ) (ht : t ∈ Icc l r) : |t| ≤ T := by
    apply abs_le.mpr
    exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le l)).trans ht.1,
      ht.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  have htop : Tendsto (fun i => τ*(c.mass*a i)) atTop atTop := by
    exact ((tendsto_const_mul_atTop_of_pos hτ).mpr
      ((tendsto_const_mul_atTop_of_pos hm).mpr hscale))
  have hgap : ∀ᶠ i in atTop,
      (r₀-l)*(K*((τ*(c.mass*a i))⁻¹*(1+β))) < δ/2 * (∫ t in l..r₀, ψ t) := by
    have h := (((tendsto_inv_atTop_zero.comp htop).mul_const (1+β)).const_mul K).const_mul (r₀-l)
    have hzero : Tendsto (fun i => (r₀-l)*(K*((τ*(c.mass*a i))⁻¹*(1+β)))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul, mul_zero] using h
    exact hzero.eventually_lt_const (mul_pos (half_pos hδ) hψmass)
  have hW (t : ℝ) (u : x.H.E) :
      x.wait (L*t) u = x.D.energy.bounded (wave (-(τ*t))) u := by
    rw [Realized.wait, x.D.wait, forwardWave, show -(L*t)/c.hbar = -(τ*t) by dsimp only [τ]; ring]
  filter_upwards [hRows, hfirst, hannular, hsmall, hgap, hmod, hC₀,
    sharpGuardRows_wait_error v hRows, hscale.eventually (eventually_gt_atTop (0 : ℝ))]
    with i hi hkick hann hsmall_i hgap_i hmod_i hC₀_i hw ha
  have hn := hi.1
  have hnorm : ‖ξ i‖ ≤ 1+β := by
    have he : ξ i = w.W ((L*b) • dilate L (amplitude c.hbar z)) (x.J (v i)) -
        (β : ℂ) • x.J (v i) := by rw [hkick]; abel
    rw [he]
    apply (norm_sub_le _ _).trans
    simp only [LinearIsometryEquiv.norm_map, hn, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, mul_one, le_refl]
  have hpair (t : ℝ) (ht : t ∈ Icc l r) : 2*δ ≤ β*(⟪f i t,x.J (v i)⟫_ℂ).re := by
    have he : ⟪f i t,x.J (v i)⟫_ℂ = ⟪P i (V i t),V i t⟫_ℂ := by
      simpa only [f, V, LinearIsometryEquiv.apply_symm_apply] using
        ((sharpReturnSecond w z L b t).inner_map_map (f i t) (x.J (v i))).symm
    have hproj : P i (P i (V i t)) = P i (V i t) := DFunLike.congr_fun (hP i).2 _
    have hself : ⟪P i (V i t),P i (V i t)⟫_ℂ = ⟪P i (V i t),V i t⟫_ℂ := by
      have h := (P i).adjoint_inner_right (P i (V i t)) (V i t)
      rwa [(hP i).1.adjoint_eq, hproj] at h
    have hreal : (⟪P i (V i t),P i (V i t)⟫_ℂ).re = ‖P i (V i t)‖^2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [he, ← hself, hreal, show 2*δ = β*μ^2 by dsimp only [δ]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ.le (hann t ht) 2) hβ.le
  have hwait (t : ℝ) (ht : t ∈ Icc l r) :
      ‖x.D.energy.bounded (wave (-(τ*t))) (x.J (v i)) -
        wave (-(τ*t)) (c.mass*a i) • x.J (v i)‖ ≤ ε i := by
    have he : -(L*t)/c.hbar = -(τ*t) := by dsimp only [τ]; ring
    rw [← hW, ← he]
    have hbnd := hw (L*t)
    apply hbnd.trans
    have htm : |L*t/c.hbar| ≤ τ*T := by
      rw [show L*t/c.hbar = τ*t by dsimp only [τ]; ring, abs_mul, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left (habs t ht) hτ.le
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left htm hm.le])
      (Real.rpow_nonneg ha.le _)
  have hf₀ : ‖f i l‖ ≤ C₀ := by
    simpa only [f, LinearIsometryEquiv.norm_map, V] using hC₀_i l hl
  have hinput : ‖(β : ℂ) • x.J (v i)+ξ i‖ ≤ 1 := by
    rw [← hkick,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hn]
  have hclose (t : ℝ) (ht : t ∈ Icc l r₀) : ‖f i t - f i l‖ ≤ δ/2 := by
    apply hmod_i l hl t (hsub ht)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.1)]
    have ht₀ : t ≤ l+ρ/2 := ht.2.trans (min_le_right _ _)
    linarith
  have hgap' : (r₀-l)*(K*((τ*(c.mass*a i))⁻¹*‖ξ i‖)) < δ/2 * (∫ t in l..r₀, ψ t) :=
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm
      (inv_nonneg.mpr (mul_nonneg hτ.le (mul_nonneg hm.le ha.le)))) hK)
      (sub_nonneg.mpr hlr₀.le)).trans_lt hgap_i)
  obtain ⟨t, ht, hp⟩ := sharpReturn_pairing_in_interval_of_frozen x.D.energy hτ
    (mul_pos hm ha) hlr₀ (x.J (v i)) (ξ i) (f i l) hβ.le hψ.continuousOn hψpos
    (fun _ => rfl) (fun t _ => hG i t) (hG' i) (hM i hf₀)
    (by simp [ψ]) (by simp [ψ]) hf₀ (hpair l hl) (fun t ht => hwait t (hsub ht))
    (le_refl (η i)) hsmall_i hgap' hclose hinput
  have hp' : β*μ^2/4 ≤ ‖⟪f i t,x.D.energy.bounded (wave (-(τ*t)))
      ((β : ℂ) • x.J (v i) + ξ i)⟫_ℂ‖ := by
    convert hp using 1
    dsimp [δ]
    ring
  refine ⟨t,hsub ht,?_⟩
  rw [closingPulse_exit_apply, hkick, hW]
  simpa only [f, V, LinearIsometryEquiv.apply_symm_apply, sharpReturnSecond] using
    hp'.trans_eq (congrArg norm
      ((sharpReturnSecond w z L b t).inner_map_map (f i t)
        (x.D.energy.bounded (wave (-(τ*t))) ((β : ℂ) • x.J (v i) + ξ i))).symm)

/-- Consume the exact bounded-annular-count test supplied by a chosen
localized annulus. This applies to the soft witness and to the general
bounded-annulus witness. -/
private theorem sharpReturn_physicalPairing_of_guardRows
    (S : Sectors x.H) (w : Field x) (z : Label)
    (hAnn : Annular (amplitude c.hbar z)) {L : ℝ} (hL : 0 < L) {b : ℝ}
    {l r : ℝ} (hlr : l < r) {V : Set Space3} (hV : MeasurableSet V) (K : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hTests : SharpReturnAnnularTests S w z L b (Icc l r) V hV K μ)
    (v ξ : ℕ → x.H.E) {β : ℝ} (hβ : 0 < β)
    (hRows : SharpGuardRows v)
    (hExterior : ∀ᶠ i in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V)
    (hfirst : ∀ᶠ i in atTop, w.W ((L*b) • dilate L (amplitude c.hbar z)) (x.J (v i)) =
      (β : ℂ) • x.J (v i) + ξ i)
    (hlow : Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4))) (ξ i)‖)
      atTop (𝓝 0)) :
    let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
    let P := carry x.J Q
    ∀ᶠ i in atTop, ∃ t ∈ Icc l r, β*μ^2/4 ≤
      ‖⟪P (sharpReturnSecond w z L b t (x.J (v i))),
        exitRun w (closingPulse c t z hAnn) L b (x.J (v i))⟫_ℂ‖ := by
  obtain ⟨hnorm,hbra,_,hcont⟩ := hTests
  let E := Ioc (0:ℝ) (K:ℝ)
  let C := (sharpBandCount V hV).spectral S
  let Q := C.P E
  let P := carry x.J Q
  let U := sharpReturnSecond w z L b
  have hQ : Body.project Q := by
    refine ⟨C.symm E measurableSet_Ioc,?_⟩
    exact (C.inter E E measurableSet_Ioc measurableSet_Ioc).symm.trans
      (congrArg C.P (inter_self E))
  have hP : Body.project P := by
    refine ⟨?_,?_⟩
    · change IsSelfAdjoint (carry x.J Q)
      rw [ContinuousLinearMap.isSelfAdjoint_iff', ← carryAdj, hQ.1.adjoint_eq]
    · change carry x.J Q * carry x.J Q = carry x.J Q
      ext u
      simp only [mul_apply_eq_comp,carryApply,x.J.symm_apply_apply]
      exact congrArg x.J (DFunLike.congr_fun hQ.2 (x.J.symm u))
  have hContract (u : x.H.E) : ‖P u‖ ≤ ‖u‖ := by
    dsimp only [P]
    rw [carryApply,LinearIsometryEquiv.norm_map]
    have hU := C.mass (x.J.symm u) univ MeasurableSet.univ
    rw [C.unit,one_apply_eq_self,LinearIsometryEquiv.norm_map] at hU
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← C.mass _ E measurableSet_Ioc, ← hU]
    let := C.finite (x.J.symm u)
    exact measureReal_mono (subset_univ E)
  have hLower : ∀ᶠ i in atTop, ∀ t ∈ Icc l r, μ ≤ ‖P (U t (x.J (v i)))‖ := by
    filter_upwards [hRows,hExterior] with i hi he t ht
    dsimp only [P]
    rw [carryApply,LinearIsometryEquiv.norm_map]
    exact hnorm t ht (v i) hi.1 he
  let bra (t : ℝ) (u : x.H.E) := (U t).symm (P (U t u))
  have hVac : Continuous (fun t => bra t (x.J S.vac)) :=
    sharpReturn_conjugateProjection_continuous U hcont P _
  have hMod (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ ε > (0:ℝ), ∀ᶠ i : ℕ in atTop,
        ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, dist s t < ε →
          ‖bra t (x.J (v i)) - bra s (x.J (v i))‖ ≤ ρ := by
    obtain ⟨ε,hε,hm⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hVac.continuousOn) ρ hρ
    refine ⟨ε,hε,?_⟩
    filter_upwards [hRows,hExterior] with i hi he s hs t ht hst
    have hts : dist t s < ε := by rwa [dist_comm]
    have hh := hbra t s (v i) hi.1 (sharpOffBand_mem_of_wave S hV he)
    have he : dist (bra t (x.J (v i))) (bra s (x.J (v i))) =
        dist (bra t (x.J S.vac)) (bra s (x.J S.vac)) := by
      simpa only [bra,P,carryApply,U] using hh
    rw [← dist_eq_norm,he]
    exact (hm t ht s hs hts).le
  have hBound : ∀ᶠ i in atTop, ∀ t ∈ Icc l r, ‖P (U t (x.J (v i)))‖ ≤ 1 := by
    filter_upwards [hRows] with i hi t _
    exact (hContract _).trans (by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hi.1])
  exact sharpReturn_frozenPairing_of_guardRows w z hAnn hL hlr v ξ hβ hμ hRows hfirst hlow
    (fun _ => P) (fun _ => hP) hLower hMod zero_le_one hBound

/-- The graph price of the finite count projection transfers to the
outgoing test if the inverse coordinate transformation pays the positive
graph comparison. The large-strength test uses the unscaled true price. -/
theorem sharpReturn_graphTest_of_guardRows
    (S : Sectors x.H) (w : Field x) (z : Label)
    (hAnn : Annular (amplitude c.hbar z)) (large : Bool) (n N : ℕ) {l u : ℝ} (hlu : l < u)
    (hL : 0 < sharpScale n)
    {V : Set Space3} (hV : MeasurableSet V) (K : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hTests : SharpReturnAnnularTests S w z (sharpScale n) (sharpStrength large n) (Icc l u) V hV K μ)
    (v ξ : ℕ → x.H.E) {β : ℝ} (hβ : 0 < β)
    (hRows : SharpGuardRows v)
    (hExterior : ∀ᶠ i in atTop, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V)
    (hfirst : ∀ᶠ i in atTop, w.W ((sharpScale n*sharpStrength large n) •
      dilate (sharpScale n) (amplitude c.hbar z)) (x.J (v i)) = (β : ℂ) • x.J (v i) + ξ i)
    (hlow : Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4))) (ξ i)‖)
      atTop (𝓝 0))
    {p p' j q r C D G : ℝ} (hslack : p' < 5*r/3)
    (hj : 0 ≤ j) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hTrue : x.D.energy.nonnegative) (hOut : (sharpOutputEnergy x large).nonnegative)
    (hCompare : ∀ y z, Graph ((sharpOutputEnergy x large).power j) y z →
      x.D.energy.graphBound q (if large then y else x.F.scaling (sharpScale n) y) (G*‖z‖))
    (hIn : ∀ᶠ i in atTop, x.F.energy.graphBound p
      ((x.F.scaling (sharpScale n)).symm (x.J (v i))) (C*((i:ℝ)^4)^p'))
    (hPrice : let Q := ((sharpBandCount V hV).spectral S).P (Ioc 0 (K:ℝ))
      ∀ᶠ i in atTop, ∀ t ∈ Icc l u,
        let y := Q (x.J.symm (sharpReturnSecond w z (sharpScale n)
          (sharpStrength large n) t (x.J (v i))))
        x.D.energy.graphBound (-q) (x.J y) (D*((i:ℝ)^4)^(-(5*r/3))*‖y‖)) :
    ∃ t ∈ Icc l u, ∃ v u, Graph (x.F.energy.power p) v u ∧
      ¬ (sharpOutputEnergy x large).graphBound j
        (sharpPhysicalExit w z hAnn large n t v) ((N : ℝ)*‖u‖) := by
  let PVM := (sharpBandCount V hV).spectral S
  let Q := PVM.P (Ioc 0 (K:ℝ))
  let P := carry x.J Q
  let f (i : ℕ) (t : ℝ) := P (sharpReturnSecond w z (sharpScale n)
    (sharpStrength large n) t (x.J (v i)))
  let U : Unitary x.H x.H := if large then LinearIsometryEquiv.refl ℂ _ else
    (x.F.scaling (sharpScale n)).symm
  have hEq (y : x.H.E) : U y = if large then y else (x.F.scaling (sharpScale n)).symm y := by
    cases large <;> rfl
  have hEqInv (y : x.H.E) : U.symm y = if large then y else x.F.scaling (sharpScale n) y := by
    cases large <;> rfl
  have hPair := sharpReturn_physicalPairing_of_guardRows S w z hAnn hL hlu hV K hμ
    hTests v ξ hβ hRows hExterior hfirst hlow
  have hContract (y : x.H.E) : ‖Q y‖ ≤ ‖y‖ := by
    have hMass := PVM.mass y univ MeasurableSet.univ
    rw [PVM.unit,one_apply_eq_self] at hMass
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← PVM.mass _ _ measurableSet_Ioc, ← hMass]
    let := PVM.finite y
    exact measureReal_mono (subset_univ _)
  have hOutPrice : ∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc l u,
      (sharpOutputEnergy x large).graphBound (-j) (U (f i t))
        ((G*D)*((i:ℝ)^4)^(-(5*r/3))) := by
    dsimp only at hPrice
    filter_upwards [hPrice,hRows] with i hi hRow t ht
    have hBound : ‖Q (x.J.symm (sharpReturnSecond w z (sharpScale n)
        (sharpStrength large n) t (x.J (v i))))‖ ≤ 1 := by
      refine (hContract _).trans ?_
      rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map,hRow.1]
    obtain ⟨a,ha,han⟩ := hi t ht
    have hBra : x.D.energy.graphBound (-q) (f i t) (D*((i:ℝ)^4)^(-(5*r/3))) := by
      refine ⟨a,?_ ,han.trans ?_⟩
      · simpa only [f,P,carryApply] using ha
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hBound
          (mul_nonneg hD (Real.rpow_nonneg (by positivity) _))
    obtain ⟨g,hg,hgn⟩ := hBra
    have h := transfer_inversePower_price_of_loss x.D.energy (sharpOutputEnergy x large)
      hTrue hOut U hj hG (fun y z hz => by rw [hEqInv]; exact hCompare y z hz) hg hgn
    simpa only [mul_assoc] using h
  have ha : Tendsto (fun i : ℕ => (i:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine sharpReturn_graphTest_on_interval x.F.energy (sharpOutputEnergy x large) hOut ha hslack
    (Nat.cast_nonneg N) (mul_nonneg hG hD) (by positivity : 0 < β*μ^2/4)
    (sharpPhysicalExit w z hAnn large n)
    (fun i => (x.F.scaling (sharpScale n)).symm (x.J (v i))) (fun i t => U (f i t))
    hIn hOutPrice ?_
  exact hPair.mono fun i ⟨t,ht,hpair⟩ =>
    ⟨t,ht,by simpa only [hEq,sharpPhysicalExit_pairing_eq] using hpair⟩

end QG.Scalar.Dynamics.Radiation
