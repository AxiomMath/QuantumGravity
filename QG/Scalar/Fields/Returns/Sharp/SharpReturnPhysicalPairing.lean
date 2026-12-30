import QG.Scalar.Fields.Returns.Sharp.SharpReturnPairing

/-! The interval estimate evaluated on the actual physical two-kick word. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Interval

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

def sharpReturnSecond (w : Field x) (z : Label) (L b t : ℝ) : Unitary x.H x.H :=
  w.W ((L*b) • dilate L (-freeFlight t (amplitude c.hbar z)))

/-- Transport the tested matrix element to either exact output coordinate
used by the sharp return clauses, with the prescribed input dilation. -/
theorem sharpPhysicalExit_pairing_eq (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (large : Bool) (n : ℕ) (t : ℝ) (u v : x.H.E) :
    let L := sharpScale n
    let test := if large then u else (x.F.scaling L).symm u
    ⟪test,sharpPhysicalExit w z hz large n t ((x.F.scaling L).symm v)⟫_ℂ =
      ⟪u,exitRun w (closingPulse c t z hz) L (sharpStrength large n) v⟫_ℂ := by
  cases large
  · change ⟪(x.F.scaling (sharpScale n)).symm u, (x.F.scaling (sharpScale n)).symm
      (exitRun w (closingPulse c t z hz) (sharpScale n) (sharpStrength false n)
        (x.F.scaling (sharpScale n) ((x.F.scaling (sharpScale n)).symm v)))⟫_ℂ = _
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.inner_map_map]
  · change ⟪u,exitRun w (closingPulse c t z hz) (sharpScale n) (sharpStrength true n)
      (x.F.scaling (sharpScale n) ((x.F.scaling (sharpScale n)).symm v))⟫_ℂ = _
    rw [LinearIsometryEquiv.apply_symm_apply]

/-- On each compact interval, the exit has overlap at least `β*μ²/2`
with the actual projected second-kick test for every sufficiently high row.
The annular inputs are the first-kick vacuum coefficient and low spectral
estimate, the uniform nonzero projection norm, and the differentiable bra. -/
theorem sharp_closing_pairing_on_interval (w : Field x) (z : Label)
    (hz : Annular (amplitude c.hbar z)) {L b l r : ℝ} (hL : 0 < L) (hlr : l < r)
    {R : Radius} {p : Body.Calibration R} {F : Factors x} (M : Body.Assignment F p)
    (v ξ : ℕ → x.H.E) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hRows : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ‖v i‖ = 1 ∧ M.fixed (v i) = v i ∧
      M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (v i) = v i)
    (hfirst : ∀ᶠ i in atTop, w.W ((L*b) • dilate L (amplitude c.hbar z)) (x.J (v i)) =
      (β : ℂ) • x.J (v i) + ξ i)
    (hlow : Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4))) (ξ i)‖)
      atTop (𝓝 0))
    (P : ℕ → Op x.H) (hP : ∀ i, Body.project (P i))
    (du : ℕ → ℝ → x.H.E) {C₀ C₁ : ℝ}
    (hannular : ∀ᶠ i in atTop, ∀ t ∈ Icc l r,
      μ ≤ ‖P i (sharpReturnSecond w z L b t (x.J (v i)))‖)
    (hbra : ∀ i t, t ∈ Icc l r → HasDerivAt
      (fun t => (sharpReturnSecond w z L b t).symm
        (P i (sharpReturnSecond w z L b t (x.J (v i))))) (du i t) t)
    (hdu : ∀ i, ContinuousOn (du i) (Icc l r))
    (hC₀ : ∀ i t, t ∈ Icc l r → ‖P i (sharpReturnSecond w z L b t (x.J (v i)))‖ ≤ C₀)
    (hC₁ : ∀ i t, t ∈ Icc l r → ‖du i t‖ ≤ C₁) :
    ∀ᶠ i in atTop, ∃ t ∈ Icc l r, β*μ^2/2 ≤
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
  let ψ (t : ℝ) := (t-l)*(r-t)
  let dψ (t : ℝ) := l+r-2*t
  have hψ : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hdψ : Continuous dψ := by dsimp only [dψ]; fun_prop
  have hψ' (t : ℝ) : HasDerivAt ψ (dψ t) t := by
    have hleft : HasDerivAt (fun t : ℝ => t-l) 1 t := (hasDerivAt_id t).sub_const l
    have hright : HasDerivAt (fun t : ℝ => r-t) (-1) t := by
      exact (hasDerivAt_id t).const_sub r
    have hmul : HasDerivAt ψ (1*(r-t)+(t-l)*(-1)) t := hleft.mul hright
    convert hmul using 1
    dsimp only [dψ]
    ring
  have hψpos (t : ℝ) (ht : t ∈ Icc l r) : 0 ≤ ψ t :=
    mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  have hψmass : 0 < ∫ t in l..r, ψ t := by
    apply intervalIntegral.integral_pos hlr hψ.continuousOn
    · exact fun t ht => hψpos t ⟨ht.1.le, ht.2⟩
    · refine ⟨(l+r)/2, ⟨by linarith, by linarith⟩, ?_⟩
      exact mul_pos (by linarith) (by linarith)
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.bddAbove_image hψ.norm.continuousOn
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.bddAbove_image hdψ.norm.continuousOn
  have hD₀' : 0 ≤ D₀ := (norm_nonneg _).trans (hD₀ ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩)
  have hD₁' : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩)
  have hC₀' : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 l ⟨le_rfl, hlr.le⟩)
  have hC₁' : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 l ⟨le_rfl, hlr.le⟩)
  let K := D₀*C₁ + D₁*C₀
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let G (i : ℕ) (t : ℝ) := (ψ t : ℂ) • f i t
  let G' (i : ℕ) (t : ℝ) := (ψ t : ℂ) • du i t + (dψ t : ℂ) • f i t
  have hG (i : ℕ) (t : ℝ) (ht : t ∈ Icc l r) : HasDerivAt (G i) (G' i t) t := by
    have he : HasDerivAt (fun t => ψ t • f i t) (ψ t • du i t + dψ t • f i t) t :=
      (hψ' t).smul (hbra i t ht)
    convert he using 1
  have hG' (i : ℕ) : ContinuousOn (G' i) (Icc l r) := by
    have hf : ContinuousOn (f i) (Icc l r) := fun t ht => (hbra i t ht).continuousAt.continuousWithinAt
    change ContinuousOn (fun t => (ψ t : ℂ) • du i t + (dψ t : ℂ) • f i t) _
    exact ((Complex.continuous_ofReal.comp hψ).continuousOn.smul (hdu i)).add
      ((Complex.continuous_ofReal.comp hdψ).continuousOn.smul hf)
  have hM (i : ℕ) (t : ℝ) (ht : t ∈ Icc l r) : ‖G' i t‖ ≤ K := by
    have hf : ‖f i t‖ ≤ C₀ := by simpa only [f, LinearIsometryEquiv.norm_map, V] using hC₀ i t ht
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real]
    exact add_le_add (mul_le_mul (hD₀ ⟨t, ht, rfl⟩) (hC₁ i t ht) (norm_nonneg _) hD₀')
      (mul_le_mul (hD₁ ⟨t, ht, rfl⟩) hf (norm_nonneg _) hD₁')
  have habs (t : ℝ) (ht : t ∈ Icc l r) : |t| ≤ T := by
    apply abs_le.mpr
    exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le l)).trans ht.1,
      ht.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  have htop : Tendsto (fun i => τ*(c.mass*a i)) atTop atTop := by
    exact ((tendsto_const_mul_atTop_of_pos hτ).mpr
      ((tendsto_const_mul_atTop_of_pos hm).mpr hscale))
  have hgap : ∀ᶠ i in atTop,
      (r-l)*(K*((τ*(c.mass*a i))⁻¹*(1+β))) < δ/2 * (∫ t in l..r, ψ t) := by
    have h := (((tendsto_inv_atTop_zero.comp htop).mul_const (1+β)).const_mul K).const_mul (r-l)
    have hzero : Tendsto (fun i => (r-l)*(K*((τ*(c.mass*a i))⁻¹*(1+β)))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul, mul_zero] using h
    exact hzero.eventually_lt_const (mul_pos (half_pos hδ) hψmass)
  have hW (t : ℝ) (u : x.H.E) :
      x.wait (L*t) u = x.D.energy.bounded (wave (-(τ*t))) u := by
    rw [Realized.wait, x.D.wait, forwardWave, show -(L*t)/c.hbar = -(τ*t) by dsimp only [τ]; ring]
  filter_upwards [hRows, hfirst, hannular, hsmall, hgap,
    hscale.eventually (sharpRow_wait_error M), hscale.eventually (eventually_gt_atTop (0 : ℝ))]
    with i hi hkick hann hsmall_i hgap_i hw ha
  obtain ⟨hn, hfixed, hbin⟩ := hi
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
    have hbnd := hw (v i) hfixed hbin (L*t)
    rw [hn, mul_one] at hbnd
    apply hbnd.trans
    have htm : |L*t/c.hbar| ≤ τ*T := by
      rw [show L*t/c.hbar = τ*t by dsimp only [τ]; ring, abs_mul, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left (habs t ht) hτ.le
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left htm hm.le])
      (Real.rpow_nonneg ha.le _)
  obtain ⟨t, ht, hp⟩ := sharpReturn_pairing_in_interval x.D.energy hτ (mul_pos hm ha) hlr
    (x.J (v i)) (ξ i) hβ.le hψ.continuousOn hψpos (fun _ => rfl) (hG i) (hG' i) (hM i)
    (by simp [ψ]) (by simp [ψ])
    (fun t ht => by simpa only [f, LinearIsometryEquiv.norm_map, V] using hC₀ i t ht)
    hpair hwait (le_refl (η i)) hsmall_i
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm
      (inv_nonneg.mpr (mul_nonneg hτ.le (mul_nonneg hm.le ha.le)))) hK) (sub_nonneg.mpr hlr.le)).trans_lt hgap_i)
  refine ⟨t, ht, ?_⟩
  rw [closingPulse_exit_apply, hkick, hW]
  simpa only [f, V, LinearIsometryEquiv.apply_symm_apply, sharpReturnSecond] using
    hp.trans_eq (congrArg norm
      ((sharpReturnSecond w z L b t).inner_map_map (f i t)
        (x.D.energy.bounded (wave (-(τ*t))) ((β : ℂ) • x.J (v i) + ξ i))).symm)

end QG.Scalar.Fields
