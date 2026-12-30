import QG.Scalar.Fields.Reconstruction.WaveConeCutoff
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceCone

/-! Quantitative compactly supported wave energies for the rescaled exterior balls. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Fields
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private spatialSlice_contDiff from QG.Scalar.Fields.Reconstruction.LocalizedWaveEnergy
open private smoothTransition_deriv_eq_zero smoothTransition_fderiv_apply from
  QG.Scalar.Fields.Reconstruction.WaveConeCutoff
open private state_contDiffOn_one contDiff_cutoff_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteEnergy
open private d4_eventuallyEq_of_germ from QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy

private theorem localizedWaveEnergy_le {E χ : Function4} {F : Axis → Function4}
    {K : Set Space3} {a b C : ℝ} (hK : IsCompact K)
    (hE : ContDiff ℝ 1 E) (hχ : ContDiff ℝ 1 χ) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hχs : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ∀ x ∉ K, χ (s,x) = 0)
    (hχn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ χ (t,x))
    (hbulk : ∀ t ∈ Ico a b, ∀ x, 0 < χ (t,x) →
      d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x ≤ C * E (t,x))
    (hflux : ∀ t ∈ Ico a b, ∀ x,
      d4 χ 0 (t,x) * E (t,x) + ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x) ≤ 0) :
    ∀ t ∈ Icc a b, (∫ x, χ (t,x) * E (t,x)) ≤
      (∫ x, χ (a,x) * E (a,x)) * Real.exp (C * (t-a)) := by
  let D : Function4 := fun p => χ p * E p
  let G (k : Axis) : Function4 := fun p => χ p * F k p
  let R : Function4 := fun p =>
    d4 D 0 p + ∑ k, partialD (fun y => G k (p.1,y)) k p.2
  let A (t : ℝ) := ∫ x, D (t,x)
  have hDc : ContDiff ℝ 1 D := hχ.mul hE
  have hA (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt A (∫ x, R (t,x)) t ∧ Integrable (fun x => R (t,x)) :=
    compact_spatial_energy_balance hK hDc (fun k => hχ.mul (hF k))
      ((hχs t ht).mono fun s hs x hx => by simp [D,hs x hx])
      (fun k x hx => by simp [(hχs t ht).self_of_nhds x hx]) (fun _ => rfl)
  have hR (t : ℝ) (ht : t ∈ Ico a b) :
      (∫ x, R (t,x)) ≤ C * A t := by
    have ht' := Ico_subset_Icc_self ht
    have hDint : Integrable (fun x => D (t,x)) :=
      (spatialSlice_contDiff hDc t).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK fun x hx => by simp [D,(hχs t ht').self_of_nhds x hx])
    rw [← integral_const_mul]
    apply integral_mono (hA t ht').2 (hDint.const_mul C)
    intro x
    have hsplit : R (t,x) =
        χ (t,x) * (d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x) +
          (d4 χ 0 (t,x) * E (t,x) +
            ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x)) := by
      unfold R D G
      rw [Gauge.d4_mul (hχ.differentiable one_ne_zero (t,x))
        (hE.differentiable one_ne_zero (t,x))]
      simp_rw [QG.Geometry.partialD_mul
        ((spatialSlice_contDiff hχ t).differentiable one_ne_zero x)
        ((spatialSlice_contDiff (hF _) t).differentiable one_ne_zero x)]
      simp only [Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      have hs : ∑ k, F k (t,x) * partialD (fun y => χ (t,y)) k x =
          ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hs]
      ring
    have hb : χ (t,x) * (d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x)
        ≤ χ (t,x) * (C * E (t,x)) :=
      match eq_or_lt_of_le (hχn t ht' x) with
      | Or.inl hz => by rw [← hz,zero_mul,zero_mul]
      | Or.inr hp => mul_le_mul_of_nonneg_left (hbulk t ht x hp) hp.le
    change R (t,x) ≤ C * D (t,x)
    rw [hsplit]
    dsimp only [D]
    nlinarith only [hb,hflux t ht x]
  intro t ht
  have h := spatial_energy_le (E := A) (R := fun s => ∫ x, R (s,x)) (B := 0)
    (fun s hs => (hA s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hA s (Ico_subset_Icc_self hs)).1)
    (fun s hs => by rw [add_zero]; exact hR s hs) t ht
  rw [gronwallBound_ε0] at h
  exact h

/-- The Lebesgue energy on an inner ball at any comparison time is
controlled by its initial energy on the original ball. The wave flux
only needs to be controlled up to the shrinking boundary. -/
theorem waveEnergy_ball_le {E : Function4} {F : Axis → Function4}
    {T R r v C : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hv : 0 ≤ v) (hSpace : r < R - v * T)
    (hE : ContDiff ℝ 1 E) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hEn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ E (t,x))
    (hbulk : ∀ t ∈ Ico 0 T, ∀ x ∈ ball 0 (R - v * t),
      d4 E 0 (t,x) + ∑ k, partialD (fun y => F k (t,y)) k x ≤ C * E (t,x))
    (hflux : ∀ t ∈ Ico 0 T, ∀ x ∈ ball 0 (R - v * t),
      - (∑ k, ⟪x, axis k⟫_ℝ * F k (t,x)) ≤ v * ‖x‖ * E (t,x)) :
    ∀ t ∈ Icc 0 T, (∫ x in ball (0 : Space3) r, E (t,x)) ≤
      (∫ x in ball (0 : Space3) R, E (0,x)) * Real.exp (C * t) := by
  let width := (R - v * T) ^ 2 - r ^ 2
  have hwidth : 0 < width :=
    sub_pos.mpr ((sq_lt_sq₀ hr.le (hr.trans hSpace).le).mpr hSpace)
  let rad (t : ℝ) := R - v*t
  have hrad (t : ℝ) (ht : t ∈ Icc 0 T) : r < rad t :=
    hSpace.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hv) _)
  let ψ : Function4 := fun p => (rad p.1 ^ 2 - ‖p.2‖ ^ 2) / width
  let χ : Function4 := fun p => Real.smoothTransition (ψ p)
  have hψ : ContDiff ℝ 1 ψ :=
    (((contDiff_const.sub (contDiff_const.mul contDiff_fst)).pow 2).sub
      (contDiff_snd.norm_sq ℝ)).div_const _
  have hχ : ContDiff ℝ 1 χ := Real.smoothTransition.contDiff.comp hψ
  have hχn (t : ℝ) (x : Space3) : 0 ≤ χ (t,x) := Real.smoothTransition.nonneg _
  have hχ₁ (t : ℝ) (x : Space3) : χ (t,x) ≤ 1 := Real.smoothTransition.le_one _
  have hχzero (t : ℝ) (x : Space3) (hx : |rad t| ≤ ‖x‖) : χ (t,x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by rw [← sq_abs (rad t)]; exact pow_le_pow_left₀ (abs_nonneg _) hx _)) hwidth.le)
  have hχpos (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space3) (hx : 0 < χ (t,x)) :
      x ∈ ball 0 (rad t) := by
    rw [mem_ball_zero_iff]
    by_contra! h
    exact hx.ne' (hχzero t x (by rwa [abs_of_pos (hr.trans (hrad t ht))]))
  have hχone (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space3) (hx : x ∈ ball (0 : Space3) r) :
      χ (t,x) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hwidth).mpr
    rw [one_mul]
    have h₁ := pow_le_pow_left₀ (norm_nonneg x) (mem_ball_zero_iff.mp hx).le 2
    have h₂ := pow_le_pow_left₀ (hr.trans hSpace).le
      (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hv) R) 2
    dsimp only [width,rad] at *
    linarith
  let L := |R| + v*(T+1)
  have hsupport (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᶠ s in 𝓝 t, ∀ x ∉ closedBall (0 : Space3) L, χ (s,x) = 0 := by
    have ht' : t ∈ Ioo (-1) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
    intro x hx
    apply hχzero s x
    rw [mem_closedBall_zero_iff,not_le] at hx
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hv]
    have hS : |s| ≤ T+1 := abs_le.mpr ⟨by linarith [hs.1],hs.2.le⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hS hv) |R|).trans hx.le
  have htime (t : ℝ) (x : Space3) :
      d4 ψ 0 (t,x) = (-2 * v * rad t) / width := by
    have hf : HasDerivAt rad (-v) t := by
      have h : HasDerivAt (fun s : ℝ => v * s) v t := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul v
      simpa only [rad,zero_sub] using h.const_sub R
    have hd := (((hf.pow 2).comp_hasFDerivAt (t,x)
      (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt).sub
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.comp (t,x)
          (ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt)).mul_const width⁻¹
    change HasFDerivAt (fun p : Four => (rad p.1 ^ 2 - ‖p.2‖ ^ 2) * width⁻¹) _ (t,x) at hd
    rw [d4,show ψ = fun p => (rad p.1 ^ 2 - ‖p.2‖ ^ 2) * width⁻¹ from
      funext fun _ => div_eq_mul_inv _ _, hd.fderiv,div_eq_mul_inv]
    simp [unit4]
    ring
  have hspace (t : ℝ) (x : Space3) (k : Axis) :
      partialD (fun y => ψ (t,y)) k x = (-2 * ⟪x, axis k⟫_ℝ) / width := by
    have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (rad t ^ 2)).mul_const width⁻¹
    change fderiv ℝ (fun y : Space3 => (rad t ^ 2 - ‖y‖ ^ 2) / width) x (axis k) = _
    simp_rw [div_eq_mul_inv]
    rw [hd.fderiv]
    simp [mul_comm]
  have hboundary (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space3) :
      d4 χ 0 (t,x) * E (t,x) +
        ∑ k, partialD (fun y => χ (t,y)) k x * F k (t,x) ≤ 0 := by
    let d := deriv Real.smoothTransition (ψ (t,x))
    have hd : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
    have hdt : d4 χ 0 (t,x) = d * d4 ψ 0 (t,x) :=
      smoothTransition_fderiv_apply (hψ.differentiable one_ne_zero (t,x))
    have hdx (k : Axis) : partialD (fun y => χ (t,y)) k x =
        d * partialD (fun y => ψ (t,y)) k x :=
      smoothTransition_fderiv_apply
        ((spatialSlice_contDiff hψ t).differentiable one_ne_zero x)
    simp only [hdt,hdx,mul_assoc,← Finset.mul_sum,← mul_add]
    rcases le_or_gt (ψ (t,x)) 0 with hz | hp
    · simp [d,smoothTransition_deriv_eq_zero hz]
    · apply mul_nonpos_of_nonneg_of_nonpos hd
      have ht' := Ico_subset_Icc_self ht
      have hX := hχpos t ht' x (Real.smoothTransition.pos_of_pos hp)
      have hn := mul_nonneg hv (hEn t ht' x)
      have hsize := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hX).le hn
      simp only [htime,hspace,div_eq_mul_inv]
      have hs : (∑ k : Axis, -2 * ⟪x, axis k⟫_ℝ * width⁻¹ * F k (t,x)) =
          (2 * width⁻¹) * -(∑ k, ⟪x, axis k⟫_ℝ * F k (t,x)) := by
        rw [← Finset.sum_neg_distrib,Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hs]
      have hsum := mul_le_mul_of_nonneg_left
        ((hflux t ht x hX).trans (by simpa only [mul_assoc,mul_left_comm] using hsize))
        (mul_nonneg (by norm_num) (inv_nonneg.mpr hwidth.le) : 0 ≤ 2 * width⁻¹)
      nlinarith only [hsum]
  intro t ht
  have hp := localizedWaveEnergy_le (isCompact_closedBall (0 : Space3) L)
    hE hχ hF hsupport (fun s _ => hχn s) (fun s hs x hx =>
      hbulk s hs x (hχpos s (Ico_subset_Icc_self hs) x hx)) hboundary t ht
  have hInt (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (fun x => χ (s,x) * E (s,x)) :=
    ((spatialSlice_contDiff hχ s).mul (spatialSlice_contDiff hE s)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Space3) L) fun x hx => by
        rw [(hsupport s hs).self_of_nhds x hx,zero_mul])
  have hIntBall (s u : ℝ) : IntegrableOn (fun x => E (s,x)) (ball 0 u) :=
    (spatialSlice_contDiff hE s).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space3) u) |>.mono_set ball_subset_closedBall
  have hInner : (∫ x in ball (0 : Space3) r, E (t,x)) ≤ ∫ x, χ (t,x) * E (t,x) := by
    rw [← integral_indicator (isOpen_ball.measurableSet)]
    apply integral_mono ((integrable_indicator_iff isOpen_ball.measurableSet).mpr (hIntBall t r)) (hInt t ht)
    intro x
    by_cases hx : x ∈ ball (0 : Space3) r
    · rw [indicator_of_mem hx]
      change E (t,x) ≤ χ (t,x) * E (t,x)
      rw [hχone t ht x hx,one_mul]
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (hχn t x) (hEn t ht x)
  have hOuter : (∫ x, χ (0,x) * E (0,x)) ≤ ∫ x in ball (0 : Space3) R, E (0,x) := by
    rw [← integral_indicator (isOpen_ball.measurableSet)]
    apply integral_mono (hInt 0 ⟨le_rfl,hT⟩)
      ((integrable_indicator_iff isOpen_ball.measurableSet).mpr (hIntBall 0 R))
    intro x
    by_cases hx : x ∈ ball (0 : Space3) R
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (hEn 0 ⟨le_rfl,hT⟩ x) (hχ₁ 0 x)
    · rw [indicator_of_notMem hx]
      change χ (0,x) * E (0,x) ≤ 0
      rw [hχzero 0 x,zero_mul]
      have hR : 0 < R := (hr.trans hSpace).trans_le (sub_le_self _ (mul_nonneg hv hT))
      simpa only [rad,mul_zero,sub_zero,abs_of_pos hR] using
        le_of_not_gt (fun hh => hx (mem_ball_zero_iff.mpr hh))
  rw [sub_zero] at hp
  exact hInner.trans (hp.trans
    (mul_le_mul_of_nonneg_right hOuter (Real.exp_nonneg _)))

/-- Time reversal changes the sign of the flux and keeps the ball energy. -/
theorem waveEnergy_signedBall_le {E : Function4} {F : Axis → Function4}
    {τ T R r v C σ : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hv : 0 ≤ v)
    (hSpace : r < R - v*T) (hσ : σ = 1 ∨ σ = -1)
    (hE : ContDiff ℝ 1 E) (hF : ∀ k, ContDiff ℝ 1 (F k))
    (hEn : ∀ p, 0 ≤ E p)
    (hbulk : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Space3) R,
      |d4 E 0 (σ*s+τ,x) + ∑ k, d4 (F k) k.succ (σ*s+τ,x)| ≤ C * E (σ*s+τ,x))
    (hflux : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall (0 : Space3) R, ∀ n : Space3,
      |∑ k, ⟪n, axis k⟫_ℝ * F k (σ*s+τ,x)| ≤ v * ‖n‖ * E (σ*s+τ,x)) :
    ∀ s ∈ Icc (0 : ℝ) T, (∫ x in ball (0 : Space3) r, E (σ*s+τ,x)) ≤
      (∫ x in ball (0 : Space3) R, E (τ,x)) * Real.exp (C*s) := by
  let A : Four →L[ℝ] Four :=
    (σ • ContinuousLinearMap.fst ℝ ℝ Space3).prod (ContinuousLinearMap.snd ℝ ℝ Space3)
  let P (q : Four) : Four := A q + (τ,0)
  have hP (q : Four) : P q = (σ*q.1+τ,q.2) := by simp [P,A]
  let e := E ∘ P
  let f (k : Axis) (q : Four) := σ * F k (P q)
  have hPc : ContDiff ℝ 1 P := A.contDiff.add contDiff_const
  have hPD (q : Four) : HasFDerivAt P A q := A.hasFDerivAt.add_const (τ,0)
  have he := hE.comp hPc
  have hf (k : Axis) : ContDiff ℝ 1 (f k) := contDiff_const.mul ((hF k).comp hPc)
  have heD (q : Four) : d4 e 0 q = σ * d4 E 0 (P q) := by
    have h := ((hE.differentiable one_ne_zero (P q)).hasFDerivAt.comp q (hPD q)).fderiv
    change fderiv ℝ (E ∘ P) q (unit4 0) = _
    rw [h, ContinuousLinearMap.comp_apply, show A (unit4 0) = σ • unit4 0 by simp [A,unit4], map_smul]
    rfl
  have hfD (k : Axis) (q : Four) : d4 (f k) k.succ q = σ * d4 (F k) k.succ (P q) := by
    have hc := ((hF k).differentiable one_ne_zero (P q)).hasFDerivAt.comp q (hPD q)
    change fderiv ℝ (f k) q (unit4 k.succ) = _
    rw [show f k = fun q => σ * (F k ∘ P) q from rfl, (hc.const_mul σ).fderiv,
      _root_.smul_apply, ContinuousLinearMap.comp_apply,
      show A (unit4 k.succ) = unit4 k.succ by simp [A,unit4]]
    rfl
  have hsign (a : ℝ) : σ * a ≤ |a| := by
    rcases hσ with h | h
    · simpa only [h,one_mul] using le_abs_self a
    · simpa only [h,neg_one_mul] using neg_le_abs a
  have hmem {s : ℝ} (hs : s ∈ Ico (0 : ℝ) T) {x : Space3} (hx : x ∈ ball 0 (R-v*s)) :
      x ∈ closedBall 0 R :=
    ball_subset_closedBall ((ball_subset_ball (sub_le_self _ (mul_nonneg hv hs.1))) hx)
  have h := waveEnergy_ball_le hT hr hv hSpace he hf (fun _ _ _ => hEn _) (fun s hs x hx => by
    have hDx (k : Axis) : partialD (fun y => f k (s,y)) k x = d4 (f k) k.succ (s,x) :=
      (ADM.d4_space ((hf k).differentiable one_ne_zero (s,x)) k).symm
    simp only [hDx,heD,hfD,← Finset.mul_sum,← mul_add,e,Function.comp_apply,hP]
    exact (hsign _).trans (hbulk s (Ico_subset_Icc_self hs) x (hmem hs hx))) (fun s hs x hx => by
    have hSum : (∑ k, ⟪x, axis k⟫_ℝ * f k (s,x)) =
        σ * ∑ k, ⟪x, axis k⟫_ℝ * F k (σ*s+τ,x) := by
      simp only [f,hP,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hSum,← mul_neg]
    simp only [Function.comp_apply,hP]
    refine (hsign _).trans ?_
    rw [abs_neg]
    exact hflux s (Ico_subset_Icc_self hs) x (hmem hs hx) x)
  simpa only [e,Function.comp_apply,hP,mul_zero,zero_add] using h

/-- The signed ADM energy on a smaller exterior ball is bounded by the
larger entrance-ball energy. The differential bound is supplied with a
constant independent of the ball. -/
theorem admWaveEnergy_signedBall_le {ι : Type*} [Fintype ι]
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {u : ι → Function4}
    {O : Set Four} (hO : IsOpen O) (hh : ∀ p ∈ O, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O)
    (hN : ContDiffOn ℝ 1 N O) (hV : ∀ j, ContDiffOn ℝ 1 (fun p => V p j) O)
    (hNp : ∀ p ∈ O, 0 < N p) (hu : ∀ i, ContDiffOn ℝ 2 (u i) O)
    {τ T R r v σ C : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hv : 0 < v)
    (hSpace : r < R-v*T) (hσ : σ = 1 ∨ σ = -1) :
    let K : Set Four := Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ×ˢ closedBall 0 R
    K ⊆ O →
    (∀ p ∈ K, ∀ w : Space3, (fun j => w j) ∈ admVelocities (h p) (N p) (V p) → ‖w‖ ≤ v) →
    let U (p : Four) (i : ι) := admScalarWaveState N V (u i) p
    let E (p : Four) := admWaveSystemEnergy (h p) (U p)
    let F (k : Axis) (p : Four) := admWaveSystemFlux (h p) (N p) (V p) (U p) k
    (∀ p ∈ K, |d4 E 0 p + ∑ k, d4 (F k) k.succ p| ≤ C * E p) →
    ∀ s ∈ Icc (0 : ℝ) T, (∫ x in ball (0 : Space3) r, E (σ*s+τ,x)) ≤
      (∫ x in ball (0 : Space3) R, E (τ,x)) * Real.exp (C*s) := by
  intro K hKO hSpeed U e f hBulk
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hZ (i : ι) : ContDiffOn ℝ 1 (fun p => U p i) O :=
    state_contDiffOn_one hO hN hV (fun p hp => (hNp p hp).ne') (hu i)
  obtain ⟨he,hf⟩ := admWaveSystem_energy_flux_smooth (U := U) hB hN hV hZ
  obtain ⟨χ,hχ,_,hχO,hχRange,hχOne⟩ := exists_admNeighborhoodCutoff hO hK hKO
  let E (p : Four) := χ p * e p
  let F (k : Axis) (p : Four) := χ p * f k p
  have hEg (p : Four) (hp : p ∈ K) : E =ᶠ[𝓝 p] e := (hχOne p hp).mono fun q hq => by simp [E,hq]
  have hFg (p : Four) (hp : p ∈ K) (k : Axis) : F k =ᶠ[𝓝 p] f k :=
    (hχOne p hp).mono fun q hq => by simp [F,hq]
  have hE := contDiff_cutoff_mul hO (hχ.of_le (by simp)) hχO he
  have hF (k : Axis) := contDiff_cutoff_mul hO (hχ.of_le (by simp)) hχO (hf k)
  have hEn (p : Four) : 0 ≤ E p := by
    by_cases hp : p ∈ O
    · exact mul_nonneg (hχRange (mem_range_self p)).1 (admWaveSystemEnergy_nonneg (hh p hp) _)
    · have hzero := image_eq_zero_of_notMem_tsupport (show p ∉ tsupport χ from fun hp' => hp (hχO hp'))
      simp [E,hzero]
  have hQ (p : Four) (hp : p ∈ K) :
      |d4 E 0 p + ∑ k, d4 (F k) k.succ p| ≤ C * E p := by
    rw [(hEg p hp).eq_of_nhds,(d4_eventuallyEq_of_germ (hEg p hp) 0).eq_of_nhds]
    simp_rw [(d4_eventuallyEq_of_germ (hFg p hp _) _).eq_of_nhds]
    exact hBulk p hp
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (x : Space3)
      (hx : x ∈ closedBall (0 : Space3) R) : (σ*s+τ,x) ∈ K := by
    refine ⟨?_,hx⟩
    rcases hσ with h | h
    · rw [h,one_mul,one_mul,min_eq_left (by linarith),max_eq_right (by linarith)]
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    · rw [h,neg_one_mul,neg_one_mul,min_eq_right (by linarith),max_eq_left (by linarith)]
      exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hmem₀ (x : Space3) (hx : x ∈ ball (0 : Space3) R) : (τ,x) ∈ K := by
    simpa only [mul_zero,zero_add] using hmem 0 ⟨le_rfl,hT⟩ x (ball_subset_closedBall hx)
  have hEnergy := waveEnergy_signedBall_le hT hr hv.le hSpace hσ hE hF hEn
    (fun s hs x hx => hQ _ (hmem s hs x hx)) (fun s hs x hx n => by
      have hp := hmem s hs x hx
      change |∑ k, ⟪n, axis k⟫_ℝ * F k (σ*s+τ,x)| ≤ v * ‖n‖ * E (σ*s+τ,x)
      rw [(hEg _ hp).eq_of_nhds]
      have hfluxEq (k : Axis) : F k (σ*s+τ,x) = f k (σ*s+τ,x) :=
        (hFg _ hp k).eq_of_nhds
      simp only [hfluxEq]
      exact ADMCompactExtension.abs_admWaveSystemFlux_le_speed (hh _ (hKO hp))
        (hNp _ (hKO hp)).le hv (V _) (hSpeed _ hp) n)
  intro s hs
  have hEnd : (∫ x in ball (0 : Space3) r, e (σ*s+τ,x)) =
      ∫ x in ball (0 : Space3) r, E (σ*s+τ,x) := by
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    have hrR := hSpace.le.trans (sub_le_self _ (mul_nonneg hv.le hT))
    exact ((hEg _ (hmem s hs x (ball_subset_closedBall (ball_subset_ball hrR hx)))).eq_of_nhds).symm
  have hStart : (∫ x in ball (0 : Space3) R, e (τ,x)) =
      ∫ x in ball (0 : Space3) R, E (τ,x) :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun x hx => ((hEg _ (hmem₀ x hx)).eq_of_nhds).symm
  rw [hEnd,hStart]
  exact hEnergy s hs

end QG.Scalar.Geometry.AuxiliaryPrice
