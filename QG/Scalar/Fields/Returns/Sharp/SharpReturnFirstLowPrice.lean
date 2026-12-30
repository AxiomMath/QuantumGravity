import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandLowSpectrum
import QG.Scalar.Fields.Returns.Sharp.SharpLateClockSupport
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The first-kick low-energy tail needs full old late-block support only
on the high-native-energy part of each finite-count approximation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Recognition QG.Spectral QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- The same full inverse-placed late-block support as in the closing
test suffices for the first kick. The low tail uses the original finite
annular particle count on the added tensor displacement. -/
theorem sharpReturn_firstLow_of_lateSourceSupport (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ s : ℝ} (hδ : 0 < δ)
    (hsδ : s < δ) (hsSmall : s < δ^2/2) (hsOne : s ≤ 1)
    {V : Set Space3} (hV : MeasurableSet V)
    (hVband : ∀ k ∈ V, frequency c k ∈ Icc δ 1) {g : Amp} (hg : Amplitude g)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) (hgTT : ∀ᵐ k ∂volume, g k sc = 0)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l atTop) (v : ι → x.H.E)
    (hB : x.D.energy.nonnegative) {q r C d fraction : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hslack : q < 5*r/3) (hC : 0 ≤ C)
    (hd : 0 < d) (hfrac : 0 < fraction)
    (hCompare : ∀ u z, Graph (x.F.energy.power q) u z →
      x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖))
    (hRows : ∀ᶠ i in l, ‖v i‖ = 1 ∧
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        (∀ j, frequency c (k j) ≤ s) ∧ d*(a i)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    (hLate : LateClockSourceSupport B.clock fraction) :
    let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
    let β := Real.exp (-(normAmp g)^2/2)
    Tendsto (fun i => ‖x.D.energy.P (Iic (2*(c.mass*a i)))
      (x.J (S.displacement g (v i) - (β : ℂ) • v i))‖) l (𝓝 0) := by
  let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
  let β := Real.exp (-(normAmp g)^2/2)
  let ξ (i : ι) := S.displacement g (v i) - (β : ℂ) • v i
  change Tendsto (fun i => ‖x.D.energy.P (Iic (2*(c.mass*a i))) (x.J (ξ i))‖) l (𝓝 0)
  apply sharpReturn_true_lowSpectrum_of_enclosure hAssigned A E hδ ha (fun i => x.J (ξ i))
    hB hq hr hslack hC hd hCompare
  intro ε hε
  obtain ⟨N,hN⟩ := sharpReturn_bandCount_enclosure c S hV hsδ hsSmall hsOne hVband hg hgV hgTT hε
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hEnergy : Tendsto (fun i => (a i)^(5/3 : ℝ)) l atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (5/3:ℝ))).comp ha
  have hCap : ∀ᶠ i in l, 1 < fraction * (d*(a i)^(5/3 : ℝ)/c.mass) := by
    filter_upwards [hEnergy.eventually_gt_atTop (c.mass/(fraction*d))] with i hi
    rw [show fraction * (d*(a i)^(5/3 : ℝ)/c.mass) =
      ((a i)^(5/3 : ℝ)*(fraction*d))/c.mass by ring]
    exact (lt_div_iff₀ hm).mpr (by simpa only [one_mul] using
      (div_lt_iff₀ (mul_pos hfrac hd)).mp hi)
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [hRows,hCap] with i hi hgap
  let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (N:ℝ)) (S.displacement g (v i))
  obtain ⟨hError,hNorm,hSupport⟩ := hN (d := d*(a i)^(5/3 : ℝ)) hi.1 hi.2
  have he : ‖x.J (ξ i) - x.J y‖ = ‖ξ i - y‖ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
  have hFix := (sharpSpectator_binding_fixed A hδ
    (v := y) (fun n => (hSupport n).mono fun _ h σ hn => (h σ hn).1)).1
  have hZero : ∀ j, D.Q j y = 0 := by
    apply sharp_late_zero_of_source_support hfrac hgap hLate hFix
    intro n
    filter_upwards [hSupport n] with k h σ hn
    have he := freeTotal_div_mass c k
    change (freeTotal c.hbar k).1 / c.mass = Body.energy c k at he
    rw [← he]
    exact ⟨(div_le_div_iff_of_pos_right hm).mpr (h σ hn).2.2.1, (h σ hn).2.1⟩
  exact ⟨y,hNorm,he.trans_le hError.le,hZero,fun n =>
    (hSupport n).mono fun _ h σ hn => ⟨(h σ hn).1,(h σ hn).2.1,(h σ hn).2.2.1⟩⟩

/-- The shrinking normalized incident rows and the soft tensor label
supply the annulus for the first kick at every fixed physical dilation. -/
theorem sharpReturn_firstLow_of_normalizedRows (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) (S : Sectors x.H) (shear : Shear c) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S basis) {z : Label}
    (hAnn : Annular (amplitude c.hbar z)) (hTensor : TensorOnly (amplitude c.hbar z))
    (hSoft : ∀ k, 1/c.length ≤ ‖k‖ → amplitude c.hbar z k = 0)
    {scale strength : ℝ} (hScale : 1 ≤ scale)
    (v : ℕ → x.H.E) (hB : x.D.energy.nonnegative) {r C d fraction : ℝ}
    (hr : 0 ≤ r) (hslack : 1 < 5*r/3) (hC : 0 ≤ C) (hd : 0 < d) (hfrac : 0 < fraction)
    (hCompare : ∀ u z, Graph (x.F.energy.power 1) u z →
      x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖))
    (hNorm : ∀ᶠ i in atTop, ‖v i‖ = 1)
    (hRows : ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        (∀ j, frequency c (k j) ≤ 2*a^(-1/4 : ℝ)) ∧
        d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    (hLate : LateClockSourceSupport B.clock fraction) :
    let g := (scale*strength) • dilate scale (amplitude c.hbar z)
    let β := Real.exp (-(normAmp g)^2/2)
    Tendsto (fun i : ℕ => ‖x.D.energy.P (Iic (2*(c.mass*(i:ℝ)^4)))
      (x.J (S.displacement g (v i) - (β : ℂ) • v i))‖) atTop (𝓝 0) := by
  let g := (scale*strength) • dilate scale (amplitude c.hbar z)
  let a (i : ℕ) : ℝ := (i:ℝ)^4
  have hScalePos : 0 < scale := zero_lt_one.trans_le hScale
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨lo,hi,hlo,_,hAnnSupport⟩ := hAnn.2.2
  let δ := c.length*lo/scale
  have hδ : 0 < δ := div_pos (mul_pos hLength hlo) hScalePos
  let s := min (δ/2) (min (δ^2/4) 1)
  have hs : 0 < s := lt_min (half_pos hδ) (lt_min (by positivity) one_pos)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsSmall : s < δ^2/2 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by
    nlinarith [sq_pos_of_pos hδ]))
  have hsOne : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let V : Set Space3 := {k | frequency c k ∈ Icc δ 1}
  have hV : MeasurableSet V :=
    measurableSet_Icc.preimage (continuous_const.mul continuous_norm).measurable
  have hg := line_valid (dilate_valid hScalePos hAnn.1) (scale*strength)
  have hScaleNorm (k : Space3) : ‖scale • k‖ = scale*‖k‖ := by
    rw [norm_smul,Real.norm_of_nonneg hScalePos.le]
  have hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0 := by
    apply ae_of_all
    intro k hk
    have hb : amplitude c.hbar z (scale • k) = 0 := by
      by_contra hne
      have hLower : lo ≤ ‖scale • k‖ := by
        by_contra hlo'
        exact hne (hAnnSupport _ fun h => hlo' h.1)
      have hUpper : ‖scale • k‖ < 1/c.length := lt_of_not_ge (fun h => hne (hSoft _ h))
      rw [hScaleNorm] at hLower hUpper
      apply hk
      change δ ≤ c.length*‖k‖ ∧ c.length*‖k‖ ≤ 1
      constructor
      · exact (div_le_iff₀ hScalePos).mpr (by
          rw [show c.length*‖k‖*scale = c.length*(scale*‖k‖) by ring]
          exact mul_le_mul_of_nonneg_left hLower hLength.le)
      · have h := (lt_div_iff₀ hLength).mp
          ((le_mul_of_one_le_left (norm_nonneg k) hScale).trans_lt hUpper)
        exact (by simpa only [mul_comm] using h.le)
    funext i
    simp [g,dilate,congrFun hb i]
  have hgTT : ∀ᵐ k ∂volume, g k sc = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      hScalePos.ne').ae hTensor] with k hk
    simp [g,dilate,hk]
  have ha : Tendsto a atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hShrink : Tendsto (fun i => 2*(a i)^(-1/4 : ℝ)) atTop (𝓝 0) := by
    have hpow := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp ha).const_mul (2:ℝ)
    simpa only [Function.comp_apply,mul_zero,neg_div] using hpow
  have hBound : ∀ᶠ i in atTop, ‖v i‖ = 1 ∧
      ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (v i) k σ ≠ 0 →
        (∀ j, frequency c (k j) ≤ s) ∧ d*(a i)^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
    filter_upwards [hNorm,hRows,hShrink.eventually_lt_const hs] with i hi row hsi
    exact ⟨hi,fun n => (row n).mono fun _ h σ hn =>
      ⟨fun j => ((h σ hn).1 j).trans hsi.le,(h σ hn).2⟩⟩
  have hS : (⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩ : Sectors x.H) = S := by
    unfold Realized.F
    rw [hx]
    cases S
    rfl
  have h := sharpReturn_firstLow_of_lateSourceSupport hAssigned A E hδ hsδ hsSmall hsOne
    hV (fun _ hk => hk) hg hgV hgTT ha v hB zero_le_one hr hslack hC hd hfrac
    hCompare hBound hLate
  dsimp only at h ⊢
  rw [hS] at h
  exact h

end QG.Scalar.Fields
