import QG.Scalar.Measurements.NullFaces.Charts.FaceRimRadialGauge
import QG.Scalar.Geometry.Flow.ParameterIntegral

/-! Transverse parameter derivatives of the literal rim-anchored gauge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Laboratory

open private continuousOn_unitIntegral_compact from QG.Scalar.Geometry.Flow.ParameterIntegral
open private faceRim_hasDerivAt_primitive faceRim_abs_integral_le faceRim_abs_weighted_integral_le
  from QG.Scalar.Measurements.NullFaces.Charts.FaceRimRadialGauge
open private abs_add_le_of_bounds abs_sub_le_of_bounds abs_mul_le_of_bounds
  from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet

set_option autoImplicit false

/-- Two transverse derivatives on a compact parameter interval and on
every compact punctured radial band up to the fixed rim. -/
structure FaceRimTransverseJet (uL uR R : ℝ) (f f₁ f₂ : ℝ → ℝ → ℝ) : Prop where
  valueContinuous : ContinuousOn (Function.uncurry f) (Icc uL uR ×ˢ Ioc 0 R)
  firstContinuous : ContinuousOn (Function.uncurry f₁) (Icc uL uR ×ˢ Ioc 0 R)
  secondContinuous : ContinuousOn (Function.uncurry f₂) (Icc uL uR ×ˢ Ioc 0 R)
  first : ∀ u ∈ Ioo uL uR, ∀ t ∈ Ioc 0 R, HasDerivAt (fun v => f v t) (f₁ u t) u
  second : ∀ u ∈ Ioo uL uR, ∀ t ∈ Ioc 0 R, HasDerivAt (fun v => f₁ v t) (f₂ u t) u

private theorem faceRim_parametric_integral_continuous {W : Set ℝ} {R : ℝ}
    (hW : IsCompact W) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (W ×ˢ Ioc 0 R)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ t in R..p.2, f p.1 t) (W ×ˢ Ioc 0 R) := by
  rintro ⟨u,r⟩ hp
  let K := W ×ˢ Icc (r/2) R
  have hr : 0 < r := hp.2.1
  have hR : r ≤ R := hp.2.2
  let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.1, R + (q.1.2 - R) * q.2)
  have hg : Continuous g := continuous_fst.fst.prodMk
    (continuous_const.add ((continuous_fst.snd.sub continuous_const).mul continuous_snd))
  have hmaps : MapsTo g (K ×ˢ Icc (0 : ℝ) 1) (W ×ˢ Ioc 0 R) := by
    rintro ⟨⟨v,s⟩,t⟩ ⟨⟨hv,hs⟩,ht⟩
    have hs₀ : 0 < s := (half_pos hr).trans_le hs.1
    have hval : R + (s-R) * t ∈ uIcc R s := by
      rw [show R + (s-R)*t = (1-t)*R+t*s by ring]
      exact convex_uIcc R s left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
    rw [uIcc_comm, uIcc_of_le hs.2] at hval
    exact ⟨hv, hs₀.trans_le hval.1, hval.2⟩
  have hCont := continuousOn_unitIntegral_compact (hW.prod (isCompact_Icc (a := r/2) (b := R)))
    (hf.comp hg.continuousOn hmaps)
  have hMain : ContinuousOn (fun p : ℝ × ℝ => ∫ t in R..p.2, f p.1 t) K := by
    apply ((continuous_snd.sub continuous_const).continuousOn.mul hCont).congr
    intro p _
    have he := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (fun t => f p.1 t) (p.2 - R) R
    change (∫ t in R..p.2, f p.1 t) =
      (p.2 - R) * ∫ t in (0 : ℝ)..1, f p.1 (R + (p.2 - R)*t)
    simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using he.symm
  have hNear : K ∈ 𝓝[W ×ˢ Ioc 0 R] (u,r) := by
    have hPos : r/2 < r := by linarith
    have hMem : (u,r) ∈ (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ioi (r/2) := hPos
    have hOpen := (isOpen_Ioi.preimage continuous_snd).mem_nhds hMem
    filter_upwards [nhdsWithin_le_nhds hOpen, self_mem_nhdsWithin] with p hP hp'
    exact ⟨hp'.1, hP.le, hp'.2.2⟩
  exact (hMain (u,r) ⟨hp.1, by linarith, hR⟩).mono_of_mem_nhdsWithin hNear

private theorem faceRim_parametric_integral_derivative {f f₁ : ℝ → ℝ → ℝ}
    {uL uR R u r : ℝ} (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioc 0 R)
    (hf : ContinuousOn (Function.uncurry f) (Icc uL uR ×ˢ Ioc 0 R))
    (hF : ContinuousOn (Function.uncurry f₁) (Icc uL uR ×ˢ Ioc 0 R))
    (hd : ∀ v ∈ Ioo uL uR, ∀ t ∈ Ioc 0 R, HasDerivAt (fun s => f s t) (f₁ v t) v) :
    HasDerivAt (fun v => ∫ t in R..r, f v t) (∫ t in R..r, f₁ u t) u := by
  have hsub : uIcc R r ⊆ Ioc 0 R := by
    rw [uIcc_comm, uIcc_of_le hr.2]
    exact fun _ ht => ⟨hr.1.trans_le ht.1, ht.2⟩
  have hfInt (v : ℝ) (hv : v ∈ Icc uL uR) : IntervalIntegrable (f v) volume R r :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hv, hsub ht⟩)).intervalIntegrable
  have hFInt : IntervalIntegrable (f₁ u) volume R r :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨Ioo_subset_Icc_self hu, hsub ht⟩)).intervalIntegrable
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_uIcc :
      IsCompact (Icc uL uR ×ˢ uIcc R r)).bddAbove_image
      (hF.mono (prod_mono Subset.rfl hsub)).norm
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := f₁) (bound := fun _ => M) (s := Ioo uL uR)
    (Ioo_mem_nhds hu.1 hu.2)
    (by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      simpa only [uIoc_of_ge hr.2] using
        (hfInt v (Ioo_subset_Icc_self hv)).symm.aestronglyMeasurable)
    (hfInt u (Ioo_subset_Icc_self hu))
    (by simpa only [uIoc_of_ge hr.2] using hFInt.symm.aestronglyMeasurable)
    (Eventually.of_forall fun t ht v hv => hM ⟨(v,t),⟨Ioo_subset_Icc_self hv,uIoc_subset_uIcc ht⟩,rfl⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht v hv => hd v hv t (hsub (uIoc_subset_uIcc ht)))).2

namespace FaceRimTransverseJet

variable {uL uR R : ℝ} {f f₁ f₂ g g₁ g₂ : ℝ → ℝ → ℝ}

/-- Fixed-anchor integration preserves two transverse derivatives. The
domination is local to the actual compact punctured integration band. -/
theorem integral (hf : FaceRimTransverseJet uL uR R f f₁ f₂) :
    FaceRimTransverseJet uL uR R
      (fun u r => ∫ t in R..r, f u t)
      (fun u r => ∫ t in R..r, f₁ u t)
      (fun u r => ∫ t in R..r, f₂ u t) :=
  ⟨faceRim_parametric_integral_continuous isCompact_Icc hf.valueContinuous,
    faceRim_parametric_integral_continuous isCompact_Icc hf.firstContinuous,
    faceRim_parametric_integral_continuous isCompact_Icc hf.secondContinuous,
    fun _ hu _ hr => faceRim_parametric_integral_derivative hu hr hf.valueContinuous hf.firstContinuous hf.first,
    fun _ hu _ hr => faceRim_parametric_integral_derivative hu hr hf.firstContinuous hf.secondContinuous hf.second⟩

theorem sub (hf : FaceRimTransverseJet uL uR R f f₁ f₂) (hg : FaceRimTransverseJet uL uR R g g₁ g₂) :
    FaceRimTransverseJet uL uR R (fun u r => f u r - g u r)
      (fun u r => f₁ u r - g₁ u r) (fun u r => f₂ u r - g₂ u r) :=
  ⟨hf.valueContinuous.sub hg.valueContinuous, hf.firstContinuous.sub hg.firstContinuous,
    hf.secondContinuous.sub hg.secondContinuous,
    fun u hu r hr => (hf.first u hu r hr).sub (hg.first u hu r hr),
    fun u hu r hr => (hf.second u hu r hr).sub (hg.second u hu r hr)⟩

theorem mul (hf : FaceRimTransverseJet uL uR R f f₁ f₂) (hg : FaceRimTransverseJet uL uR R g g₁ g₂) :
    FaceRimTransverseJet uL uR R (fun u r => f u r * g u r)
      (fun u r => f₁ u r * g u r + f u r * g₁ u r)
      (fun u r => f₂ u r * g u r + 2 * (f₁ u r * g₁ u r) + f u r * g₂ u r) := by
  refine ⟨hf.valueContinuous.mul hg.valueContinuous,
    (hf.firstContinuous.mul hg.valueContinuous).add (hf.valueContinuous.mul hg.firstContinuous),
    ((hf.secondContinuous.mul hg.valueContinuous).add
      (continuousOn_const.mul (hf.firstContinuous.mul hg.firstContinuous))).add
      (hf.valueContinuous.mul hg.secondContinuous), ?_, ?_⟩
  · intro u hu r hr
    exact (hf.first u hu r hr).mul (hg.first u hu r hr)
  · intro u hu r hr
    convert ((hf.second u hu r hr).mul (hg.first u hu r hr)).add
      ((hf.first u hu r hr).mul (hg.second u hu r hr)) using 1
    ring

theorem radialScale {c : ℝ → ℝ} (hc : ContinuousOn c (Ioc 0 R))
    (hf : FaceRimTransverseJet uL uR R f f₁ f₂) :
    FaceRimTransverseJet uL uR R (fun u r => c r * f u r)
      (fun u r => c r * f₁ u r) (fun u r => c r * f₂ u r) := by
  have hc' := hc.comp continuousOn_snd (fun (_ : ℝ × ℝ) h => h.2 : MapsTo Prod.snd (Icc uL uR ×ˢ Ioc 0 R) (Ioc 0 R))
  exact ⟨hc'.mul hf.valueContinuous, hc'.mul hf.firstContinuous, hc'.mul hf.secondContinuous,
    fun u hu r hr => (hf.first u hu r hr).const_mul (c r),
    fun u hu r hr => (hf.second u hu r hr).const_mul (c r)⟩

theorem inverse (hf : FaceRimTransverseJet uL uR R f f₁ f₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, f u r ≠ 0) :
    FaceRimTransverseJet uL uR R (fun u r => (f u r)⁻¹)
      (fun u r => -(f₁ u r) / (f u r)^2)
      (fun u r => 2 * (f₁ u r)^2 / (f u r)^3 - f₂ u r / (f u r)^2) := by
  have hn' (q : ℝ × ℝ) (hq : q ∈ Icc uL uR ×ˢ Ioc 0 R) : Function.uncurry f q ≠ 0 :=
    hn q.1 hq.1 q.2 hq.2
  have hp (n : ℕ) : ∀ q ∈ Icc uL uR ×ˢ Ioc 0 R, (Function.uncurry f q)^n ≠ 0 :=
    fun q hq => pow_ne_zero _ (hn' q hq)
  refine ⟨hf.valueContinuous.inv₀ hn',
    hf.firstContinuous.neg.div (hf.valueContinuous.pow 2) (hp 2),
    ((continuousOn_const.mul (hf.firstContinuous.pow 2)).div (hf.valueContinuous.pow 3)
      (hp 3)).sub (hf.secondContinuous.div (hf.valueContinuous.pow 2) (hp 2)), ?_, ?_⟩
  · intro u hu r hr
    exact (hf.first u hu r hr).inv (hn u (Ioo_subset_Icc_self hu) r hr)
  · intro u hu r hr
    have hne := hn u (Ioo_subset_Icc_self hu) r hr
    convert ((hf.second u hu r hr).neg).div ((hf.first u hu r hr).pow 2) (pow_ne_zero 2 hne) using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    field_simp [hne]
    ring

end FaceRimTransverseJet

/-- The first transverse derivative of the actual (rr) forcing. -/
def faceRimAlphaForcingFirst (k k₁ h h₁ : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  (1/2) * (h₁ u r * (k u r)⁻¹ + h u r * (-k₁ u r / (k u r)^2))

/-- The second transverse derivative of the actual (rr) forcing. -/
def faceRimAlphaForcingSecond (k k₁ k₂ h h₁ h₂ : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  (1/2) * (h₂ u r * (k u r)⁻¹ + 2 * (h₁ u r * (-k₁ u r / (k u r)^2)) +
    h u r * (2 * (k₁ u r)^2 / (k u r)^3 - k₂ u r / (k u r)^2))

/-- Quotient and product rules applied to (p=h_{rr}/(2k)). -/
theorem faceRimAlphaSource_transverse {uL uR R : ℝ} {k k₁ k₂ h h₁ h₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0) :
    FaceRimTransverseJet uL uR R (fun u => faceRimAlphaSource (k u) (h u))
      (faceRimAlphaForcingFirst k k₁ h h₁) (faceRimAlphaForcingSecond k k₁ k₂ h h₁ h₂) := by
  convert (hh.mul (hk.inverse hn)).radialScale (c := fun _ => 1/2) continuousOn_const using 1
  · funext u r
    simp only [faceRimAlphaSource, div_eq_mul_inv, mul_inv]
    ring
  · rfl
  · rfl

/-- The literal transverse displacement has the anchored integrals of the
differentiated (rr) forcing as its first and second transverse derivatives. -/
theorem faceRimAlpha_transverse {uL uR R : ℝ} {k k₁ k₂ h h₁ h₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0) :
    FaceRimTransverseJet uL uR R (fun u => faceRimAlpha R (k u) (h u))
      (fun u r => ∫ t in R..r, faceRimAlphaForcingFirst k k₁ h h₁ u t)
      (fun u r => ∫ t in R..r, faceRimAlphaForcingSecond k k₁ k₂ h h₁ h₂ u t) :=
  (faceRimAlphaSource_transverse hk hh hn).integral

/-- The first transverse derivative of `kα − h_{rA}`, with the
transverse derivative of `α` supplied by its anchored integral. -/
def faceRimAngularForcingFirst (R : ℝ) (k k₁ h h₁ m₁ : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  k₁ u r * faceRimAlpha R (k u) (h u) r +
    k u r * (∫ t in R..r, faceRimAlphaForcingFirst k k₁ h h₁ u t) - m₁ u r

/-- The second transverse derivative of the same unscaled angular forcing. -/
def faceRimAngularForcingSecond (R : ℝ)
    (k k₁ k₂ h h₁ h₂ m₂ : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  k₂ u r * faceRimAlpha R (k u) (h u) r +
    2 * (k₁ u r * (∫ t in R..r, faceRimAlphaForcingFirst k k₁ h h₁ u t)) +
    k u r * (∫ t in R..r, faceRimAlphaForcingSecond k k₁ k₂ h h₁ h₂ u t) - m₂ u r

/-- Product rule for `f = kα − h_{rA}`, using the anchored
derivatives of `α`. -/
theorem faceRimAngularSource_transverse {uL uR R : ℝ}
    {k k₁ k₂ h h₁ h₂ m m₁ m₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hm : FaceRimTransverseJet uL uR R m m₁ m₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0) :
    FaceRimTransverseJet uL uR R (fun u => faceRimAngularSource R (k u) (h u) (m u))
      (faceRimAngularForcingFirst R k k₁ h h₁ m₁)
      (faceRimAngularForcingSecond R k k₁ k₂ h h₁ h₂ m₂) :=
  (hk.mul (faceRimAlpha_transverse hk hh hn)).sub hm

private theorem faceRim_weighted_forcing_transverse {uL uR R : ℝ} {f f₁ f₂ : ℝ → ℝ → ℝ}
    (hf : FaceRimTransverseJet uL uR R f f₁ f₂) :
    FaceRimTransverseJet uL uR R (fun u r => f u r / r^2)
      (fun u r => f₁ u r / r^2) (fun u r => f₂ u r / r^2) := by
  have hc : ContinuousOn (fun r : ℝ => (r^2)⁻¹) (Ioc 0 R) :=
    (continuousOn_id.pow 2).inv₀ (fun _ ht => pow_ne_zero 2 ht.1.ne')
  simpa only [div_eq_mul_inv, mul_comm] using hf.radialScale hc

/-- The literal angular displacement has the differentiated angular
forcing integrated against the same (t^{-2}) weight. -/
theorem faceRimAngular_transverse {uL uR R : ℝ}
    {k k₁ k₂ h h₁ h₂ m m₁ m₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hm : FaceRimTransverseJet uL uR R m m₁ m₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0) :
    FaceRimTransverseJet uL uR R (fun u => faceRimAngular R (k u) (h u) (m u))
      (fun u r => ∫ t in R..r, faceRimAngularForcingFirst R k k₁ h h₁ m₁ u t / t^2)
      (fun u r => ∫ t in R..r, faceRimAngularForcingSecond R k k₁ k₂ h h₁ h₂ m₂ u t / t^2) :=
  (faceRim_weighted_forcing_transverse (faceRimAngularSource_transverse hk hh hm hn)).integral

/-- The algebraic trace reset passes its two transverse derivatives to the
same normalized trace and to the differentiated angular integrals. -/
theorem faceRimRadial_transverse {uL uR R a : ℝ}
    {k k₁ k₂ h h₁ h₂ m m₁ m₂ τ τ₁ τ₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hm : FaceRimTransverseJet uL uR R m m₁ m₂) (hτ : FaceRimTransverseJet uL uR R τ τ₁ τ₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0) :
    FaceRimTransverseJet uL uR R (fun u => faceRimRadial a R (k u) (h u) (m u) (τ u))
      (fun u r => (a/2) * (r * ∫ t in R..r, faceRimAngularForcingFirst R k k₁ h h₁ m₁ u t / t^2) -
        r * τ₁ u r / 4)
      (fun u r => (a/2) * (r * ∫ t in R..r, faceRimAngularForcingSecond R k k₁ k₂ h h₁ h₂ m₂ u t / t^2) -
        r * τ₂ u r / 4) := by
  have hY := (faceRimAngular_transverse hk hh hm hn).radialScale (c := id) continuousOn_id
  have hYS := hY.radialScale (c := fun _ => a/2) continuousOn_const
  have hτS := (hτ.radialScale (c := id) continuousOn_id).radialScale (c := fun _ => 1/4) continuousOn_const
  convert hYS.sub hτS using 1 <;>
    funext u r <;> simp only [faceRimRadial, id_eq] <;> ring

private theorem faceRim_parametric_slice {f : ℝ → ℝ → ℝ} {uL uR R u : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc uL uR ×ˢ Ioc 0 R))
    (hu : u ∈ Icc uL uR) : ContinuousOn (f u) (Ioc 0 R) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hu,ht⟩)

/-- Both orders of the mixed derivative for an unweighted anchored
primitive are the first transverse derivative of the integrand. -/
theorem faceRimAnchoredTransverse_mixed {uL uR R u r : ℝ} {f f₁ f₂ : ℝ → ℝ → ℝ}
    (hf : FaceRimTransverseJet uL uR R f f₁ f₂)
    (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioo 0 R) :
    let A := fun v s => ∫ t in R..s, f v t
    HasDerivAt (fun s => deriv (fun v => A v s) u) (f₁ u r) r ∧
      HasDerivAt (fun v => deriv (A v) r) (f₁ u r) u := by
  intro A
  have hRad (v : ℝ) (hv : v ∈ Ioo uL uR) :=
    faceRim_hasDerivAt_primitive (faceRim_parametric_slice hf.valueContinuous (Ioo_subset_Icc_self hv)) hr
  constructor
  · apply (faceRim_hasDerivAt_primitive
      (faceRim_parametric_slice hf.firstContinuous (Ioo_subset_Icc_self hu)) hr).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact (hf.integral.first u hu s ⟨hs.1, hs.2.le⟩).deriv
  · apply (hf.first u hu r ⟨hr.1, hr.2.le⟩).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (hRad v hv).deriv

/-- Both orders of the mixed derivative for the frame-sized angular
component (r y). The value is an anchored integral plus the boundary
forcing `f₁(u,r)/r`. -/
theorem faceRimWeightedTransverse_mixed {uL uR R u r : ℝ} {f f₁ f₂ : ℝ → ℝ → ℝ}
    (hf : FaceRimTransverseJet uL uR R f f₁ f₂)
    (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioo 0 R) :
    let Y := fun v s => s * ∫ t in R..s, f v t / t^2
    let M := (∫ t in R..r, f₁ u t / t^2) + f₁ u r/r
    HasDerivAt (fun s => deriv (fun v => Y v s) u) M r ∧
      HasDerivAt (fun v => deriv (Y v) r) M u := by
  intro Y M
  let q := faceRim_weighted_forcing_transverse hf
  have hAlg (a b : ℝ) : 1 * a + r * (b/r^2) = a + b/r := by
    rw [one_mul]
    field_simp [hr.1.ne']
  constructor
  · have hI := (faceRimAnchoredTransverse_mixed q hu hr).1
    have hJ : HasDerivAt (fun s => s * deriv (fun v => ∫ t in R..s, f v t / t^2) u) M r := by
      have hD : deriv (fun v => ∫ t in R..r, f v t / t^2) u = ∫ t in R..r, f₁ u t / t^2 :=
        (q.integral.first u hu r ⟨hr.1, hr.2.le⟩).deriv
      convert (hasDerivAt_id' r).mul hI using 1
      simp only [hD, hAlg, M]
    apply hJ.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact ((q.integral.first u hu s ⟨hs.1, hs.2.le⟩).const_mul s).deriv.trans
      (by rw [(q.integral.first u hu s ⟨hs.1, hs.2.le⟩).deriv])
  · have hJ := (q.integral.first u hu r ⟨hr.1, hr.2.le⟩).add
      ((hf.first u hu r ⟨hr.1, hr.2.le⟩).div_const r)
    apply hJ.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    have hRad := faceRim_hasDerivAt_primitive
      (faceRim_parametric_slice q.valueContinuous (Ioo_subset_Icc_self hv)) hr
    have hYRad : HasDerivAt (Y v) ((∫ t in R..r, f v t / t^2) + f v r/r) r := by
      convert (hasDerivAt_id' r).mul hRad using 1
      simp only [hAlg]
    exact hYRad.deriv

private theorem faceRim_weighted_transverse_values {uL uR R u r F : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc uL uR ×ˢ Ioc 0 R))
    (hu : u ∈ Icc uL uR) (hr : r ∈ Ioc 0 R) (hF : ∀ t ∈ Icc r R, |f u t| ≤ F) :
    |∫ t in R..r, f u t / t^2| ≤ F * (1/r-1/R) ∧
      |r * ∫ t in R..r, f u t / t^2| ≤ F * (1-r/R) := by
  have hsub : Icc r R ⊆ Ioc 0 R := fun _ ht => ⟨hr.1.trans_le ht.1, ht.2⟩
  have hC := ((faceRim_parametric_slice hf hu).div (continuousOn_id.pow 2)
    (fun _ ht => pow_ne_zero 2 ht.1.ne')).mono hsub
  have hI := faceRim_abs_weighted_integral_le hr.1 hr.2 hC hF
  refine ⟨hI, ?_⟩
  rw [abs_mul, abs_of_pos hr.1]
  exact (mul_le_mul_of_nonneg_left hI hr.1.le).trans_eq (by
    have hR : 0 < R := hr.1.trans_le hr.2
    field_simp [hr.1.ne', hR.ne'])

private theorem faceRim_weighted_mixed_price {f : ℝ → ℝ} {R r F : ℝ}
    (hr : r ∈ Ioo 0 R) (hVal : |∫ t in R..r, f t / t^2| ≤ F * (1/r-1/R))
    (hF : |f r| ≤ F) : |(∫ t in R..r, f t / t^2) + f r/r| ≤ 2*F/r := by
  have hF₀ := (abs_nonneg _).trans hF
  have hd : |f r/r| ≤ F/r := by
    rw [abs_div, abs_of_pos hr.1]
    exact div_le_div_of_nonneg_right hF hr.1.le
  calc
    _ ≤ F * (1/r-1/R) + F/r := abs_add_le_of_bounds hVal hd
    _ ≤ F * (1/r) + F/r := add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_nonneg.mpr (hr.1.trans hr.2).le)) hF₀) le_rfl
    _ = _ := by ring

/-- First and second transverse prices for the frame-sized angular field,
and the common mixed radial–transverse price. The forcing bounds need only
hold along the compact band used in these anchored integrals. -/
theorem faceRimWeightedTransverse_prices {uL uR R u r F₁ F₂ : ℝ} {f f₁ f₂ : ℝ → ℝ → ℝ}
    (hf : FaceRimTransverseJet uL uR R f f₁ f₂)
    (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioo 0 R)
    (hF₁ : ∀ t ∈ Icc r R, |f₁ u t| ≤ F₁) (hF₂ : ∀ t ∈ Icc r R, |f₂ u t| ≤ F₂) :
    let Y := fun v s => s * ∫ t in R..s, f v t / t^2
    |deriv (fun v => Y v r) u| ≤ F₁*(1-r/R) ∧
    |deriv (deriv (fun v => Y v r)) u| ≤ F₂*(1-r/R) ∧
    |deriv (fun s => deriv (fun v => Y v s) u) r| ≤ 2*F₁/r ∧
    |deriv (fun v => deriv (Y v) r) u| ≤ 2*F₁/r := by
  intro Y
  have hY := (faceRim_weighted_forcing_transverse hf).integral.radialScale (c := id) continuousOn_id
  have hY₁ : deriv (fun v => Y v r) u = r * ∫ t in R..r, f₁ u t / t^2 :=
    (hY.first u hu r ⟨hr.1, hr.2.le⟩).deriv
  have hY₂ : deriv (deriv (fun v => Y v r)) u = r * ∫ t in R..r, f₂ u t / t^2 := by
    have he : deriv (fun v => Y v r) =ᶠ[𝓝 u] fun v => r * ∫ t in R..r, f₁ v t / t^2 := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact (hY.first v hv r ⟨hr.1, hr.2.le⟩).deriv
    exact ((hY.second u hu r ⟨hr.1, hr.2.le⟩).congr_of_eventuallyEq he).deriv
  have hVal₁ := faceRim_weighted_transverse_values hf.firstContinuous
    (Ioo_subset_Icc_self hu) (show r ∈ Ioc 0 R from ⟨hr.1, hr.2.le⟩) hF₁
  have hVal₂ := faceRim_weighted_transverse_values hf.secondContinuous
    (Ioo_subset_Icc_self hu) (show r ∈ Ioc 0 R from ⟨hr.1, hr.2.le⟩) hF₂
  have hB := faceRim_weighted_mixed_price hr hVal₁.1 (hF₁ r ⟨le_rfl,hr.2.le⟩)
  obtain ⟨hm₁,hm₂⟩ := faceRimWeightedTransverse_mixed hf hu hr
  exact ⟨by rw [hY₁]; exact hVal₁.2, by rw [hY₂]; exact hVal₂.2,
    by rw [hm₁.deriv]; exact hB, by rw [hm₂.deriv]; exact hB⟩

/-- A pointwise price for each differentiated (rr) forcing. The inverse
metric coefficient enters with powers one, two and three. -/
theorem faceRimAlphaForcing_transverse_prices {k k₁ k₂ h h₁ h₂ : ℝ → ℝ → ℝ}
    {u r B K₁ K₂ H H₁ H₂ : ℝ}
    (hB : |(k u r)⁻¹| ≤ B) (hK₁ : |k₁ u r| ≤ K₁) (hK₂ : |k₂ u r| ≤ K₂)
    (hH : |h u r| ≤ H) (hH₁ : |h₁ u r| ≤ H₁) (hH₂ : |h₂ u r| ≤ H₂) :
    let I₁ := K₁ * B^2
    let I₂ := 2 * K₁^2 * B^3 + K₂ * B^2
    |faceRimAlphaSource (k u) (h u) r| ≤ (1/2) * (H * B) ∧
    |faceRimAlphaForcingFirst k k₁ h h₁ u r| ≤ (1/2) * (H₁ * B + H * I₁) ∧
    |faceRimAlphaForcingSecond k k₁ k₂ h h₁ h₂ u r| ≤ (1/2) * (H₂ * B + 2 * (H₁ * I₁) + H * I₂) := by
  intro I₁ I₂
  have hBP (n : ℕ) : |((k u r)^n)⁻¹| ≤ B^n := by
    rw [← inv_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hB n
  have hI₁ : |-k₁ u r / (k u r)^2| ≤ I₁ := by
    rw [div_eq_mul_inv, abs_mul, abs_neg]
    exact mul_le_mul hK₁ (hBP 2) (abs_nonneg _) ((abs_nonneg _).trans hK₁)
  have hI₂ : |2 * (k₁ u r)^2 / (k u r)^3 - k₂ u r / (k u r)^2| ≤ I₂ := by
    simp only [div_eq_mul_inv]
    refine abs_sub_le_of_bounds (abs_mul_le_of_bounds (abs_mul_le_of_bounds
      (by norm_num : |(2 : ℝ)| ≤ 2) ?_) (hBP 3))
      (abs_mul_le_of_bounds hK₂ (hBP 2))
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hK₁ _
  have hHalf : |(1/2 : ℝ)| ≤ 1/2 := by norm_num
  refine ⟨?_, abs_mul_le_of_bounds hHalf (abs_add_le_of_bounds
      (abs_mul_le_of_bounds hH₁ hB) (abs_mul_le_of_bounds hH hI₁)), ?_⟩
  · have he : faceRimAlphaSource (k u) (h u) r = (1/2) * (h u r * (k u r)⁻¹) := by
      simp only [faceRimAlphaSource, div_eq_mul_inv, mul_inv]
      ring
    rw [he]
    exact abs_mul_le_of_bounds hHalf (abs_mul_le_of_bounds hH hB)
  · exact abs_mul_le_of_bounds hHalf (abs_add_le_of_bounds
      (abs_add_le_of_bounds (abs_mul_le_of_bounds hH₂ hB)
        (abs_mul_le_of_bounds (by norm_num : |(2 : ℝ)| ≤ 2) (abs_mul_le_of_bounds hH₁ hI₁)))
      (abs_mul_le_of_bounds hH hI₂))

/-- The transverse forcing of the literal angular gauge has the product
prices using the (rr) forcing bounds on the actual integration band. -/
theorem faceRimAngularForcing_transverse_prices {uL uR R u r K K₁ K₂ P P₁ P₂ H₁ H₂ : ℝ}
    {k k₁ k₂ h h₁ h₂ m₁ m₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0)
    (hu : u ∈ Icc uL uR) (hr : r ∈ Ioc 0 R)
    (hK : |k u r| ≤ K) (hK₁ : |k₁ u r| ≤ K₁) (hK₂ : |k₂ u r| ≤ K₂)
    (hP : ∀ t ∈ Icc r R, |faceRimAlphaSource (k u) (h u) t| ≤ P)
    (hP₁ : ∀ t ∈ Icc r R, |faceRimAlphaForcingFirst k k₁ h h₁ u t| ≤ P₁)
    (hP₂ : ∀ t ∈ Icc r R, |faceRimAlphaForcingSecond k k₁ k₂ h h₁ h₂ u t| ≤ P₂)
    (hM₁ : |m₁ u r| ≤ H₁) (hM₂ : |m₂ u r| ≤ H₂) :
    |faceRimAngularForcingFirst R k k₁ h h₁ m₁ u r| ≤ (K₁*P + K*P₁) * (R-r) + H₁ ∧
    |faceRimAngularForcingSecond R k k₁ k₂ h h₁ h₂ m₂ u r| ≤
      (K₂*P + 2*(K₁*P₁) + K*P₂) * (R-r) + H₂ := by
  have hPj := faceRimAlphaSource_transverse hk hh hn
  have hsub : Icc r R ⊆ Ioc 0 R := fun _ ht => ⟨hr.1.trans_le ht.1, ht.2⟩
  have hA := faceRim_abs_integral_le hr.2 ((faceRim_parametric_slice hPj.valueContinuous hu).mono hsub) hP
  have hA₁ := faceRim_abs_integral_le hr.2 ((faceRim_parametric_slice hPj.firstContinuous hu).mono hsub) hP₁
  have hA₂ := faceRim_abs_integral_le hr.2 ((faceRim_parametric_slice hPj.secondContinuous hu).mono hsub) hP₂
  constructor
  · exact (abs_sub_le_of_bounds (abs_add_le_of_bounds
      (abs_mul_le_of_bounds hK₁ hA) (abs_mul_le_of_bounds hK hA₁)) hM₁).trans_eq (by ring)
  · exact (abs_sub_le_of_bounds (abs_add_le_of_bounds (abs_add_le_of_bounds
      (abs_mul_le_of_bounds hK₂ hA) (abs_mul_le_of_bounds (by norm_num : |(2 : ℝ)| ≤ 2)
        (abs_mul_le_of_bounds hK₁ hA₁))) (abs_mul_le_of_bounds hK hA₂)) hM₂).trans_eq (by ring)

/-- The literal angular coefficient inherits the uniform transverse and
mixed prices from the anchored weighted estimates. -/
theorem faceRimAngular_transverse_prices {uL uR R u r F₁ F₂ : ℝ}
    {k k₁ k₂ h h₁ h₂ m m₁ m₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hm : FaceRimTransverseJet uL uR R m m₁ m₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0)
    (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioo 0 R)
    (hF₁ : ∀ t ∈ Icc r R, |faceRimAngularForcingFirst R k k₁ h h₁ m₁ u t| ≤ F₁)
    (hF₂ : ∀ t ∈ Icc r R, |faceRimAngularForcingSecond R k k₁ k₂ h h₁ h₂ m₂ u t| ≤ F₂) :
    let Y := fun v s => s * faceRimAngular R (k v) (h v) (m v) s
    |deriv (fun v => Y v r) u| ≤ F₁*(1-r/R) ∧
    |deriv (deriv (fun v => Y v r)) u| ≤ F₂*(1-r/R) ∧
    |deriv (fun s => deriv (fun v => Y v s) u) r| ≤ 2*F₁/r ∧
    |deriv (fun v => deriv (Y v) r) u| ≤ 2*F₁/r :=
  faceRimWeightedTransverse_prices (faceRimAngularSource_transverse hk hh hm hn) hu hr hF₁ hF₂

/-- The transverse displacement has first and second transverse prices
proportional to the distance to the rim. Both mixed derivatives are
bounded by the first differentiated (rr) forcing. -/
theorem faceRimAlpha_transverse_prices {uL uR R u r P₁ P₂ : ℝ}
    {k k₁ k₂ h h₁ h₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0)
    (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioo 0 R)
    (hP₁ : ∀ t ∈ Icc r R, |faceRimAlphaForcingFirst k k₁ h h₁ u t| ≤ P₁)
    (hP₂ : ∀ t ∈ Icc r R, |faceRimAlphaForcingSecond k k₁ k₂ h h₁ h₂ u t| ≤ P₂) :
    let A := fun v s => faceRimAlpha R (k v) (h v) s
    |deriv (fun v => A v r) u| ≤ P₁*(R-r) ∧
    |deriv (deriv (fun v => A v r)) u| ≤ P₂*(R-r) ∧
    |deriv (fun s => deriv (fun v => A v s) u) r| ≤ P₁ ∧
    |deriv (fun v => deriv (A v) r) u| ≤ P₁ := by
  intro A
  have hj := faceRimAlphaSource_transverse hk hh hn
  have hsub : Icc r R ⊆ Ioc 0 R := fun _ ht => ⟨hr.1.trans_le ht.1,ht.2⟩
  have hI₁ := faceRim_abs_integral_le hr.2.le
    ((faceRim_parametric_slice hj.firstContinuous (Ioo_subset_Icc_self hu)).mono hsub) hP₁
  have hI₂ := faceRim_abs_integral_le hr.2.le
    ((faceRim_parametric_slice hj.secondContinuous (Ioo_subset_Icc_self hu)).mono hsub) hP₂
  have hA := faceRimAlpha_transverse hk hh hn
  have hA₁ : deriv (fun v => A v r) u = ∫ t in R..r, faceRimAlphaForcingFirst k k₁ h h₁ u t :=
    (hA.first u hu r ⟨hr.1,hr.2.le⟩).deriv
  have hA₂ : deriv (deriv (fun v => A v r)) u =
      ∫ t in R..r, faceRimAlphaForcingSecond k k₁ k₂ h h₁ h₂ u t := by
    have he : deriv (fun v => A v r) =ᶠ[𝓝 u]
        fun v => ∫ t in R..r, faceRimAlphaForcingFirst k k₁ h h₁ v t := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact (hA.first v hv r ⟨hr.1,hr.2.le⟩).deriv
    exact ((hA.second u hu r ⟨hr.1,hr.2.le⟩).congr_of_eventuallyEq he).deriv
  have hm : HasDerivAt (fun s => deriv (fun v => A v s) u) (faceRimAlphaForcingFirst k k₁ h h₁ u r) r ∧
      HasDerivAt (fun v => deriv (A v) r) (faceRimAlphaForcingFirst k k₁ h h₁ u r) u :=
    faceRimAnchoredTransverse_mixed hj hu hr
  exact ⟨by rw [hA₁]; exact hI₁, by rw [hA₂]; exact hI₂,
    by rw [hm.1.deriv]; exact hP₁ r ⟨le_rfl,hr.2.le⟩,
    by rw [hm.2.deriv]; exact hP₁ r ⟨le_rfl,hr.2.le⟩⟩

/-- Both mixed derivatives of the literal radius reset. The trace mixed
jet is supplied in the same chart and in both orders. -/
theorem faceRimRadial_transverse_mixed {uL uR R a u r T : ℝ}
    {k k₁ k₂ h h₁ h₂ m m₁ m₂ τ τ₁ τ₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hm : FaceRimTransverseJet uL uR R m m₁ m₂) (hτ : FaceRimTransverseJet uL uR R τ τ₁ τ₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0)
    (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioo 0 R)
    (hTr : ∀ v ∈ Ioo uL uR, DifferentiableAt ℝ (τ v) r)
    (hTru : HasDerivAt (fun v => deriv (τ v) r) T u)
    (hTur : HasDerivAt (τ₁ u) T r) :
    let β := fun v s => faceRimRadial a R (k v) (h v) (m v) (τ v) s
    let M := (a/2) * ((∫ t in R..r, faceRimAngularForcingFirst R k k₁ h h₁ m₁ u t / t^2) +
        faceRimAngularForcingFirst R k k₁ h h₁ m₁ u r/r) - (τ₁ u r + r*T)/4
    HasDerivAt (fun s => deriv (fun v => β v s) u) M r ∧
      HasDerivAt (fun v => deriv (β v) r) M u := by
  intro β M
  let Y := fun v s => s * faceRimAngular R (k v) (h v) (m v) s
  let f₁ := faceRimAngularForcingFirst R k k₁ h h₁ m₁
  have hF := faceRimAngularSource_transverse hk hh hm hn
  have hB := faceRimRadial_transverse (a := a) hk hh hm hτ hn
  have hYU := (faceRimAngular_transverse hk hh hm hn).radialScale (c := id) continuousOn_id
  obtain ⟨hM₁,hM₂⟩ := faceRimWeightedTransverse_mixed hF hu hr
  constructor
  · have hTrace : HasDerivAt (fun s => s * τ₁ u s / 4) ((τ₁ u r + r*T)/4) r := by
      simpa only [Pi.mul_apply, one_mul] using ((hasDerivAt_id' r).mul hTur).div_const 4
    apply ((hM₁.const_mul (a/2)).sub hTrace).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    have he : deriv (fun v => Y v s) u = s * ∫ t in R..s, f₁ u t / t^2 :=
      (hYU.first u hu s ⟨hs.1,hs.2.le⟩).deriv
    change deriv (fun v => β v s) u = a/2 * deriv (fun v => Y v s) u - s * τ₁ u s/4
    rw [he]
    exact (hB.first u hu s ⟨hs.1, hs.2.le⟩).deriv
  · have hTrace : HasDerivAt (fun v => (τ v r + r * deriv (τ v) r)/4)
        ((τ₁ u r + r*T)/4) u :=
      ((hτ.first u hu r ⟨hr.1,hr.2.le⟩).add (hTru.const_mul r)).div_const 4
    apply ((hM₂.const_mul (a/2)).sub hTrace).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    have hYRad : DifferentiableAt ℝ (Y v) r := by
      have hRad := faceRim_hasDerivAt_primitive (faceRim_parametric_slice
        (faceRim_weighted_forcing_transverse hF).valueContinuous (Ioo_subset_Icc_self hv)) hr
      exact ((hasDerivAt_id' r).mul hRad).differentiableAt
    have hτRad : HasDerivAt (fun s => s * τ v s / 4) ((τ v r + r * deriv (τ v) r)/4) r := by
      simpa only [Pi.mul_apply, one_mul] using ((hasDerivAt_id' r).mul (hTr v hv).hasDerivAt).div_const 4
    exact ((hYRad.hasDerivAt.const_mul (a/2)).sub hτRad).deriv

/-- Both mixed coordinate derivatives of the radius reset have the same
price. The normalized trace supplies its first transverse derivative and
its common mixed derivative. -/
theorem faceRimRadial_transverse_mixed_prices {uL uR R a u r T F₁ T₁ Tm : ℝ}
    {k k₁ k₂ h h₁ h₂ m m₁ m₂ τ τ₁ τ₂ : ℝ → ℝ → ℝ}
    (hk : FaceRimTransverseJet uL uR R k k₁ k₂) (hh : FaceRimTransverseJet uL uR R h h₁ h₂)
    (hm : FaceRimTransverseJet uL uR R m m₁ m₂) (hτ : FaceRimTransverseJet uL uR R τ τ₁ τ₂)
    (hn : ∀ u ∈ Icc uL uR, ∀ r ∈ Ioc 0 R, k u r ≠ 0)
    (hu : u ∈ Ioo uL uR) (hr : r ∈ Ioo 0 R)
    (hTr : ∀ v ∈ Ioo uL uR, DifferentiableAt ℝ (τ v) r)
    (hTru : HasDerivAt (fun v => deriv (τ v) r) T u) (hTur : HasDerivAt (τ₁ u) T r)
    (hF : ∀ t ∈ Icc r R, |faceRimAngularForcingFirst R k k₁ h h₁ m₁ u t| ≤ F₁)
    (hT₁ : |τ₁ u r| ≤ T₁) (hTm : |T| ≤ Tm/r) :
    let β := fun v s => faceRimRadial a R (k v) (h v) (m v) (τ v) s
    let C := |a| * F₁/r + (T₁+Tm)/4
    |deriv (fun s => deriv (fun v => β v s) u) r| ≤ C ∧
      |deriv (fun v => deriv (β v) r) u| ≤ C := by
  intro β C
  have hForce := faceRimAngularSource_transverse hk hh hm hn
  have hVal := faceRim_weighted_transverse_values hForce.firstContinuous (Ioo_subset_Icc_self hu)
    (show r ∈ Ioc 0 R from ⟨hr.1,hr.2.le⟩) hF
  have hW := faceRim_weighted_mixed_price hr hVal.1 (hF r ⟨le_rfl,hr.2.le⟩)
  have hTrace : |(τ₁ u r + r*T)/4| ≤ (T₁+Tm)/4 := by
    rw [abs_div, abs_of_nonneg (show 0 ≤ (4 : ℝ) by norm_num)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine abs_add_le_of_bounds hT₁ ?_
    exact (abs_mul_le_of_bounds (le_of_eq (abs_of_pos hr.1)) hTm).trans_eq
      (by field_simp [hr.1.ne'])
  have hCoefficient : |a/2| ≤ |a|/2 := le_of_eq (by
    rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)])
  obtain ⟨h₁,h₂⟩ := faceRimRadial_transverse_mixed (a := a) hk hh hm hτ hn hu hr hTr hTru hTur
  have h₁' : deriv (fun s => deriv (fun v => β v s) u) r = _ := h₁.deriv
  have h₂' : deriv (fun v => deriv (β v) r) u = _ := h₂.deriv
  have hC := (abs_sub_le_of_bounds (abs_mul_le_of_bounds hCoefficient hW) hTrace).trans_eq
    (show (|a|/2)*(2*F₁/r) + (T₁+Tm)/4 = C by dsimp only [C]; ring)
  exact ⟨by rw [h₁']; exact hC, by rw [h₂']; exact hC⟩

end QG.Scalar.Laboratory
