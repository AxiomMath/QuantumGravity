import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSeparated

/-! Covariance and full phase-space separation for the two Weyl families. -/

noncomputable section

open Filter FourierTransform Function Set
open QG.ScalarModel (Space3)
open MeasureTheory hiding average
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Binding.PressureFillingWeylConjugateMotion

open PressureFillingSemiclassical (Spatial weylKernel weylKernel_fourier kernelOperator kernelOperator_inner
  kernelOperator_norm)
open PressureFillingWeylComposition (HasPositionWeylKernel rowRead weylPosition_kernel_exists
  momentumOperator momentumOperator_comp_inner weylFourier_intertwines)
open PressureFillingWeylProduct
open PressureFillingWeylSeparated (weylPosition_separated_product_norm)
open private midpointOffset from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private weylPosition_ae_rowRead momentumProduct_control from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition
open private average compactPositionSlice smoothPositionSlice inverseWeight_nonneg weight_even
  positionFourier_decay convolutionRow_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private Symbol Index basis directional dx dp directional_smooth directional_compact
  directional_support phaseFactor shifted integrated shifted_control integrated_control
  integrated_zero integrated_hasDerivAt convolutionEnvelope_nonneg norm_combination_le
  productIntegrand_shifted from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSeparated

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev μ : Measure Space3 := volume

/-- The map on phase space induced by complex conjugation in position. -/
def momentumReflection : (Space3 × Space3) ≃ₜ (Space3 × Space3) :=
  (Homeomorph.refl Space3).prodCongr (Homeomorph.neg Space3)

/-- The inverse phase-space map associated to applying an orthogonal
rotation followed by translation. -/
def motionPullback (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) :
    (Space3 × Space3) ≃ₜ (Space3 × Space3) :=
  ((Homeomorph.subRight y).trans R.symm.toHomeomorph).prodCongr R.symm.toHomeomorph

/-- The symbol of the position conjugate. -/
def conjugateSymbol (a : Space3 × Space3 → ℂ) : Space3 × Space3 → ℂ :=
  fun q => conj (a (momentumReflection q))

/-- The symbol carried by the rotation and the subsequent translation. -/
def motionSymbol (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (a : Space3 × Space3 → ℂ) :
    Space3 × Space3 → ℂ :=
  a ∘ motionPullback R y

theorem conjugateSymbol_tsupport (a : Space3 × Space3 → ℂ) :
    tsupport (conjugateSymbol a) = momentumReflection ⁻¹' tsupport a := by
  rw [← tsupport_comp_eq_preimage a momentumReflection]
  apply congrArg closure
  ext q
  change (conj (a (momentumReflection q)) ≠ 0) ↔ a (momentumReflection q) ≠ 0
  exact not_congr (map_eq_zero_iff _ Complex.conjAe.injective)

theorem motionSymbol_tsupport (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    (a : Space3 × Space3 → ℂ) :
    tsupport (motionSymbol R y a) = motionPullback R y ⁻¹' tsupport a :=
  tsupport_comp_eq_preimage a (motionPullback R y)

theorem conjugateSymbol_smooth_compact {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ContDiff ℝ ∞ (conjugateSymbol a) ∧ HasCompactSupport (conjugateSymbol a) := by
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ (Complex.conjCLE ∘ a ∘ (fun q : Space3 × Space3 => (q.1, -q.2)))
    exact Complex.conjCLE.contDiff.comp (ha.comp (contDiff_fst.prodMk contDiff_snd.neg))
  · change IsCompact (tsupport (conjugateSymbol a))
    rw [conjugateSymbol_tsupport]
    exact momentumReflection.isCompact_preimage.mpr hc

theorem motionSymbol_smooth_compact {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) :
    ContDiff ℝ ∞ (motionSymbol R y a) ∧ HasCompactSupport (motionSymbol R y a) := by
  refine ⟨ha.comp ?_, hc.comp_homeomorph (motionPullback R y)⟩
  change ContDiff ℝ ∞ (fun q : Space3 × Space3 => (R.symm (q.1 - y), R.symm q.2))
  exact (R.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_fst.sub contDiff_const)).prodMk
    (R.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)

theorem weylKernel_conjugate (a : Space3 × Space3 → ℂ) (K : ℝ) (x z : Space3) :
    weylKernel (conjugateSymbol a) K (x,z) = conj (weylKernel a K (x,z)) := by
  unfold weylKernel
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  let F (ξ : Space3) := Complex.exp (↑(-K * ⟪ξ,z⟫_ℝ) * Complex.I) * a (midpointOffset x z, ξ)
  change _ = ∫ ξ, conj (F ξ)
  rw [← integral_neg_eq_self (fun ξ => conj (F ξ)) (volume : Measure Space3)]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  change Complex.exp (↑(-K * ⟪ξ,z⟫_ℝ) * Complex.I) * conj (a (midpointOffset x z,-ξ)) =
    conj (F (-ξ))
  simp [F, ← Complex.exp_conj]

theorem weylKernel_motion (a : Space3 × Space3 → ℂ) (K : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y x z : Space3) :
    weylKernel (motionSymbol R y a) K (x,z) =
      weylKernel a K (R.symm (x - y), R.symm z) := by
  have hm : R.symm (midpointOffset x z - y) =
      midpointOffset (R.symm (x - y)) (R.symm z) := by
    unfold midpointOffset
    rw [show x + (1 / 2 : ℝ) • z - y = x - y + (1 / 2 : ℝ) • z by abel, map_add, map_smul]
  rw [weylKernel_fourier, weylKernel_fourier]
  have h : (fun ξ => motionSymbol R y a (midpointOffset x z, ξ)) =
      (fun ξ => a (midpointOffset (R.symm (x - y)) (R.symm z), ξ)) ∘ R.symm := by
    funext ξ
    change a (R.symm (midpointOffset x z - y), R.symm ξ) = _
    rw [hm]
    rfl
  rw [h, Real.fourier_comp_linearIsometry, map_smul]

private theorem motion_measurePreserving (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) :
    MeasurePreserving (fun x => R.symm (x - y)) μ μ := by
  have h₁ : MeasurePreserving (fun x : Space3 => x + (-y)) μ μ :=
    measurePreserving_add_right μ (-y)
  have h₂ : MeasurePreserving (fun x : Space3 => R.symm x) μ μ :=
    R.symm.measurePreserving
  simpa only [Function.comp_def, sub_eq_add_neg] using h₂.comp h₁

/-- On Lebesgue L², rotate first and translate second by pulling back the input. -/
def positionMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) : Spatial →ₗᵢ[ℂ] Spatial :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => R.symm (x - y)) (motion_measurePreserving R y)

private theorem positionMotion_ae (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : Spatial) :
    (positionMotion R y u : Space3 → ℂ) =ᵐ[μ] fun x => u (R.symm (x - y)) :=
  Lp.coeFn_compMeasurePreserving u (motion_measurePreserving R y)

/-- Actual complex conjugation of the Lebesgue L² position wave. -/
def positionConjugation (u : Spatial) : Spatial :=
  Complex.isometry_conj.lipschitzWith.compLp (map_zero (starRingEnd ℂ)) u

private theorem positionConjugation_ae (u : Spatial) :
    (positionConjugation u : Space3 → ℂ) =ᵐ[μ] fun x => conj (u x) :=
  Complex.isometry_conj.lipschitzWith.coeFn_compLp (map_zero (starRingEnd ℂ)) u

theorem weylPosition_conjugate_intertwines {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a) {K : ℝ} (hK : 0 < K)
    {T S : Spatial →L[ℂ] Spatial} (hT : HasPositionWeylKernel a K T)
    (hS : HasPositionWeylKernel (conjugateSymbol a) K S) (u : Spatial) :
    S (positionConjugation u) = positionConjugation (T u) := by
  obtain ⟨hsa, hsca⟩ := conjugateSymbol_smooth_compact ha hca
  apply Lp.ext
  filter_upwards [weylPosition_ae_rowRead hsa hsca hK hS (positionConjugation u),
    weylPosition_ae_rowRead ha hca hK hT u, positionConjugation_ae (T u)] with x hxS hxT hxC
  rw [hxS, hxC, hxT]
  unfold rowRead
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_left μ x).quasiMeasurePreserving.ae
    (positionConjugation_ae u)] with z hz
  change positionConjugation u (x+z) = conj (u (x+z)) at hz
  rw [weylKernel_conjugate, hz, map_mul]

theorem weylPosition_motion_intertwines {a : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a) {K : ℝ} (hK : 0 < K)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
    {T S : Spatial →L[ℂ] Spatial} (hT : HasPositionWeylKernel a K T)
    (hS : HasPositionWeylKernel (motionSymbol R y a) K S) (u : Spatial) :
    S (positionMotion R y u) = positionMotion R y (T u) := by
  obtain ⟨hsa, hsca⟩ := motionSymbol_smooth_compact ha hca R y
  have hTr := (motion_measurePreserving R y).quasiMeasurePreserving.ae
    (weylPosition_ae_rowRead ha hca hK hT u)
  apply Lp.ext
  filter_upwards [weylPosition_ae_rowRead hsa hsca hK hS (positionMotion R y u),
    hTr, positionMotion_ae R y (T u)] with x hxS hxT hxM
  change (T u : Space3 → ℂ) (R.symm (x-y)) =
    rowRead (weylKernel a K) u (R.symm (x-y)) at hxT
  rw [hxS, hxM, hxT]
  unfold rowRead
  calc
    _ = ∫ z, weylKernel a K (R.symm (x-y),R.symm z) * u (R.symm (x-y) + R.symm z) := by
      apply integral_congr_ae
      filter_upwards [(measurePreserving_add_left μ x).quasiMeasurePreserving.ae
        (positionMotion_ae R y u)] with z hz
      change positionMotion R y u (x+z) = u (R.symm (x+z-y)) at hz
      rw [weylKernel_motion, hz, show x+z-y = x-y+z by abel, map_add]
    _ = _ := by
      let G (z : Space3) := weylKernel a K (R.symm (x-y),z) * u (R.symm (x-y) + z)
      exact R.symm.measurePreserving.integral_comp R.symm.toHomeomorph.measurableEmbedding G

/-- The positive region used by the filling construction. -/
def positivePhaseBox (b α β δ : ℝ) : Set (Space3 × Space3) :=
  {q | ‖q.1‖ < b ∧ α < ‖q.2‖ ∧ ‖q.2‖ < β ∧ δ < ⟪q.1,q.2⟫_ℝ}

/-- The transported reflected phase support is disjoint from the positive
phase support whenever the translation cost is at most the sign margin. -/
theorem phaseBoxes_separated {b α β δ : ℝ} (hδ : 0 ≤ δ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (hy : ‖y‖ * β ≤ δ) :
    Disjoint (positivePhaseBox b α β δ)
      (motionPullback R y ⁻¹' (momentumReflection ⁻¹' positivePhaseBox b α β δ)) := by
  refine Set.disjoint_left.mpr ?_
  intro q hq hr
  have hp : δ < ⟪q.1,q.2⟫_ℝ := hq.2.2.2
  have hb : ‖-(R.symm q.2)‖ < β := hr.2.2.1
  have hn : ‖q.2‖ < β := by simpa only [norm_neg, LinearIsometryEquiv.norm_map] using hb
  have hi : δ < ⟪R.symm (q.1-y), -(R.symm q.2)⟫_ℝ := hr.2.2.2
  rw [inner_neg_right, R.symm.inner_map_map, inner_sub_left] at hi
  have hbound : ⟪y,q.2⟫_ℝ ≤ δ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hn.le (norm_nonneg y)).trans hy))
  linarith

/-- The literal position Weyl product estimate for a positive box and a fixed
rotation-translation of the conjugate box. -/
theorem weylPosition_motion_conjugate_product_norm (N : ℕ) {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {r α β δ : ℝ} (hδ : 0 ≤ δ)
    (hsa : tsupport a ⊆ positivePhaseBox r α β δ)
    (hsb : tsupport b ⊆ positivePhaseBox r α β δ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (hy : ‖y‖ * β ≤ δ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T S : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T →
      HasPositionWeylKernel (motionSymbol R y (conjugateSymbol b)) K S →
      ‖T.comp S‖ ≤ C / K ^ N := by
  obtain ⟨hbs, hbc⟩ := conjugateSymbol_smooth_compact hb hcb
  obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hbs hbc R y
  refine weylPosition_separated_product_norm N ha hca hms hmc ?_
  rw [motionSymbol_tsupport, conjugateSymbol_tsupport]
  exact (phaseBoxes_separated hδ R y hy).mono hsa (preimage_mono (preimage_mono hsb))

/-- The cross block of the actual rotated then translated position waves. -/
theorem weylPosition_motion_cross_norm (N : ℕ) {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {r α β δ : ℝ} (hδ : 0 ≤ δ)
    (hsa : tsupport a ⊆ positivePhaseBox r α β δ)
    (hsb : tsupport b ⊆ positivePhaseBox r α β δ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (hy : ‖y‖ * β ≤ δ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T S : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T →
      HasPositionWeylKernel (conjugateSymbol b) K S →
      ‖T.comp ((positionMotion R y).toContinuousLinearMap.comp S)‖ ≤ C / K ^ N := by
  obtain ⟨C, hC, h⟩ := weylPosition_motion_conjugate_product_norm N ha hca hb hcb hδ hsa hsb R y hy
  obtain ⟨hbs, hbc⟩ := conjugateSymbol_smooth_compact hb hcb
  obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hbs hbc R y
  refine ⟨C, hC, fun K hK T S hT hS => ?_⟩
  obtain ⟨S', hS'⟩ := weylPosition_kernel_exists hms hmc hK
  refine (T.comp ((positionMotion R y).toContinuousLinearMap.comp S)).opNorm_le_bound
    (div_nonneg hC (pow_nonneg hK.le _)) fun u => ?_
  change ‖T (positionMotion R y (S u))‖ ≤ C / K ^ N * ‖u‖
  rw [← weylPosition_motion_intertwines hbs hbc hK R y hS hS' u,
    ← (positionMotion R y).norm_map u]
  exact (T.comp S').le_of_opNorm_le (h K hK T S' hT hS') _


/-- Orthogonal motion rotates the argument of the position Fourier transform
and its translation changes only the unit phase. -/
theorem norm_positionFourier_motion (b : Space3 × Space3 → ℂ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y d ξ : Space3) :
    ‖positionFourier (motionSymbol R y b) d ξ‖ =
      ‖positionFourier b (R.symm d) (R.symm ξ)‖ := by
  let phase (d x : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪x,d⟫_ℝ) * Complex.I)
  let G (x : Space3) := phase (R.symm d) x • b (x,R.symm ξ)
  have hchange : positionFourier (motionSymbol R y b) d ξ =
      phase d y • ∫ x, G (R.symm (x-y)) := by
    rw [positionFourier, Real.fourier_eq', ← integral_smul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change phase d x • b (R.symm (x-y),R.symm ξ) =
      phase d y • (phase (R.symm d) (R.symm (x-y)) • b (R.symm (x-y),R.symm ξ))
    rw [smul_smul]
    congr 1
    have hi : ⟪x,d⟫_ℝ = ⟪y,d⟫_ℝ + ⟪R.symm (x-y),R.symm d⟫_ℝ := by
      rw [R.symm.inner_map_map, inner_sub_left]
      ring
    unfold phase
    rw [hi, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hme : MeasurableEmbedding (fun x : Space3 => R.symm (x-y)) :=
    ((Homeomorph.subRight y).trans R.symm.toHomeomorph).measurableEmbedding
  rw [hchange, (motion_measurePreserving R y).integral_comp hme G, norm_smul]
  have hp : ‖phase d y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hp, one_mul, positionFourier, Real.fourier_eq']

private theorem directional_motion {b : Symbol} (hb : ContDiff ℝ ∞ b)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (v : Space3 × Space3) :
    directional (motionSymbol R y b) v =
      motionSymbol R y (directional b (R.symm v.1,R.symm v.2)) := by
  let L : Space3 × Space3 →L[ℝ] Space3 × Space3 :=
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.prodMap
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  funext q
  let p := (R.symm (q.1-y),R.symm q.2)
  have hd : HasFDerivAt (fun q : Space3 × Space3 => L (q - (y, 0))) L q :=
    L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const (y, 0))
  have he (q : Space3 × Space3) : L (q - (y,0)) = motionPullback R y q := by
    change (R.symm (q.1-y),R.symm (q.2-0)) = (R.symm (q.1-y),R.symm q.2)
    rw [sub_zero]
  simp only [he] at hd
  have h := (hb.differentiable (by simp) p).hasFDerivAt.comp q hd
  exact congrArg (fun f : Space3 × Space3 →L[ℝ] ℂ => f v) h.fderiv

private theorem directional_motion_basis {b : Symbol} (hb : ContDiff ℝ ∞ b)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : Space3)
    (E : Space3 →L[ℝ] Space3 × Space3)
    (hE : ∀ v, (R.symm (E v).1,R.symm (E v).2) = E (R.symm v)) :
    directional (motionSymbol R y b) (E u) = ∑ j : Index,
      ⟪basis j,R.symm u⟫_ℝ • motionSymbol R y (directional b (E (basis j))) := by
  rw [directional_motion hb, hE]
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply]
  let D := (fderiv ℝ b (motionPullback R y q)).comp E
  change D (R.symm u) = ∑ j : Index, ⟪basis j,R.symm u⟫_ℝ • D (basis j)
  conv_lhs => rw [← basis.sum_repr' (R.symm u), map_sum]
  simp only [map_smul]

private theorem positionFourier_sum {b : Index → Symbol}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hcb : ∀ i, HasCompactSupport (b i))
    (c : Index → ℝ) (d ξ : Space3) :
    positionFourier (∑ i, c i • b i) d ξ = ∑ i, c i • positionFourier (b i) d ξ := by
  let P (x : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪x,d⟫_ℝ) * Complex.I)
  let F (i : Index) (x : Space3) := c i • (P x • b i (x,ξ))
  have hFi (i : Index) (_ : i ∈ Finset.univ) : Integrable (F i) := by
    have hs := smoothPositionSlice (hb i) ξ
    have hc := compactPositionSlice (hcb i) ξ
    have hp : Continuous P := by unfold P; fun_prop
    have hcon : Continuous (F i) :=
      (continuous_const : Continuous (fun _ : Space3 => c i)).smul (hp.smul hs.continuous)
    refine hcon.integrable_of_hasCompactSupport ?_
    apply hc.mono
    intro x hx
    by_contra h
    exact hx (by simp [F, notMem_support.mp h])
  simp only [positionFourier, Real.fourier_eq']
  calc
    _ = ∫ x, ∑ i, F i x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [P, F, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    _ = ∑ i, ∫ x, F i x := integral_finsetSum Finset.univ hFi
    _ = _ := by simp only [F, P, integral_smul]

private theorem integrated_right_sum {a : Symbol} {b : Index → Symbol}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hcb : ∀ i, HasCompactSupport (b i))
    (c : Index → ℝ) (ξ z : Space3) (t : ℝ) :
    integrated a (∑ i, c i • b i) ξ z t = ∑ i, c i • integrated a (b i) ξ z t := by
  let F (i : Index) (w : Space3) := c i • shifted a (b i) ξ z w t
  have hFi (i : Index) (_ : i ∈ Finset.univ) : Integrable (F i) := by
    obtain ⟨_, _, h⟩ := integrated_control ha hca (hb i) (hcb i)
    exact (h ξ z t).1.smul (c i)
  unfold integrated
  calc
    _ = ∫ w, ∑ i, F i w := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        simp only [F, shifted, positionFourier_sum hb hcb, Finset.mul_sum, mul_smul_comm]
    _ = ∑ i, ∫ w, F i w := integral_finsetSum Finset.univ hFi
    _ = _ := by simp only [F, integral_smul]

private theorem integrated_directional_motion_bound {a b : Symbol}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (ξ z : Space3) (t : ℝ) {u : Space3}
    (hu : ‖u‖ ≤ 1) (E : Space3 →L[ℝ] Space3 × Space3)
    (hE : ∀ v, (R.symm (E v).1,R.symm (E v).2) = E (R.symm v))
    {C : Index → ℝ} {W : ℝ}
    (h : ∀ i, ‖integrated a (motionSymbol R y (directional b (E (basis i)))) ξ z t‖ ≤ C i * W) :
    ‖integrated a (directional (motionSymbol R y b) (E u)) ξ z t‖ ≤ (∑ i, C i) * W := by
  have hs (i : Index) : ContDiff ℝ ∞ (motionSymbol R y (directional b (E (basis i)))) :=
    (motionSymbol_smooth_compact (directional_smooth hb _) (directional_compact hcb _) R y).1
  have hc (i : Index) : HasCompactSupport (motionSymbol R y (directional b (E (basis i)))) :=
    (motionSymbol_smooth_compact (directional_smooth hb _) (directional_compact hcb _) R y).2
  rw [directional_motion_basis hb R y u E hE, integrated_right_sum ha hca hs hc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hi : |⟪basis i,R.symm u⟫_ℝ| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa only [basis.norm_eq_one, R.symm.norm_map, one_mul] using hu
  exact ((mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_eq (one_mul _)).trans (h i)

private theorem integrated_motion_order_zero {a b : Symbol}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ C ≥ 0, ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (y ξ z : Space3) (t : ℝ),
      ‖integrated a (motionSymbol R y b) ξ z t‖ ≤ C * convolutionEnvelope z := by
  obtain ⟨A, hA, hAb⟩ := positionFourier_decay ha hca 4
  obtain ⟨B, hB, hBb⟩ := positionFourier_decay hb hcb 4
  refine ⟨A * B, mul_nonneg hA hB, fun R y ξ z t => ?_⟩
  have hm (w : Space3) : ‖shifted a (motionSymbol R y b) ξ z w t‖ ≤
      (A * B) * (inverseWeight 4 w * inverseWeight 4 (w-z)) := by
    rw [shifted, norm_mul, norm_positionFourier_motion]
    have h := mul_le_mul (hAb (-w) (ξ + t • (w-z)))
      (hBb (R.symm (w-z)) (R.symm (ξ+t • w)))
      (norm_nonneg _) (mul_nonneg hA (inverseWeight_nonneg _ _))
    rw [weight_even] at h
    rw [show inverseWeight 4 (R.symm (w-z)) = inverseWeight 4 (w-z) by
      simp only [inverseWeight, LinearIsometryEquiv.norm_map]] at h
    exact h.trans_eq (by ring)
  exact (norm_integral_le_of_norm_le ((convolutionRow_integrable z).const_mul (A * B))
    (ae_of_all _ hm)).trans_eq (integral_const_mul _ _)

set_option maxHeartbeats 1000000 in
/-- In the derivative recurrence, express each rotated direction in the fixed
orthonormal basis. All coefficients have modulus at most one, so each induction
step uses only finitely many constants for fixed differentiated symbols. -/
private theorem integrated_motion_decay (N : ℕ) {a b : Symbol}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {allowed : (Space3 ≃ₗᵢ[ℝ] Space3) → Space3 → Prop}
    (hsep : ∀ R y, allowed R y → Disjoint (tsupport a) (tsupport (motionSymbol R y b))) :
    ∃ C ≥ 0, ∀ R y, allowed R y → ∀ ξ z t, 0 ≤ t →
      ‖integrated a (motionSymbol R y b) ξ z t‖ ≤ C * (t ^ N * convolutionEnvelope z) := by
  induction N generalizing a b with
  | zero =>
    obtain ⟨C, hC, h⟩ := integrated_motion_order_zero ha hca hb hcb
    exact ⟨C, hC, fun R y _ ξ z t _ => by simpa using h R y ξ z t⟩
  | succ N ih =>
    have hsep' (v w : Space3 × Space3) (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3)
        (hy : allowed R y) :
        Disjoint (tsupport (directional a v)) (tsupport (motionSymbol R y (directional b w))) := by
      refine (hsep R y hy).mono (directional_support a v) ?_
      simp only [motionSymbol_tsupport]
      exact preimage_mono (directional_support b w)
    choose A hA hAb using fun (i j : Index) =>
      ih (directional_smooth ha (0,basis i)) (directional_compact hca (0,basis i))
        (directional_smooth hb (basis j,0)) (directional_compact hcb (basis j,0))
        (hsep' (0,basis i) (basis j,0))
    choose B hB hBb using fun (i j : Index) =>
      ih (directional_smooth ha (basis i,0)) (directional_compact hca (basis i,0))
        (directional_smooth hb (0,basis j)) (directional_compact hcb (0,basis j))
        (hsep' (basis i,0) (0,basis j))
    let C := ‖phaseFactor⁻¹‖ * ∑ i, ((∑ j, A i j) + (∑ j, B i j))
    have hC : 0 ≤ C := mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => add_nonneg (Finset.sum_nonneg fun j _ => hA i j)
        (Finset.sum_nonneg fun j _ => hB i j))
    refine ⟨C, hC, fun R y hy ξ z t ht => ?_⟩
    obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hb hcb R y
    have hleft (i : Index) (s : ℝ) (hs : 0 ≤ s) :
        ‖integrated (dp a i) (dx (motionSymbol R y b) i) ξ z s‖ ≤
          (∑ j, A i j) * (s ^ N * convolutionEnvelope z) := by
      exact integrated_directional_motion_bound (directional_smooth ha (0,basis i))
        (directional_compact hca (0,basis i)) hb hcb R y ξ z s (basis.norm_eq_one i).le
        (ContinuousLinearMap.inl ℝ Space3 Space3) (fun v => by simp)
        (fun j => hAb i j R y hy ξ z s hs)
    have hright (i : Index) (s : ℝ) (hs : 0 ≤ s) :
        ‖integrated (dx a i) (dp (motionSymbol R y b) i) ξ z s‖ ≤
          (∑ j, B i j) * (s ^ N * convolutionEnvelope z) := by
      exact integrated_directional_motion_bound (directional_smooth ha (basis i,0))
        (directional_compact hca (basis i,0)) hb hcb R y ξ z s (basis.norm_eq_one i).le
        (ContinuousLinearMap.inr ℝ Space3 Space3) (fun v => by simp)
        (fun j => hBb i j R y hy ξ z s hs)
    have hDer (s : ℝ) := integrated_hasDerivAt ha hca hms hmc ξ z s
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := t) (C := C * (t ^ N * convolutionEnvelope z))
      (fun s _ => (hDer s).hasDerivWithinAt)
      (fun s hs => (norm_combination_le (fun i => hleft i s hs.1)
        (fun i => hright i s hs.1)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hs.1 hs.2.le _) (convolutionEnvelope_nonneg z)) hC))
      t ⟨ht, le_rfl⟩
    rw [integrated_zero ha hca hms hmc (hsep R y hy), sub_zero, sub_zero] at h
    exact h.trans_eq (by rw [pow_succ]; ring)

set_option maxHeartbeats 900000 in
/-- Arbitrary-order norm estimate uniform over all motions in a prescribed
family that separates the phase supports. The family is fixed across scales. -/
theorem weylPosition_separated_motion_norm_uniform (N : ℕ) {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {allowed : (Space3 ≃ₗᵢ[ℝ] Space3) → Space3 → Prop}
    (hsep : ∀ R y, allowed R y → Disjoint (tsupport a) (tsupport (motionSymbol R y b))) :
    ∃ C ≥ 0, ∀ R y, allowed R y → ∀ K > 0, ∀ T S : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T → HasPositionWeylKernel (motionSymbol R y b) K S →
      ‖T.comp S‖ ≤ C / K ^ N := by
  obtain ⟨D, hD, h⟩ := integrated_motion_decay N ha hca hb hcb hsep
  obtain ⟨A, L, hja⟩ := positionFourier_jet ha hca
  let I := ∫ z, convolutionEnvelope z
  let C := D * Real.pi ^ N * I
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hD (pow_nonneg Real.pi_pos.le _))
    (integral_nonneg convolutionEnvelope_nonneg)
  refine ⟨C, hC, fun R y hy K hK T S hT hS => ?_⟩
  obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hb hcb R y
  obtain ⟨B, M, hjb⟩ := positionFourier_jet hms hmc
  have hbound (p z : Space3) :
      ‖integratedProductKernel (positionFourier a) (positionFourier (motionSymbol R y b)) K (p,z)‖ ≤
        (D * Real.pi ^ N / K ^ N) * convolutionEnvelope z := by
    have heq : integratedProductKernel (positionFourier a) (positionFourier (motionSymbol R y b))
        K (p,z) = integrated a (motionSymbol R y b) (average K p z) z (Real.pi / K) := by
      unfold integratedProductKernel integrated
      exact integral_congr_ae (ae_of_all _ (productIntegrand_shifted hK p z))
    rw [heq]
    exact (h R y hy (average K p z) z (Real.pi / K) (div_nonneg Real.pi_pos.le hK.le)).trans_eq
      (by rw [div_pow]; ring)
  have hm := (momentumProduct_control hja hjb K).1
  have hi := convolutionEnvelope_integral.1.const_mul (D * Real.pi ^ N / K ^ N)
  let E := kernelOperator hm hi hbound
  have hE : ‖E‖ ≤ C / K ^ N := by
    refine (kernelOperator_norm hm hi hbound).trans_eq ?_
    rw [integral_const_mul]
    dsimp only [C, I]
    ring
  have hp : (momentumOperator hja K).comp (momentumOperator hjb K) = E := by
    ext w : 1
    apply ext_inner_right ℂ
    intro v
    rw [momentumOperator_comp_inner, kernelOperator_inner]
  refine (T.comp S).opNorm_le_bound (div_nonneg hC (pow_nonneg hK.le _)) fun w => ?_
  have he : (𝓕 ((T.comp S) w) : Spatial) = E (𝓕 w) := by
    rw [ContinuousLinearMap.comp_apply,
      weylFourier_intertwines ha hca hja hK hT,
      weylFourier_intertwines hms hmc hjb hK hS, ← hp, ContinuousLinearMap.comp_apply]
  calc
    ‖(T.comp S) w‖ = ‖(𝓕 ((T.comp S) w) : Spatial)‖ := (Lp.norm_fourier_eq _).symm
    _ = ‖E (𝓕 w)‖ := congrArg norm he
    _ ≤ C / K ^ N * ‖𝓕 w‖ := E.le_of_opNorm_le hE _
    _ = _ := by rw [Lp.norm_fourier_eq]

/-- Uniform cross-block estimate for the positive and conjugate Weyl families.
A single constant works for all rotations and all translations in the guard. -/
theorem weylPosition_motion_cross_norm_uniform (N : ℕ) {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    {r α β δ : ℝ} (hδ : 0 ≤ δ)
    (hsa : tsupport a ⊆ positivePhaseBox r α β δ)
    (hsb : tsupport b ⊆ positivePhaseBox r α β δ) :
    ∃ C ≥ 0, ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3), ‖y‖ * β ≤ δ →
      ∀ K > 0, ∀ T S : Spatial →L[ℂ] Spatial,
        HasPositionWeylKernel a K T →
        HasPositionWeylKernel (conjugateSymbol b) K S →
        ‖T.comp ((positionMotion R y).toContinuousLinearMap.comp S)‖ ≤ C / K ^ N := by
  obtain ⟨hbs, hbc⟩ := conjugateSymbol_smooth_compact hb hcb
  have hsep (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (hy : ‖y‖ * β ≤ δ) :
      Disjoint (tsupport a) (tsupport (motionSymbol R y (conjugateSymbol b))) := by
    rw [motionSymbol_tsupport, conjugateSymbol_tsupport]
    exact (phaseBoxes_separated hδ R y hy).mono hsa (preimage_mono (preimage_mono hsb))
  obtain ⟨C, hC, h⟩ := weylPosition_separated_motion_norm_uniform N ha hca hbs hbc
    (allowed := fun _ y => ‖y‖ * β ≤ δ) hsep
  refine ⟨C, hC, fun R y hy K hK T S hT hS => ?_⟩
  obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hbs hbc R y
  obtain ⟨S', hS'⟩ := weylPosition_kernel_exists hms hmc hK
  refine (T.comp ((positionMotion R y).toContinuousLinearMap.comp S)).opNorm_le_bound
    (div_nonneg hC (pow_nonneg hK.le _)) fun u => ?_
  change ‖T (positionMotion R y (S u))‖ ≤ C / K ^ N * ‖u‖
  rw [← weylPosition_motion_intertwines hbs hbc hK R y hS hS' u,
    ← (positionMotion R y).norm_map u]
  exact (T.comp S').le_of_opNorm_le (h R y hy K hK T S' hT hS') _

end QG.Scalar.Binding.PressureFillingWeylConjugateMotion
