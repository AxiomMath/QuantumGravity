import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaSpectrum
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularForm

/-! Comparison of the negative one-particle modular logarithms on the
installed screen and its actual Gaussian enlargement. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition
open QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory.Enlargement

open private areaEnclosureProjection_contract from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake
open private areaEnclosureProjection_split from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularMoment

/-- The exponential of the negative logarithm realizes the operator
associated with the Tomita form on its full graph. -/
def TomitaSpectralForm {H : Hilbert} (K : Spectrum H) (S : Set (H.E × H.E)) : Prop :=
  ∀ v w, Graph (K.mult (fun k => (Real.exp (-k) : ℂ))) v w ↔
    ∃ a, (v, a) ∈ S ∧ ∀ y b, (y, b) ∈ S → ⟪a, b⟫_ℂ = ⟪y, w⟫_ℂ

private theorem tomitaMate_norm_sq_le {H : Hilbert} {v w a : H.E}
    (h : ⟪a, a⟫_ℂ = ⟪v, w⟫_ℂ) : ‖a‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
  calc
    ‖a‖ ^ 2 = ‖⟪a, a⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    _ = ‖⟪v, w⟫_ℂ‖ := congrArg norm h
    _ ≤ _ := norm_inner_le_norm v w

private theorem highCut_tomitaMate {H : Hilbert} (K : Spectrum H)
    {S : Set (H.E × H.E)} (hForm : TomitaSpectralForm K S) (u : ℝ)
    (v : H.E) (hFix : K.P (Ioi u) v = v) :
    ∃ a, (v, a) ∈ S ∧ ‖a‖ ≤ Real.exp (-u / 2) * ‖v‖ := by
  let m : ℝ → ℂ := fun k => (Real.exp (-k) : ℂ)
  have hm : Measurable m := by unfold m; fun_prop
  have hBound (k : ℝ) : ‖(m * ind (Ioi u)) k‖ ≤ Real.exp (-u) := by
    by_cases hk : k ∈ Ioi u
    · have hk' : u < k := hk
      rw [Pi.mul_apply, show ind (Ioi u) k = 1 by simp [ind, hk], mul_one]
      change ‖(Real.exp (-k) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (neg_le_neg hk'.le)
    · rw [Pi.mul_apply, show ind (Ioi u) k = 0 by simp [ind, hk], mul_zero, norm_zero]
      exact Real.exp_nonneg _
  have hBB : IsBoundedBorel (m * ind (Ioi u)) :=
    ⟨hm.mul (indBB measurableSet_Ioi).1, Real.exp (-u), hBound⟩
  let w := K.bounded (m * ind (Ioi u)) v
  have hGraph : Graph (K.mult m) v w := by
    simpa only [boundedInd K measurableSet_Ioi, hFix] using
      multOnBounded K hm (indBB measurableSet_Ioi) hBB v
  obtain ⟨a, ha, hPair⟩ := (hForm v w).mp hGraph
  have hw : ‖w‖ ≤ Real.exp (-u) * ‖v‖ :=
    (K.bounded (m * ind (Ioi u))).le_of_opNorm_le
      (boundedNorm K hBB (Real.exp_nonneg _) hBound) v
  refine ⟨a, ha, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  calc
    ‖a‖ ^ 2 ≤ ‖v‖ * ‖w‖ := tomitaMate_norm_sq_le (hPair v a ha)
    _ ≤ ‖v‖ * (Real.exp (-u) * ‖v‖) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = (Real.exp (-u / 2) * ‖v‖) ^ 2 := by
      rw [mul_pow, pow_two (Real.exp (-u / 2)), ← Real.exp_add]
      rw [show -u / 2 + -u / 2 = -u by ring]
      ring

private theorem lowCut_norm_le_tomitaMate {H : Hilbert} (K : Spectrum H)
    {S : Set (H.E × H.E)} (hForm : TomitaSpectralForm K S) (q : ℝ)
    {v a : H.E} (ha : (v, a) ∈ S) :
    ‖K.P (Iic q) v‖ ≤ Real.exp (q / 2) * ‖a‖ := by
  let m : ℝ → ℂ := fun k => (Real.exp (-k) : ℂ)
  let g : ℝ → ℂ := (fun k => (Real.exp k : ℂ)) * ind (Iic q)
  let L := K.P (Iic q)
  let z := L v
  have hm : Measurable m := by unfold m; fun_prop
  have hBound (k : ℝ) : ‖g k‖ ≤ Real.exp q := by
    by_cases hk : k ∈ Iic q
    · have hk' : k ≤ q := hk
      rw [show g k = (Real.exp k : ℂ) by simp [g, ind, hk],
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr hk'
    · rw [show g k = 0 by simp [g, ind, hk], norm_zero]
      exact Real.exp_nonneg _
  have hMeas : Measurable (fun k : ℝ => (Real.exp k : ℂ)) := by fun_prop
  have hBB : IsBoundedBorel g :=
    ⟨hMeas.mul (indBB measurableSet_Iic).1, Real.exp q, hBound⟩
  have hProduct : m * g = ind (Iic q) := by
    ext k
    change (Real.exp (-k) : ℂ) * ((Real.exp k : ℂ) * ind (Iic q) k) = ind (Iic q) k
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hIdem : L * L = L := by
    dsimp [L]
    rw [← K.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hFix : L z = z := congrArg (fun T : Op H => T v) hIdem
  let y := K.bounded g z
  have hGraph : Graph (K.mult m) y z := by
    have hBB' : IsBoundedBorel (m * g) := hProduct ▸ indBB measurableSet_Iic
    have hFix' : K.P (Iic q) z = z := hFix
    simpa only [hProduct, boundedInd K measurableSet_Iic, hFix'] using
      multOnBounded K hm hBB hBB' z
  obtain ⟨b, hb, hPair⟩ := (hForm y z).mp hGraph
  have hy : ‖y‖ ≤ Real.exp q * ‖z‖ :=
    (K.bounded g).le_of_opNorm_le (boundedNorm K hBB (Real.exp_nonneg _) hBound) z
  have hbNorm : ‖b‖ ≤ Real.exp (q / 2) * ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      ‖b‖ ^ 2 ≤ ‖y‖ * ‖z‖ := tomitaMate_norm_sq_le (hPair y b hb)
      _ ≤ (Real.exp q * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ = (Real.exp (q / 2) * ‖z‖) ^ 2 := by
        rw [mul_pow, pow_two (Real.exp (q / 2)), ← Real.exp_add]
        rw [show q / 2 + q / 2 = q by ring]
        ring
  have hzInner : ⟪v, z⟫_ℂ = ⟪z, z⟫_ℂ := by
    calc
      ⟪v, z⟫_ℂ = ⟪v, L z⟫_ℂ := by rw [hFix]
      _ = ⟪L v, z⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right,
          (K.symm _ measurableSet_Iic).adjoint_eq]
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    ‖z‖ * ‖z‖ = ‖⟪z, z⟫_ℂ‖ := by
      rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ = ‖⟪b, a⟫_ℂ‖ := by rw [hPair v a ha, hzInner]
    _ ≤ ‖b‖ * ‖a‖ := norm_inner_le_norm b a
    _ ≤ (Real.exp (q / 2) * ‖z‖) * ‖a‖ :=
      mul_le_mul_of_nonneg_right hbNorm (norm_nonneg _)
    _ = ‖z‖ * (Real.exp (q / 2) * ‖a‖) := by ring

private theorem propagation_error_le {B α u w : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hu : 0 < u) (hw₀ : 0 ≤ w) (hw : w ≤ Real.exp (-u / 2)) :
    Real.exp B * (Real.exp (B / α) * (1 + w)) ^ (1 - α) * w ^ α ≤
      2 * Real.exp (B / α - α * u / 2) := by
  have hw₁ : w ≤ 1 := hw.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hSumBound : (1 + w) ^ (1 - α) ≤ 2 := calc
    _ ≤ (2 : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.mpr hα₁)
    _ ≤ _ := Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  rw [Real.mul_rpow (Real.exp_nonneg _) (by positivity), ← Real.exp_mul]
  calc
    _ ≤ Real.exp B * (Real.exp (B / α * (1 - α)) * 2) *
        Real.exp (-u / 2) ^ α :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hSumBound (Real.exp_nonneg _)) (Real.exp_nonneg _))
        (Real.rpow_le_rpow hw₀ hw hα.le) (Real.rpow_nonneg hw₀ _) (by positivity)
    _ = _ := by
      rw [← Real.exp_mul]
      calc
        _ = 2 * (Real.exp B * Real.exp (B / α * (1 - α)) *
            Real.exp (-u / 2 * α)) := by ring
        _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          field_simp
          ring

section Cartesian

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The original label-space graph has the checked physical logit law. -/
theorem screenInterval_tomitaSpectralForm (B : FlatInverse e H I) (t : ℝ) :
    TomitaSpectralForm (areaEnclosureLogitSpectrum B t) (tomitaGraph (screenInterval B t)) := by
  intro v w
  rw [screenInterval_tomitaGraph]
  exact areaEnclosureLogitSpectrum_exp_neg_iff_tomita_form B t v w

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem physical_enlarged_unitVector (B : FlatInverse e H I) (t R u : ℝ)
    (hR : 1 ≤ R) (hu : 0 < u) {A : ℝ} (hA : 0 ≤ A)
    (hProp : ComplexPropagation (screenInterval B t) (areaEnclosureScreenMomentum.P (Ioi R))
      (A * R) areaRadialPropagationExponent)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (hKR : TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)))
    (v : dialScreen) (hFix : KR.P (Ioi u) v = v) (hv : ‖v‖ = 1) :
    let α := areaRadialPropagationExponent
    ‖(areaEnclosureLogitSpectrum B t).P (Iic (α * u / 2)) v‖ ≤
      5 * Real.exp ((A / α) * R - α * u / 4) := by
  intro α
  have hα : 0 < α := areaRadialPropagationExponent_mem.1
  have hα₁ : α ≤ 1 := areaRadialPropagationExponent_mem.2.le
  let K := areaEnclosureLogitSpectrum B t
  let q := α * u / 2
  let L := K.P (Iic q)
  let β := A * R
  let E := Real.exp (β / α - α * u / 4)
  obtain ⟨w, hw, hwNorm⟩ := highCut_tomitaMate KR hKR u v hFix
  rw [hv, mul_one] at hwNorm
  obtain ⟨f, _, g, _, c₁, _, c₂, _, hDecomp, _, hInterval, _, hMate, hWhite⟩ :=
    tomitaGraph_split (E := areaEnclosureScreenHilbert.E) hα hα₁
      (highCut_contract areaEnclosureScreenMomentum R) (screenWhiteBand_isotropic R)
      hProp (screenWhiteBand_high_zero R) hw
  dsimp only at hMate hWhite
  rw [hv] at hMate hWhite
  have hError := propagation_error_le (B := β) hα hα₁ hu (norm_nonneg w) hwNorm
  have hMate' : ‖f - Complex.I • g‖ ≤ 2 * Real.exp (β / α - α * u / 2) :=
    hMate.trans hError
  have hExp : Real.exp (β / α - α * u / 2) ≤ E :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hα.le hu.le])
  have hw' : ‖w‖ ≤ E := hwNorm.trans (Real.exp_le_exp.mpr (by
    have hβ : 0 ≤ β / α := div_nonneg (mul_nonneg hA (zero_le_one.trans hR)) hα.le
    have hScale := mul_le_mul_of_nonneg_right hα₁ hu.le
    linarith only [hu, hβ, hScale]))
  have hWhite' : ‖c₁ + Complex.I • c₂‖ ≤ 3 * E :=
    hWhite.trans (calc
      _ ≤ E + 2 * E :=
        add_le_add hw' (hError.trans (mul_le_mul_of_nonneg_left hExp (by norm_num)))
      _ = _ := by ring)
  have hInterval' : ‖L (f + Complex.I • g)‖ ≤ 2 * E := calc
    _ ≤ Real.exp (q / 2) * ‖f - Complex.I • g‖ :=
      lowCut_norm_le_tomitaMate K (screenInterval_tomitaSpectralForm B t) q hInterval
    _ ≤ Real.exp (q / 2) * (2 * Real.exp (β / α - α * u / 2)) :=
      mul_le_mul_of_nonneg_left hMate' (Real.exp_nonneg _)
    _ = 2 * (Real.exp (q / 2) * Real.exp (β / α - α * u / 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [q]; ring
  change ‖L v‖ ≤ _
  calc
    ‖L v‖ ≤ ‖L (f + Complex.I • g)‖ + ‖L (c₁ + Complex.I • c₂)‖ := by
      rw [hDecomp, map_add]
      exact norm_add_le _ _
    _ ≤ 2 * E + 3 * E :=
      add_le_add hInterval' ((areaEnclosureProjection_contract K _ measurableSet_Iic).trans hWhite')
    _ = 5 * Real.exp ((A / α) * R - α * u / 4) := by
      rw [show (A / α) * R = β / α by dsimp [β]; ring]
      unfold E
      ring

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Tail comparison on the actual spectral measures. The constants are
uniform in the band radius, modular cutoff and input vector. -/
theorem physical_enlarged_modularTail (B : FlatInverse e H I) (t : ℝ) :
    let K := areaEnclosureLogitSpectrum B t
    let α := areaRadialPropagationExponent
    ∃ D > (0 : ℝ), ∀ R ≥ (1 : ℝ), ∀ (KR : Spectrum areaEnclosureScreenHilbert),
      TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) →
      ∀ (v : dialScreen) (u : ℝ), 0 < u →
        ‖KR.P (Ioi u) v‖ ≤ ‖K.P (Ioi (α * u / 2)) v‖ +
          min 1 (5 * Real.exp (D * R - α * u / 4)) * ‖v‖ := by
  intro K α
  obtain ⟨A, hA, hProp⟩ := screenInterval_complexPropagation B t
  have hα : 0 < α := areaRadialPropagationExponent_mem.1
  refine ⟨A / α, div_pos hA hα, fun R hR KR hKR v u hu => ?_⟩
  let q := α * u / 2
  let F := 5 * Real.exp ((A / α) * R - α * u / 4)
  let Q := KR.P (Ioi u)
  let L := K.P (Iic q)
  let U := K.P (Ioi q)
  have hProduct : ‖Q * L‖ ≤ F :=
    areaEnclosureProjectionProduct_of_unitVectors KR K u q (by dsimp [F]; positivity)
      (physical_enlarged_unitVector B t R u hR hu hA.le (hProp R hR) KR hKR)
  have hOne : ‖Q * L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖Q (L z)‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact (highCut_contract KR u (L z)).trans
      (areaEnclosureProjection_contract K z measurableSet_Iic)
  change ‖Q v‖ ≤ ‖U v‖ + min 1 F * ‖v‖
  calc
    _ = ‖Q (L v + U v)‖ := by rw [areaEnclosureProjection_split K q v]
    _ ≤ ‖Q (U v)‖ + ‖(Q * L) v‖ := by rw [add_comm, map_add]; exact norm_add_le _ _
    _ ≤ _ := add_le_add (highCut_contract KR u (U v))
      ((Q * L).le_of_opNorm_le (le_min hOne hProduct) v)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Integrated comparison with the installed physical momentum, uniform
in the band radius and all angular modes of the original screen. -/
theorem physical_enlarged_positiveMoment (B : FlatInverse e H I) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R ≥ (1 : ℝ), ∀ (KR : Spectrum areaEnclosureScreenHilbert),
      TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) →
      ∀ v : dialScreen,
        areaEnclosurePositiveMoment KR v ≤ ENNReal.ofReal M *
          (ENNReal.ofReal R * ENNReal.ofReal (‖v‖ ^ 2) +
            areaEnclosurePositiveMoment areaEnclosureScreenMomentum v) := by
  obtain ⟨D, hD, hTail⟩ := physical_enlarged_modularTail B t
  obtain ⟨C, hC, d, hd, a, ha, hLeak⟩ := areaEnclosureChiralScreen_projectionProduct B t
  obtain ⟨M, hM, hBound⟩ := areaEnclosure_positiveMoment_of_leakage
    (areaEnclosureLogitSpectrum B t) areaEnclosureScreenMomentum
    hC.le hd.le ha areaRadialPropagationExponent_mem.1 hD.le (by norm_num : (0 : ℝ) < 5) hLeak
  exact ⟨M, hM, fun R hR KR hKR v =>
    hBound KR R hR v (hTail R hR KR hKR v)⟩

set_option maxHeartbeats 1200000 in
/-- The exact Gaussian enlargement has a modular logarithm whose positive
tail and first moment obey the uniform physical momentum comparison. -/
theorem physical_enlargement_modularBounds (B : FlatInverse e H I) (t : ℝ) :
    let K := areaEnclosureLogitSpectrum B t
    let α := areaRadialPropagationExponent
    ∃ D > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ),
      ∃ KR : Spectrum areaEnclosureScreenHilbert,
        TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) ∧
        (∀ v : dialScreen, v ∈ (KR.mult (fun u => (Real.exp (-u/2) : ℂ))).domain ↔
          ∃ a, (v,a) ∈ tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) ∧
        (∀ v a r : dialScreen, (v,a) ∈ tomitaGraph (screenInterval B t ⊔ screenWhiteBand R) →
          Graph (KR.mult (fun u => (Real.exp (-u/2) : ℂ))) v r → ‖r‖ = ‖a‖) ∧
        (∀ (v : dialScreen) (u : ℝ), 0 < u →
          ‖KR.P (Ioi u) v‖ ≤ ‖K.P (Ioi (α * u / 2)) v‖ +
            min 1 (5 * Real.exp (D * R - α * u / 4)) * ‖v‖) ∧
        (∀ v : dialScreen,
          areaEnclosurePositiveMoment KR v ≤ ENNReal.ofReal M *
            (ENNReal.ofReal R * ENNReal.ofReal (‖v‖ ^ 2) +
              areaEnclosurePositiveMoment areaEnclosureScreenMomentum v)) := by
  dsimp only
  obtain ⟨D, hD, hTail⟩ := physical_enlarged_modularTail B t
  obtain ⟨M, hM, hMoment⟩ := physical_enlarged_positiveMoment B t
  refine ⟨D, hD, M, hM, fun R hR => ?_⟩
  obtain ⟨KR, hKR, hRoot, hNorm⟩ := physical_enlargement_logitSpectrum B t R hR
  exact ⟨KR, hKR, hRoot, hNorm, hTail R hR KR hKR, hMoment R hR KR hKR⟩

end Cartesian

end QG.Scalar.Laboratory.Enlargement
