import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWidth
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayFlow

/-! A common signed interval for the autonomous spray and its Gaussian width. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Matrix Metric Set QG.Scalar.Laboratory
open scoped Matrix ContDiff Matrix.Norms.Elementwise

open private grazingWidth_positive_near_start
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWidth
open private gaussianSymmetricPart gaussianSymmetricPart_transpose gaussianSymmetricPart_eq
  grazingGaussianRate_transpose gaussianEntry from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

set_option autoImplicit false
set_option maxHeartbeats 1100000

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- The flow and its symmetric Gaussian width obey common bounds on a single
signed interval for every launch in the compact set. -/
theorem pilotGrazingSignedWidth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : E → E} (hf : ContDiffOn ℝ 1 f U)
    {A B C : E → Mat}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U)
    (hAs : ∀ x ∈ U, (A x)ᵀ = A x) (hCs : ∀ x ∈ U, (C x)ᵀ = C x) :
    ∃ T > (0:ℝ), ∃ R ≥ (1:ℝ), ∀ q ∈ K,
      ∃ (u : ℝ → E) (Z : ℝ → Mat), u 0 = q ∧ Z 0 = Complex.I • 1 ∧
      ∀ t ∈ Icc (-T) T, u t ∈ U ∧ HasDerivAt u (f (u t)) t ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖B (u t) i j‖ ≤ R ∧ ‖C (u t) i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
        (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A (u t)) (B (u t)) (C (u t)) (Z t) i j) t) ∧
        (∀ v, (1/2:ℝ)*‖v‖^2 ≤ grazingGaussianImag (Z t) v) := by
  let z₀ : Mat := Complex.I • 1
  let M (x : E) := max ‖B x‖ ‖C x‖
  have hM : ContinuousOn M U := hB.continuousOn.norm.sup' hC.continuousOn.norm
  obtain ⟨b, hb⟩ := hK.bddAbove_image (hM.mono hKU)
  let R := max (max 1 b) ‖z₀‖ + 1
  have hR : 1 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans
    (le_add_of_nonneg_right zero_le_one))
  have hbR : b < R := ((le_max_right (1:ℝ) b).trans (le_max_left _ _)).trans_lt
    (lt_add_of_pos_right _ zero_lt_one)
  have hzR : ‖z₀‖ < R := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨V, hV, hV₀, hPositive⟩ := grazingWidth_positive_near_start (ι := Fin 3)
  let S := E × Mat
  let D : Set S := (U ∩ M ⁻¹' Iio R) ×ˢ (V ∩ ball 0 R)
  have hD : IsOpen D :=
    (hM.isOpen_inter_preimage hU isOpen_Iio).prod (hV.inter isOpen_ball)
  have hInside : K ×ˢ ({z₀} : Set Mat) ⊆ D := by
    rintro ⟨q, z⟩ ⟨hq, hz⟩
    change z = z₀ at hz
    subst z
    exact ⟨⟨hKU hq, (hb ⟨q, hq, rfl⟩).trans_lt hbR⟩,
      hV₀, mem_ball_zero_iff.mpr hzR⟩
  let rate (p : S) :=
    grazingGaussianRate (A p.1) (B p.1) (C p.1) (gaussianSymmetricPart p.2)
  let field (p : S) : S := (f p.1, rate p)
  have hBase : ∀ p ∈ D, p.1 ∈ U := fun _ hp => hp.1.1
  have hRate : ContDiffOn ℝ ∞ rate D := by
    have hEntry {F : E → Mat} (hF : ContDiffOn ℝ ∞ F U) (i j : Fin 3) :
        ContDiffOn ℝ ∞ (fun p : S => F p.1 i j) D :=
      (gaussianEntry i j).contDiff.comp_contDiffOn (hF.comp contDiffOn_fst hBase)
    have hZ (i j : Fin 3) :
        ContDiffOn ℝ ∞ (fun p : S => gaussianSymmetricPart p.2 i j) D := by
      change ContDiffOn ℝ ∞ (fun p : S => (2:ℂ)⁻¹ * (p.2 i j + p.2 j i)) D
      exact contDiffOn_const.mul (((gaussianEntry i j).contDiff.comp_contDiffOn contDiffOn_snd).add
        ((gaussianEntry j i).contDiff.comp_contDiffOn contDiffOn_snd))
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    simp only [rate, grazingGaussianRate, Matrix.neg_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    exact (((hEntry hA i j).add (ContDiffOn.sum fun k _ => (hEntry hB i k).mul (hZ k j))).add
      (ContDiffOn.sum fun k _ => (hZ i k).mul (hEntry hB j k))).add
      (ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ => (hZ i l).mul (hEntry hC l k)).mul
        (hZ k j)) |>.neg
  have hField : ContDiffOn ℝ 1 field D :=
    (hf.comp contDiffOn_fst hBase).prodMk (hRate.of_le (by simp))
  obtain ⟨ε,hε,hFlow⟩ := pilotCompact_localFlow hD
    (hK.prod isCompact_singleton) hInside hField
  refine ⟨ε / 2, half_pos hε, R, hR, fun q hq => ?_⟩
  obtain ⟨w, hw₀, hw⟩ := hFlow (q, z₀) ⟨hq, rfl⟩ (q, z₀) (mem_ball_self hε)
  let u (t : ℝ) := (w t).1
  let Z (t : ℝ) := (w t).2
  have hZ₀ : Z 0 = z₀ := congrArg Prod.snd hw₀
  have hURaw (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : HasDerivAt u (f (u t)) t := (hw t ht).2.fst
  have hZRaw (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (i j : Fin 3) :
      HasDerivAt (fun s => Z s i j) (rate (w t) i j) t :=
    (gaussianEntry i j).hasFDerivAt.comp_hasDerivAt t (hw t ht).2.snd
  have hSym (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : (Z t)ᵀ = Z t := by
    ext i j
    let skew : ℝ → ℂ := (fun s => Z s j i) - (fun s => Z s i j)
    have hSkew (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : HasDerivAt skew 0 s := by
      have hu : u s ∈ U := hBase (w s) (hw s hs).1
      have hRateSym : (rate (w s))ᵀ = rate (w s) :=
        grazingGaussianRate_transpose (hAs (u s) hu) (hCs (u s) hu)
          (gaussianSymmetricPart_transpose (Z s))
      have hEqual : rate (w s) j i = rate (w s) i j :=
        congrFun (congrFun hRateSym i) j
      simpa only [hEqual, sub_self] using (hZRaw s hs j i).sub (hZRaw s hs i j)
    have hConst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-ε) ε).isPreconnected
      (fun s hs => (hSkew s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hSkew s hs).deriv) ht ⟨neg_lt_zero.mpr hε, hε⟩
    have hZero : skew 0 = 0 := by
      have hInitialSym : z₀ᵀ = z₀ := by simp [z₀]
      change Z 0 j i - Z 0 i j = 0
      rw [hZ₀, sub_eq_zero]
      exact congrFun (congrFun hInitialSym i) j
    exact sub_eq_zero.mp (hConst.trans hZero)
  refine ⟨u, Z, congrArg Prod.fst hw₀, hZ₀, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (-ε) ε :=
    ⟨(neg_lt_neg (half_lt_self hε)).trans_le ht.1, ht.2.trans_lt (half_lt_self hε)⟩
  have hStay : (u t ∈ U ∧ M (u t) < R) ∧ (Z t ∈ V ∧ Z t ∈ ball 0 R) := (hw t ht').1
  have hSymt := hSym t ht'
  refine ⟨hStay.1.1, hURaw t ht', hSymt, fun i j => ?_, fun i j => ?_, hPositive (Z t) hStay.2.1⟩
  · exact ⟨(norm_entry_le_entrywise_sup_norm (B (u t))).trans
        ((le_max_left _ _).trans hStay.1.2.le),
      (norm_entry_le_entrywise_sup_norm (C (u t))).trans
        ((le_max_right _ _).trans hStay.1.2.le),
      (norm_entry_le_entrywise_sup_norm (Z t)).trans (mem_ball_zero_iff.mp hStay.2.2).le⟩
  · have h := hZRaw t ht' i j
    change HasDerivAt (fun s => Z s i j)
      (grazingGaussianRate (A (u t)) (B (u t)) (C (u t)) (gaussianSymmetricPart (Z t)) i j) t at h
    rwa [gaussianSymmetricPart_eq hSymt] at h

end QG.Scalar.Measurements.Stations
