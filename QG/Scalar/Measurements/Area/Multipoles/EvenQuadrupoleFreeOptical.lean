import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleSolidAngle
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOddAcceleration
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleTangentialDivergence

/-! Identification of the free odd optical source with the radial master. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private solidAngle_integral_hasDerivAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleSolidAngle
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private oddVector oddAcceleration_integral markedPoint generator metricRadialJet mixedMetric
  mixedMetricJet from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOddAcceleration
open private oddCurl_quadrupole_continuous from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private velocityAngular from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVelocity
open private freePositionTT from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleFreeTT
open private oddQuadrupole_screenTangential from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
open private oddScreenPolynomial oddScreenPolynomial_eq oddScreenPolynomial_smooth from
  QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphereDivergence
open private quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

private theorem oddScreen_continuous (H : Harmonics) (j : Fin 5) (i l : Axis) :
    Continuous (fun n : Angle => tensorHarmonic H (oddQuadrupoleMode j) n.val i l) := by
  have he (n : Angle) := congrFun (congrFun
    (oddScreenPolynomial_eq H j (mem_sphere_zero_iff_norm.mp n.property)) i) l
  simp_rw [he, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.mul ((oddScreenPolynomial_smooth _ i l 1).continuous.comp continuous_subtype_val)

private theorem markedPoint_hasDerivAt (T : ℝ) (n : Space3) (r : ℝ) :
    HasDerivAt (fun t => markedPoint T t n) (generator n) r := by
  simpa only [markedPoint, generator, zero_sub, one_smul, Pi.sub_apply] using
    ((hasDerivAt_const r T).sub (hasDerivAt_id' r)).prodMk ((hasDerivAt_id' r).smul_const n)

private theorem metricEntry_marked_hasDerivAt (c : Constants) {z : Amp} (hz : Annular z)
    (T : ℝ) (n : Space3) (l b : Axis) (r : ℝ) :
    HasDerivAt (fun t => freeMetricEntry c z (markedPoint T t n) l b)
      (metricRadialJet c z T r n l b) r := by
  have h := (freeMetricEntry_contDiff c hz l b 1).differentiable one_ne_zero (markedPoint T r n)
  exact h.hasFDerivAt.comp_hasDerivAt r (markedPoint_hasDerivAt T n r)

private theorem metricRadialJet_marked_hasDerivAt (c : Constants) {z : Amp} (hz : Annular z)
    (T : ℝ) (n : Space3) (l b : Axis) (r : ℝ) :
    HasDerivAt (fun t => metricRadialJet c z T t n l b)
      (fderiv ℝ (fun x => fderiv ℝ (fun p => freeMetricEntry c z p l b) x (generator n))
        (markedPoint T r n) (generator n)) r := by
  let V (x : Four) := fderiv ℝ (fun p => freeMetricEntry c z p l b) x (generator n)
  have hV : ContDiff ℝ 1 V := ((freeMetricEntry_contDiff c hz l b 2).fderiv_right
    (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hV.differentiable one_ne_zero (markedPoint T r n)).hasFDerivAt.comp_hasDerivAt r
    (markedPoint_hasDerivAt T n r)

private theorem radialMetricIntegrals (c : Constants) {z : Amp} (hz : Annular z)
    (T : ℝ) (B : Angle → Axis → Axis → ℝ) (hB : ∀ l b, Continuous (fun n => B n l b))
    {r : ℝ} (hr : 0 < r) :
    let s := fun t => ∫ n : Angle, ∑ l : Axis, ∑ b : Axis, B n l b *
      freeMetricEntry c z (markedPoint T t n.val) l b ∂solid
    let s₁ := fun t => ∫ n : Angle, ∑ l : Axis, ∑ b : Axis, B n l b *
      metricRadialJet c z T t n.val l b ∂solid
    let s₂ := fun t => ∫ n : Angle, ∑ l : Axis, ∑ b : Axis, B n l b *
      fderiv ℝ (fun x => fderiv ℝ (fun p => freeMetricEntry c z p l b) x (generator n.val))
        (markedPoint T t n.val) (generator n.val) ∂solid
    HasDerivAt s (s₁ r) r ∧ HasDerivAt s₁ (s₂ r) r ∧
      Integrable (fun n : Angle => ∑ l : Axis, ∑ b : Axis, B n l b *
        metricRadialJet c z T r n.val l b) solid ∧
      Integrable (fun n : Angle => ∑ l : Axis, ∑ b : Axis, B n l b *
        fderiv ℝ (fun x => fderiv ℝ (fun p => freeMetricEntry c z p l b) x (generator n.val))
          (markedPoint T r n.val) (generator n.val)) solid := by
  intro s s₁ s₂
  let P (p : Angle × ℝ) := markedPoint T p.2 p.1.val
  let K (p : Angle × ℝ) := generator p.1.val
  have hP : Continuous P := (continuous_const.sub continuous_snd).prodMk
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hK : Continuous K := continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)
  let e (l b : Axis) (k : ℕ) := freeMetricEntry_contDiff c hz l b k
  let h (l b : Axis) := fun x => freeMetricEntry c z x l b
  have h₁ (l b : Axis) : Continuous (fun p => fderiv ℝ (h l b) (P p) (K p)) :=
    ((((e l b 1).continuous_fderiv one_ne_zero).comp hP).clm_apply hK)
  have h₂ (l b : Axis) : Continuous (fun p =>
      fderiv ℝ (fun x => fderiv ℝ (h l b) x (K p)) (P p) (K p)) := by
    let L := fderiv ℝ (h l b)
    have hL : ContDiff ℝ 1 L := (e l b 2).fderiv_right (by norm_num)
    have he (p : Angle × ℝ) :
        fderiv ℝ (fun x => fderiv ℝ (h l b) x (K p)) (P p) (K p) =
          fderiv ℝ L (P p) (K p) (K p) := by
      let E := ContinuousLinearMap.apply ℝ ℝ (K p)
      have hC := E.hasFDerivAt.comp (P p) (hL.differentiable one_ne_zero (P p)).hasFDerivAt
      change HasFDerivAt (fun x => fderiv ℝ (h l b) x (K p)) _ (P p) at hC
      rw [hC.fderiv]
      rfl
    simp_rw [he]
    exact ((((hL.continuous_fderiv one_ne_zero).comp hP).clm_apply hK).clm_apply hK)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact solidAngle_integral_hasDerivAt hr
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
        ((hB l b).comp continuous_fst).mul ((e l b 0).continuous.comp hP)).continuousOn
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
        ((hB l b).comp continuous_fst).mul (h₁ l b)).continuousOn
      (fun n t _ => HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun b _ =>
        (metricEntry_marked_hasDerivAt c hz T n.val l b t).const_mul (B n l b))
  · exact solidAngle_integral_hasDerivAt hr
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
        ((hB l b).comp continuous_fst).mul (h₁ l b)).continuousOn
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
        ((hB l b).comp continuous_fst).mul (h₂ l b)).continuousOn
      (fun n t _ => HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun b _ =>
        (metricRadialJet_marked_hasDerivAt c hz T n.val l b t).const_mul (B n l b))
  · let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hC : Continuous (fun n : Angle => ∑ l : Axis, ∑ b : Axis, B n l b *
        metricRadialJet c z T r n.val l b) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
        (hB l b).mul ((h₁ l b).comp (continuous_id.prodMk continuous_const))
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hC : Continuous (fun n : Angle => ∑ l : Axis, ∑ b : Axis, B n l b *
        fderiv ℝ (fun x => fderiv ℝ (fun p => freeMetricEntry c z p l b) x (generator n.val))
          (markedPoint T r n.val) (generator n.val)) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
        (hB l b).mul ((h₂ l b).comp (continuous_id.prodMk continuous_const))
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem oddFreeStrain_weighted_hasDerivAt
    (c : Constants) (H : Harmonics) (j : Fin 5) {z : Amp} (hz : Annular z)
    (T : ℝ) {s b : ℝ} (hs : 0 < s) (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0)
    {r : ℝ} (hr : 0 < r) :
    let f := fun t => oddQuadrupoleFreeStrain c H j z (T-t) t
    let q := fun t => oddQuadrupoleMixedPosition c H j z (T-t) t
    let G := fun t => t * oddQuadrupoleVelocityMaster c H j T z t
    DifferentiableAt ℝ G r ∧
      r^2 * deriv f r + (4 / Real.sqrt 12) * r * q r = deriv G r := by
  intro f q G
  let qr (t : ℝ) := deriv (oddQuadrupoleMixedPosition c H j z (T-t)) t
  let qt (t : ℝ) := oddQuadrupoleMixedVelocity c H j z (T-t) t
  obtain ⟨hq,hqt,hqr⟩ := oddQuadrupoleMixedCone_evolution c H j T hz hs hSupp hr
  let v (t : ℝ) := (-q r / r) * t
  have hv : HasDerivAt v (-q r / r) r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul (-q r / r)
  obtain ⟨_,hG,hLaw⟩ := oddQuadrupole_strainLaw_of_projectedEquations
    (q := q) (qₜ := qt) (qᵣ := qr) hr hqt hq hqr hv
  have hF := (((hasDerivAt_id' r).mul hqr).add (hq.const_mul 3)).neg.div_const (Real.sqrt 12)
  have hf : HasDerivAt f _ r := hF.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact oddQuadrupoleFreeStrain_eq_radial c H j (T-t) hz hs hSupp ht)
  have he : (fun t => t * (t^2 * qt t / Real.sqrt 12)) = G := by
    funext t
    change t * (t^2 * qt t / Real.sqrt 12) = t * (t^2 / Real.sqrt 12 * qt t)
    ring
  rw [he] at hG hLaw
  refine ⟨hG, ?_⟩
  rw [← hLaw, hf.deriv]
  have hσ := (((((hasDerivAt_id' r).mul hqr).add (hq.const_mul 3)).add
    (hv.const_mul 4)).neg).div_const (Real.sqrt 12)
  change HasDerivAt (fun x => -(x * qr x + 3 * q x + 4 * v x) / Real.sqrt 12) _ r at hσ
  rw [hσ.deriv]
  field_simp [hr.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)]
  ring


/-- The averaged odd optical curvature of a free annular wave is the second
radial derivative of its radius-weighted master, with the physical κ normalization. -/
theorem oddQuadrupole_master_hasSecondDerivative
    (c : Constants) (H : Harmonics) (j : Fin 5) {z : Amp} (hz : Annular z)
    (T : ℝ) {s b : ℝ} (hs : 0 < s) (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0)
    {r : ℝ} (hr : 0 < r) :
    let G := fun t => t * oddQuadrupoleVelocityMaster c H j T z t
    DifferentiableAt ℝ G r ∧
      HasDerivAt (deriv G) ((∫ n : Angle, r^2 *
        screenOpticalCurvature c z (markedPoint T r n.val) (generator n.val) n.val
          (tensorHarmonic H (oddQuadrupoleMode j) n.val) ∂solid) / c.kappa) r := by
  intro G
  let S (n : Angle) := tensorHarmonic H (oddQuadrupoleMode j) n.val
  let X (n : Angle) := oddVector H j n.val
  let Q₀ (t : ℝ) (n : Angle) := ∑ i : Axis, ∑ l : Axis, S n i l *
    freeMetricEntry c z (markedPoint T t n.val) i l
  let Q₁ (t : ℝ) (n : Angle) := ∑ i : Axis, ∑ l : Axis, S n i l *
    metricRadialJet c z T t n.val i l
  let Q₂ (t : ℝ) (n : Angle) := ∑ i : Axis, ∑ l : Axis, S n i l *
    fderiv ℝ (fun x => fderiv ℝ (fun p => freeMetricEntry c z p i l) x (generator n.val))
      (markedPoint T t n.val) (generator n.val)
  let A (n : Angle) := ∑ i : Axis, ∑ l : Axis, S n i l *
    freeAngularAcceleration c z (markedPoint T r n.val) (generator n.val)
      n.val (screenAxis n.val i) r l
  let M (t : ℝ) := ∫ n : Angle, mixedMetric c H j z T (n,t) ∂solid
  let M₁ (t : ℝ) := ∫ n : Angle, mixedMetricJet c H j z T (n,t) ∂solid
  let f (t : ℝ) := oddQuadrupoleFreeStrain c H j z (T-t) t
  let q (t : ℝ) := oddQuadrupoleMixedPosition c H j z (T-t) t
  have hQ (t : ℝ) :
      (∫ n : Angle, Q₀ t n ∂solid) = c.kappa * f t := by
    unfold f oddQuadrupoleFreeStrain
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun n => ?_
    simp only [Q₀, dot3, Matrix.of_apply, freePositionTT,
      markedPoint, freeMetricEntry, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hM (t : ℝ) : M t = c.kappa * q t := by
    unfold M q oddQuadrupoleMixedPosition
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun n => ?_
    simp only [mixedMetric, oddVector, velocityAngular, freeMetricEntry, markedPoint, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hJet (t : ℝ) (ht : 0 < t) :=
    radialMetricIntegrals c hz T S (oddScreen_continuous H j) ht
  have hMd : HasDerivAt M (M₁ r) r := by
    have hX (i : Axis) : Continuous (fun n : Angle => X n i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((oddCurl_quadrupole_continuous H j).comp continuous_subtype_val)
    exact (radialMetricIntegrals c hz T (fun n i l => X n i * n.val l)
      (fun i l => (hX i).mul ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
        continuous_subtype_val)) hr).1
  have hScale (t : ℝ) (ht : 0 < t) :
      (∫ n : Angle, Q₁ t n ∂solid) = c.kappa * deriv f t := by
    have hEq : (fun t => ∫ n : Angle, Q₀ t n ∂solid) = fun t => c.kappa * f t := funext hQ
    have h := (hJet t ht).1
    change HasDerivAt (fun t => ∫ n : Angle, Q₀ t n ∂solid) _ t at h
    rw [hEq] at h
    have hk := (QG.Geometry.kappa_pos c).ne'
    have hd := h.div_const c.kappa
    have he : (fun t => c.kappa * f t / c.kappa) = f := by
      funext t
      field_simp [hk]
    rw [he] at hd
    rw [hd.deriv]
    field_simp [hk]
    rfl
  have hOpt (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ G t ∧
      t^2 * deriv f t + (4 / Real.sqrt 12) * t * q t = deriv G t :=
    oddFreeStrain_weighted_hasDerivAt c H j hz T hs hSupp ht
  have hEq : (fun t => t^2 * (∫ n : Angle, Q₁ t n ∂solid) +
      (4 / Real.sqrt 12) * (t * M t)) =ᶠ[𝓝 r] fun t => c.kappa * deriv G t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [hScale t ht, hM t, ← (hOpt t ht).2]
    ring
  have hA := oddAcceleration_integral c H j hz T hr
  change Integrable A solid ∧ (∫ n, A n ∂solid) =
    (2 / Real.sqrt 12) * (M₁ r + M r / r) at hA
  have hR (n : Angle) :
      r^2 * Q₂ r n + 2 * r * (Q₁ r n + A n) =
        r^2 * screenOpticalCurvature c z (markedPoint T r n.val) (generator n.val) n.val (S n) := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    obtain ⟨hS,hP,_⟩ := oddQuadrupole_screenTangential H j hn
    simpa only [Q₂,Q₁,A,metricRadialJet, ← Finset.sum_add_distrib, ← mul_add] using
      screenOpticalDerivative_eq_curvature c hz (markedPoint T r n.val) (generator n.val)
        hn r hS hP
  have hC := integral_congr_ae (ae_of_all solid hR)
  have hi₁ : Integrable (Q₁ r) solid := (hJet r hr).2.2.1
  have hi₂ : Integrable (Q₂ r) solid := (hJet r hr).2.2.2
  have hSum : Integrable (fun n => Q₁ r n + A n) solid := hi₁.add hA.1
  rw [integral_add (hi₂.const_mul (r^2)) (hSum.const_mul (2*r)),
    integral_const_mul, integral_const_mul, integral_add hi₁ hA.1, hA.2] at hC
  have hd := ((((hasDerivAt_id' r).pow 2).mul (hJet r hr).2.1).add
    (((hasDerivAt_id' r).mul hMd).const_mul (4 / Real.sqrt 12))).congr_of_eventuallyEq hEq.symm
  refine ⟨(hOpt r hr).1, ?_⟩
  have hk := (QG.Geometry.kappa_pos c).ne'
  have he : (fun t => c.kappa * deriv G t / c.kappa) =ᶠ[𝓝 r] deriv G :=
    Filter.Eventually.of_forall fun t => by field_simp [hk]
  apply ((hd.div_const c.kappa).congr_of_eventuallyEq he.symm).congr_deriv
  rw [← hC]
  congr 1
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply]
  field_simp [hr.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)]
  ring


end QG.Scalar.Laboratory
