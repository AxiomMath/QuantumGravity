import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleCurvature
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement

/-! The odd projection of the free Cartesian acceleration at a marked cone. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private freeMetricEntry freeMetricEntry_symm from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private derivative_freeMetricEntry_on_angularCurve from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularAcceleration
open private oddCurl_quadrupole_continuous from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private velocityAngular from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVelocity
open private oddScreenPolynomial oddScreenPolynomial_eq oddScreenPolynomial_smooth from
  QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphereDivergence
open private axis_decomposition from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngularProjection
open private quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

private def markedPoint (T r : ℝ) (n : Space3) : Four := (T-r,r • n)
private def generator (n : Space3) : Four := (-1,n)
private def oddVector (H : Harmonics) (j : Fin 5) : Space3 → Space3 :=
  oddCurl (H.atMode (oddQuadrupoleMode j))

private def metricRadialJet (c : Constants) (z : Amp) (T r : ℝ) (n : Space3) (l b : Axis) : ℝ :=
  fderiv ℝ (fun x => freeMetricEntry c z x l b) (markedPoint T r n) (generator n)

private def nullMetric (c : Constants) (z : Amp) (T r : ℝ) (n : Space3) : ℝ :=
  ∑ a : Axis, ∑ b : Axis, n a * n b * freeMetricEntry c z (markedPoint T r n) a b

private def freeCartesianAcceleration (c : Constants) (z : Amp) (T r : ℝ)
    (l : Axis) (n : Space3) : ℝ :=
  -(∑ b : Axis, n b * metricRadialJet c z T r n l b) +
    (∑ a : Axis, ∑ b : Axis, n a * n b * d4 (fun x => freeMetricEntry c z x a b)
      l.succ (markedPoint T r n)) / 2

private theorem markedPoint_smooth (T r : ℝ) : ContDiff ℝ 1 (markedPoint T r) :=
  contDiff_const.prodMk (contDiff_id.const_smul r)

private theorem generator_smooth : ContDiff ℝ 1 generator := contDiff_const.prodMk contDiff_id

private theorem entry_smooth (i : Axis) : ContDiff ℝ 1 (fun n : Space3 => n i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem metricRadialJet_smooth (c : Constants) {z : Amp} (hz : Annular z)
    (T r : ℝ) (l b : Axis) : ContDiff ℝ 1 (fun n => metricRadialJet c z T r n l b) :=
  (((freeMetricEntry_contDiff c hz l b 2).fderiv_right (m := 1) (by norm_num)).comp
    (markedPoint_smooth T r)).clm_apply generator_smooth

private theorem freeCartesianAcceleration_smooth (c : Constants) {z : Amp} (hz : Annular z)
    (T r : ℝ) (l : Axis) : ContDiff ℝ 1 (freeCartesianAcceleration c z T r l) := by
  unfold freeCartesianAcceleration
  apply ContDiff.add
  · exact (ContDiff.sum fun b _ => (entry_smooth b).mul
      (metricRadialJet_smooth c hz T r l b)).neg
  · exact (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      ((entry_smooth a).mul (entry_smooth b)).mul
        ((QG.Scalar.Geometry.Gauge.d4_smooth (freeMetricEntry_contDiff c hz a b 2) _).comp
          (markedPoint_smooth T r))).div_const _

private theorem freeCartesianAcceleration_angular (c : Constants) {z : Amp} (hz : Annular z)
    (T r : ℝ) (n X : Space3) (l : Axis) :
    fderiv ℝ (freeCartesianAcceleration c z T r l) n X =
      freeAngularAcceleration c z (markedPoint T r n) (generator n) n X r l := by
  let γ (s : ℝ) := n + s • X
  let P (s : ℝ) := markedPoint T r (γ s)
  let V (s : ℝ) := generator (γ s)
  have hγ : HasDerivAt γ X 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add n
  have hP : HasDerivAt P (0,r • X) 0 := (hasDerivAt_const 0 _).prodMk (hγ.const_smul r)
  have hV : HasDerivAt V (0,X) 0 := (hasDerivAt_const 0 _).prodMk hγ
  have hc (a : Axis) : HasDerivAt (fun s => γ s a) (X a) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h₁ := (HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun b _ =>
    (hc b).mul (derivative_freeMetricEntry_on_angularCurve (c := c) hz l b hP hV)).neg
  have h₂ := (HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun a _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun b _ =>
      ((hc a).mul (hc b)).mul (((QG.Scalar.Geometry.Gauge.d4_smooth
        (freeMetricEntry_contDiff c hz a b 2) l.succ).differentiable one_ne_zero (P 0))
          |>.hasFDerivAt.comp_hasDerivAt 0 hP)).div_const 2
  have h := ((freeCartesianAcceleration_smooth c hz T r l).differentiable one_ne_zero (γ 0))
    |>.hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : γ 0 = n := by simp [γ]
  convert h.unique (h₁.add h₂) using 1
  · rw [he]
  · simp only [freeAngularAcceleration, P, V, he, Function.comp_apply, Pi.mul_apply]

private theorem nullMetric_smooth (c : Constants) {z : Amp} (hz : Annular z) (T r : ℝ) :
    ContDiff ℝ 1 (nullMetric c z T r) := by
  unfold nullMetric
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    ((entry_smooth a).mul (entry_smooth b)).mul
      ((freeMetricEntry_contDiff c hz a b 1).comp (markedPoint_smooth T r))

private theorem nullMetric_angular (c : Constants) {z : Amp} (hz : Annular z) (T r : ℝ)
    (n X : Space3) :
    fderiv ℝ (nullMetric c z T r) n X =
      2 * (∑ l : Axis, ∑ b : Axis, X l * n b * freeMetricEntry c z (markedPoint T r n) l b) +
      r * (∑ l : Axis, X l * ∑ a : Axis, ∑ b : Axis, n a * n b *
        d4 (fun x => freeMetricEntry c z x a b) l.succ (markedPoint T r n)) := by
  let γ (s : ℝ) := n + s • X
  let P (s : ℝ) := markedPoint T r (γ s)
  let h := fun a b x => freeMetricEntry c z x a b
  have hn : γ 0 = n := by simp [γ]
  have hγ : HasDerivAt γ X 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add n
  have hP : HasDerivAt P (0,r • X) 0 := (hasDerivAt_const 0 _).prodMk (hγ.const_smul r)
  have hc (a : Axis) : HasDerivAt (fun s => γ s a) (X a) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun a _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun b _ =>
      ((hc a).mul (hc b)).mul (((freeMetricEntry_contDiff c hz a b 1).differentiable
        one_ne_zero (P 0)).hasFDerivAt.comp_hasDerivAt 0 hP)
  have hD := ((nullMetric_smooth c hz T r).differentiable one_ne_zero (γ 0))
    |>.hasFDerivAt.comp_hasDerivAt 0 hγ
  have he := hD.unique hd
  simp only [hn, P, Function.comp_apply, Pi.mul_apply] at he
  rw [he]
  let p := markedPoint T r n
  have hSpatial : ((0,r • X) : Four) = r • ∑ l : Axis, X l • unit4 l.succ := by
    rw [show ((0,r • X) : Four) = r • ((0,X) : Four) by simp [Prod.smul_mk]]
    congr 1
    apply Prod.ext
    · simp [unit4, Prod.fst_sum]
    · simpa [unit4, Prod.snd_sum] using (axis_decomposition X).symm
  have hSym :
      (∑ a : Axis, ∑ b : Axis, n a * X b * h a b (markedPoint T r n)) =
      ∑ a : Axis, ∑ b : Axis, X a * n b * h a b (markedPoint T r n) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [mul_comm (n b) (X a)]
      exact congrArg (fun u : ℝ => X a * n b * u) (freeMetricEntry_symm c hz _ b a)
  have hF (a b : Axis) : fderiv ℝ (h a b) p (0,r • X) =
      r * ∑ l : Axis, X l * d4 (h a b) l.succ p := by
    rw [hSpatial, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, d4]
  have hReorder :
      (∑ a : Axis, ∑ b : Axis, n a * n b * (r * ∑ l : Axis, X l * d4 (h a b) l.succ p)) =
      r * (∑ l : Axis, X l * ∑ a : Axis, ∑ b : Axis, n a * n b * d4 (h a b) l.succ p) := by
    simp_rw [Finset.mul_sum]
    rw [show (∑ a : Axis, ∑ b : Axis, ∑ l : Axis,
      n a * n b * (r * (X l * d4 (h a b) l.succ p))) =
      ∑ l : Axis, ∑ a : Axis, ∑ b : Axis,
      n a * n b * (r * (X l * d4 (h a b) l.succ p)) by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Axis))
          (f := fun b l => n _ * n b * (r * (X l * d4 (h _ b) l.succ p)))]
        exact Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  change (∑ a : Axis, ∑ b : Axis, ((X a * n b + n a * X b) * h a b p +
    n a * n b * fderiv ℝ (h a b) p (0,r • X))) = _
  simp only [hF, add_mul, Finset.sum_add_distrib]
  rw [hSym, hReorder]
  ring


private def mixedMetric (c : Constants) (H : Harmonics) (j : Fin 5) (z : Amp) (T : ℝ)
    (p : Angle × ℝ) : ℝ :=
  ∑ l : Axis, ∑ b : Axis, oddVector H j p.1.val l * p.1.val b *
    freeMetricEntry c z (markedPoint T p.2 p.1.val) l b

private def mixedMetricJet (c : Constants) (H : Harmonics) (j : Fin 5) (z : Amp) (T : ℝ)
    (p : Angle × ℝ) : ℝ :=
  ∑ l : Axis, ∑ b : Axis, oddVector H j p.1.val l * p.1.val b *
    metricRadialJet c z T p.2 p.1.val l b

private theorem sphereIntegrable {F : Space3 → ℝ} (hF : Continuous F) :
    Integrable (fun n : Angle => F n.val) solid := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  exact (hF.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem oddAcceleration_integral
    (c : Constants) (H : Harmonics) (j : Fin 5) {z : Amp} (hz : Annular z) (T : ℝ)
    {r : ℝ} (hr : 0 < r) :
    let A := fun n : Angle => ∑ i : Axis, ∑ l : Axis, tensorHarmonic H (oddQuadrupoleMode j) n.val i l *
      freeAngularAcceleration c z (markedPoint T r n.val) (generator n.val)
        n.val (screenAxis n.val i) r l
    Integrable A solid ∧ (∫ n : Angle, A n ∂solid) =
    (2 / Real.sqrt 12) * ((∫ n : Angle, mixedMetricJet c H j z T (n,r) ∂solid) +
      (∫ n : Angle, mixedMetric c H j z T (n,r) ∂solid) / r) := by
  intro R
  let F := freeCartesianAcceleration c z T r
  let S (n : Space3) := tensorHarmonic H (oddQuadrupoleMode j) n
  let X := oddVector H j
  let N := nullMetric c z T r
  let J : Angle → ℝ := fun n => mixedMetricJet c H j z T (n,r)
  let M : Angle → ℝ := fun n => mixedMetric c H j z T (n,r)
  let A (n : Angle) := ∑ l : Axis, X n.val l * F l n.val
  let G (n : Angle) := fderiv ℝ N n.val (X n.val)
  have hX : Continuous X := oddCurl_quadrupole_continuous H j
  have hGc : Continuous (fun n : Space3 => fderiv ℝ N n (X n)) :=
    ((nullMetric_smooth c hz T r).continuous_fderiv one_ne_zero).clm_apply hX
  have hG : Integrable G solid := sphereIntegrable hGc
  have hG0 : (∫ n, G n ∂solid) = 0 := by
    exact oddCurl_gradient_solid_integral (H.smooth 2 j 2) (nullMetric_smooth c hz T r)
  have hM : Integrable M solid := by
    refine sphereIntegrable (F := fun n => ∑ l : Axis, ∑ b : Axis, X n l * n b *
      freeMetricEntry c z (markedPoint T r n) l b) ?_
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
      ((((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp hX).mul (entry_smooth b).continuous).mul
        ((freeMetricEntry_contDiff c hz l b 1).continuous.comp (markedPoint_smooth T r).continuous))
  have hJ : Integrable J solid := by
    refine sphereIntegrable (F := fun n => ∑ l : Axis, ∑ b : Axis, X n l * n b *
      metricRadialJet c z T r n l b) ?_
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp hX).mul (entry_smooth b).continuous).mul
        (metricRadialJet_smooth c hz T r l b).continuous
  have hAl (l : Axis) : Integrable (fun n : Angle => X n.val l * F l n.val) solid :=
    sphereIntegrable (((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp hX).mul
      (freeCartesianAcceleration_smooth c hz T r l).continuous)
  have hA (n : Angle) : A n = -J n + (G n - 2 * M n) / (2*r) := by
    have hh := nullMetric_angular c hz T r n.val (X n.val)
    change G n = 2 * M n + r * _ at hh
    unfold A F freeCartesianAcceleration J mixedMetricJet
    simp_rw [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div, ← mul_assoc]
    field_simp [hr.ne']
    rw [hh]
    ring
  have hSA (l : Axis) : Integrable (fun n : Angle => ∑ i : Axis, S n.val i l *
      fderiv ℝ (F l) n.val (screenAxis n.val i)) solid := by
    let P (n : Space3) := oddScreenPolynomial ((2 : ℝ) • quadrupoleMatrix H j) n
    have he (n : Angle) : S n.val = (Real.sqrt 12)⁻¹ • P n.val :=
      oddScreenPolynomial_eq H j (mem_sphere_zero_iff_norm.mp n.property)
    simp_rw [he, Matrix.smul_apply, smul_eq_mul]
    refine sphereIntegrable (F := fun n => ∑ i : Axis, (Real.sqrt 12)⁻¹ * P n i l *
      fderiv ℝ (F l) n (screenAxis n i)) ?_
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (oddScreenPolynomial_smooth _ i l 1).continuous).mul
        (((freeCartesianAcceleration_smooth c hz T r l).continuous_fderiv one_ne_zero).clm_apply
          (continuous_const.sub ((entry_smooth i).continuous.smul continuous_id)))
  have hGreen :
      (∫ n : Angle, ∑ l : Axis, ∑ i : Axis, S n.val i l *
        fderiv ℝ (F l) n.val (screenAxis n.val i) ∂solid) =
      (-2 / Real.sqrt 12) * ∫ n, A n ∂solid := by
    rw [integral_finsetSum _ (fun l _ => hSA l), show (∫ n, A n ∂solid) =
      ∑ l : Axis, ∫ n : Angle, X n.val l * F l n.val ∂solid from
        integral_finsetSum _ (fun l _ => hAl l), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => oddQuadrupole_screenGreen H j l
      (fun n _ => (freeCartesianAcceleration_smooth c hz T r l).contDiffAt)
  have hRead : (∫ n, A n ∂solid) =
      -(∫ n, J n ∂solid) - (∫ n, M n ∂solid) / r := by
    have hN : Integrable (fun n => G n - 2 * M n) solid := hG.sub (hM.const_mul 2)
    have hNeg : Integrable (fun n => -J n) solid := hJ.neg
    have hDiv : Integrable (fun n => (G n - 2 * M n) / (2*r)) solid := hN.div_const _
    rw [integral_congr_ae (ae_of_all _ hA), integral_add hNeg hDiv,
      integral_neg, integral_div, integral_sub hG (hM.const_mul 2), hG0, integral_const_mul]
    field_simp [hr.ne']
    ring
  have hR (n : Angle) : R n = ∑ l : Axis, ∑ i : Axis, S n.val i l *
      fderiv ℝ (F l) n.val (screenAxis n.val i) := by
    unfold R
    simp_rw [← freeCartesianAcceleration_angular c hz T r]
    exact Finset.sum_comm
  refine ⟨(integrable_finsetSum _ fun l _ => hSA l).congr
    (ae_of_all _ fun n => (hR n).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hR), hGreen, hRead]
  ring


end QG.Scalar.Laboratory
