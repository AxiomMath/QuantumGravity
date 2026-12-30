import QG.Scalar.Fields.Slices.TranslatedCompactLoad
import QG.Scalar.Fields.Slices.SliceCompactLoad
import QG.Scalar.Geometry.Flow.JointFields
import QG.Scalar.Geometry.Dirichlet.TranslationLaw

/-! Translation of the actual compact-source observation on the stationary graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology ContDiff ComplexConjugate Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

private abbrev SpatialValue := Space3 →ᵇ ℝ

private def reducedSliceMetric {c : Constants} (B : StationaryEnergy c)
    (i j : Index) (q : Phase) : SpatialValue :=
  assembledSlice c (q,B.w q) i j

private theorem reducedSliceMetric_contDiffAt {c : Constants} (B : StationaryEnergy c)
    (i j : Index) {q : Phase} (hq : q ∈ Metric.ball 0 B.radius) :
    ContDiffAt ℝ ∞ (reducedSliceMetric B i j) q :=
  (assembledSlice_contDiff c i j).contDiffAt.comp q
    (contDiffAt_id.prodMk (B.graph_analytic q hq).contDiffAt)

private def chartSliceObservation {c : Constants} (B : StationaryEnergy c)
    (M : Index → Index → SpatialValue →L[ℝ] ℝ) (S : SpatialValue →L[ℝ] ℝ) (q : Phase) : ℝ :=
  (∑ i, ∑ j, M i j (reducedSliceMetric B i j q)) + S (strongReadingScalar q)

private def chartSliceReducedLoad {c : Constants} (B : StationaryEnergy c)
    (M : Index → Index → SpatialValue →L[ℝ] ℝ) (S : SpatialValue →L[ℝ] ℝ) (q : Phase) :
    Phase →L[ℝ] ℝ :=
  (∑ i, ∑ j, (M i j).comp (fderiv ℝ (reducedSliceMetric B i j) q)) +
    S.comp strongReadingScalar

private theorem chartSliceObservation_hasDerivAt {c : Constants} (B : StationaryEnergy c)
    (M : Index → Index → SpatialValue →L[ℝ] ℝ) (S : SpatialValue →L[ℝ] ℝ)
    {q : Phase} (hq : q ∈ Metric.ball 0 B.radius) {u : ℝ → Phase} {v : Phase}
    (hu : HasDerivAt u v 0) (hu0 : u 0 = q) :
    HasDerivAt (fun s => chartSliceObservation B M S (u s))
      (chartSliceReducedLoad B M S q v) 0 := by
  have hM (i j : Index) :
      HasDerivAt (fun s => M i j (reducedSliceMetric B i j (u s)))
        (M i j (fderiv ℝ (reducedSliceMetric B i j) q v)) 0 := by
    have h := (reducedSliceMetric_contDiffAt B i j hq).differentiableAt (by simp)
    exact (M i j).hasFDerivAt.comp_hasDerivAt 0
      (h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hu hu0.symm)
  have hS : HasDerivAt (fun s => S (strongReadingScalar (u s))) (S (strongReadingScalar v)) 0 :=
    (S.comp strongReadingScalar).hasFDerivAt.comp_hasDerivAt 0 hu
  simpa only [chartSliceObservation, chartSliceReducedLoad, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply] using
      ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hM i j).fun_add hS)

private theorem chartSliceReducedLoad_contDiffOn {c : Constants} (B : StationaryEnergy c)
    {U : Set ScalarModel.Four} {q : ScalarModel.Four → Phase}
    (hq : ContDiffOn ℝ ∞ q U) (hB : ∀ p ∈ U, q p ∈ Metric.ball 0 B.radius)
    {M : Index → Index → ScalarModel.Four → SpatialValue →L[ℝ] ℝ} {S : ScalarModel.Four → SpatialValue →L[ℝ] ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (M i j) U) (hS : ContDiffOn ℝ ∞ S U) :
    ContDiffOn ℝ ∞ (fun p => chartSliceReducedLoad B (fun i j => M i j p) (S p) (q p)) U := by
  have hD (i j : Index) : ContDiffOn ℝ ∞
      (fun p => fderiv ℝ (reducedSliceMetric B i j) (q p)) U := by
    intro p hp
    have h := (reducedSliceMetric_contDiffAt B i j (hB p hp)).fderiv_right (m := ∞) (by simp)
    exact h.comp_contDiffWithinAt p (hq p hp)
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (hM i j).clm_comp (hD i j)).add (hS.clm_comp contDiffOn_const)

private theorem compactSource_global_smooth {I : Set ℝ} {g : Metric4} {φ : Function4} {J : Source}
    (hI : IsOpen I) (hJ : CompleteSource g φ I J) {w : ScalarModel.Four → ℝ}
    (hw : ContDiffOn ℝ ∞ w (I ×ˢ univ)) (hzero : ∀ p ∉ locus J, w p = 0) :
    ContDiff ℝ ∞ w := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 ∈ I
  · have hp' : p ∈ I ×ˢ (univ : Set Space3) := ⟨hp,mem_univ _⟩
    exact (hw p hp').contDiffAt ((hI.prod isOpen_univ).mem_nhds hp')
  · have hpK : p ∈ (locus J)ᶜ := fun h => hp (hJ.2.2.2.1 (mem_image_of_mem Prod.fst h))
    have hK : IsClosed (locus J) := (hJ.1.1.union hJ.2.1).isClosed
    have hN : ∀ᶠ q in 𝓝 p, q ∉ locus J := hK.isOpen_compl.mem_nhds hpK
    exact contDiffAt_const.congr_of_eventuallyEq (hN.mono hzero)

private theorem reducedSlice_lift_translate {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (r s : Space3) :
    liftMetric c (DS.translate r y) (B.lift (DS.translate r y)) s =
      liftMetric c y (B.lift y) (s-r) := by
  have hp (i : Component) : position (DS.translate r y) i s = position y i (s-r) := by
    simpa only [neg_neg, sub_eq_add_neg] using position_translate_neg y i (-r) s
  have hb : B.lift (DS.translate r y) = shiftAuxFields (-r) (B.lift y) := by
    change realizeAux (B.w (coordinates 2 (DS.translate r y))) = _
    rw [← neg_neg r, B.graph_translate hy, realizeAux_shift, neg_neg]
    rfl
  simp only [liftMetric, spatialMetric, hb, shiftAuxFields, hp, sub_eq_add_neg]

private theorem sliceTranslate_add_smul (r : Space3) (y v : Amp) (s : ℝ) :
    DS.translate r (y + s • v) = DS.translate r y + s • DS.translate r v := by
  funext k i
  simp only [DS.translate, Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem sliceTranslated_inBall {r : ℝ} {y : Amp} (hy : inBall r y) (v : Space3) :
    inBall r (DS.translate v y) :=
  ⟨X_translate hy.1 _, by rw [xNorm_translate]; exact hy.2⟩

/-- Reconstruct the reduced compact-source load on the actual stationary
graph, together with its jointly smooth translated family. -/
theorem physicalSlice_reduced_load_orbit {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hI : IsOpen I)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift y I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I)
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ I J) :
    ∃ L : ScalarModel.Four → Phase →L[ℝ] ℝ, ContDiffOn ℝ ∞ L (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ r : Space3, ∀ v, SmoothEnergy v →
        L (t,r) (coordinates 2 (DS.translate r v)) = L (t,0) (coordinates 2 v)) ∧
      (∀ t ∉ Prod.fst '' locus J, L (t,0) = 0) ∧
      (∀ t ∈ I, ∀ v : Amp, SmoothEnergy v →
        HasDerivAt (fun s : ℝ => ∫ r,
          (contract (J.1 (t,r)) (liftMetric c (y t + s • v) (B.lift (y t + s • v)) r) +
            J.2 (t,r) * position (y t + s • v) sc r) *
              massElement (liftMetric c (y t) (B.lift (y t)) r))
          (L (t,0) (coordinates 2 v)) 0) := by
  let K := Prod.snd '' locus J
  let ρ (p : ScalarModel.Four) := massElement (liftMetric c (y p.1) (B.lift (y p.1)) p.2)
  let A (i j : Index) (p : ScalarModel.Four) := J.1 p i j * ρ p
  let b (p : ScalarModel.Four) := J.2 p * ρ p
  have hK : IsCompact K := (hJ.1.1.union hJ.2.1).image continuous_snd
  have hρ : ContDiffOn ℝ ∞ ρ (I ×ˢ univ) := sliceDensity_contDiffOn B hfields hy
  have hAz (i j : Index) (p : ScalarModel.Four) (hp : p ∉ locus J) : A i j p = 0 := by
    simp only [A, (source_off_locus hp).1, Matrix.zero_apply, zero_mul]
  have hbz (p : ScalarModel.Four) (hp : p ∉ locus J) : b p = 0 := by
    simp only [b, (source_off_locus hp).2, zero_mul]
  have hA (i j : Index) : ContDiff ℝ ∞ (A i j) := by
    apply compactSource_global_smooth hI hJ _ (hAz i j)
    let E : Tensor →L[ℝ] ℝ :=
      ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
    exact (E.contDiff.comp (contDiff_infty.mpr hJ.1.2.1)).contDiffOn.mul hρ
  have hb : ContDiff ℝ ∞ b :=
    compactSource_global_smooth hI hJ ((contDiff_infty.mpr hJ.2.2.1).contDiffOn.mul hρ) hbz
  have hAzK (i j : Index) (t : ℝ) (r : Space3) (hr : r ∉ K) : A i j (t,r) = 0 :=
    hAz i j _ (fun h => hr (mem_image_of_mem Prod.snd h))
  have hbzK (t : ℝ) (r : Space3) (hr : r ∉ K) : b (t,r) = 0 :=
    hbz _ (fun h => hr (mem_image_of_mem Prod.snd h))
  let M (i j : Index) (p : ScalarModel.Four) := translatedCompactLoad (hA i j) hK p
  let S (p : ScalarModel.Four) := translatedCompactLoad hb hK p
  let q (p : ScalarModel.Four) := coordinates 2 (DS.translate p.2 (y p.1))
  let F (p : ScalarModel.Four) (Q : Phase) := chartSliceObservation B (fun i j => M i j p) (S p) Q
  let L (p : ScalarModel.Four) := chartSliceReducedLoad B (fun i j => M i j p) (S p) (q p)
  have hq : ContDiffOn ℝ ∞ q (I ×ˢ univ) := contDiffOn_joint_translate (fun t ht => (hy t ht).2) hcoords 2
  have hqB (p : ScalarModel.Four) (ht : p.1 ∈ I) : q p ∈ Metric.ball 0 B.radius :=
    reading_coordinates_ball B (sliceTranslated_inBall (hy p.1 ht).1 p.2)
  have hM (i j : Index) : ContDiff ℝ ∞ (M i j) :=
    translatedCompactLoad_contDiff (hA i j) hK (hAzK i j)
  have hS : ContDiff ℝ ∞ S := translatedCompactLoad_contDiff hb hK hbzK
  have hDeriv (p : ScalarModel.Four) (ht : p.1 ∈ I) {v : Amp} (hv : SmoothEnergy v) :
      HasDerivAt (fun s : ℝ => F p (coordinates 2 (DS.translate p.2 (y p.1) + s • v)))
        (L p (coordinates 2 v)) 0 := by
    let line (s : ℝ) := q p + s • coordinates 2 v
    have hline : HasDerivAt line (coordinates 2 v) 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 v)).const_add (q p))
    have h0 : line 0 = q p := by simp [line]
    have he (s : ℝ) : coordinates 2 (DS.translate p.2 (y p.1) + s • v) = line s := by
      rw [coordinates_add (X_translate (hy p.1 ht).1.1 _) (x_smul s (hv 2)), coordinates_smul s (hv 2)]
    simp_rw [he]
    exact chartSliceObservation_hasDerivAt B _ _ (hqB p ht) hline h0
  have hObs (p : ScalarModel.Four) {u : Amp} (hu : SmoothEnergy u) :
      F p (coordinates 2 u) = ∫ r,
        (contract (J.1 (p.1,r-p.2)) (liftMetric c u (B.lift u) r) +
          J.2 (p.1,r-p.2) * position u sc r) * ρ (p.1,r-p.2) := by
    let J' : Source := (fun z => J.1 (z.1,z.2-p.2), fun z => J.2 (z.1,z.2-p.2))
    let ρ' (r : Space3) := ρ (p.1,r-p.2)
    have hm (i j : Index) : Integrable (sliceWeight J' p.1 ρ' i j) :=
      translatedCompactWeight_integrable (hA i j) hK (hAzK i j) p
    have hs : Integrable (sliceScalarWeight J' p.1 ρ') :=
      translatedCompactWeight_integrable hb hK hbzK p
    change F p (coordinates 2 u) = ∫ r,
      (contract (J'.1 (p.1,r)) (liftMetric c u (B.lift u) r) +
        J'.2 (p.1,r) * position u sc r) * ρ' r
    change F p (coordinates 2 u) = ∫ r, (contract (J'.1 (p.1,r))
      (liftMetric c u (realizeAux (B.w (coordinates 2 u))) r) +
      J'.2 (p.1,r) * position u sc r) * ρ' r
    rw [← strongSliceReading_eq c J' p.1 ρ' hm hs hu (B.w (coordinates 2 u))]
    unfold F chartSliceObservation strongSliceReading
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show M i j p (reducedSliceMetric B i j (coordinates 2 u)) =
        ∫ r, A i j (p.1,r-p.2) * reducedSliceMetric B i j (coordinates 2 u) r from
          translatedCompactLoad_apply (hA i j) hK (hAzK i j) p _]
      rfl
    · rw [show S p (strongReadingScalar (coordinates 2 u)) =
        ∫ r, b (p.1,r-p.2) * strongReadingScalar (coordinates 2 u) r from
          translatedCompactLoad_apply hb hK hbzK p _]
      rfl
  have hzeroTr (u : Amp) : DS.translate 0 u = u := by
    funext k
    simp [DS.translate, cis]
  refine ⟨L, chartSliceReducedLoad_contDiffOn B hq (fun p hp => hqB p hp.1)
    (fun i j => (hM i j).contDiffOn) hS.contDiffOn, ?_, ?_, ?_⟩
  · intro t ht r v hv
    have hs := hDeriv (t,r) ht (smoothEnergy_translate hv r)
    have h₀ := hDeriv (t,0) ht hv
    have he : (fun s : ℝ => F (t,r) (coordinates 2
        (DS.translate r (y t) + s • DS.translate r v))) =ᶠ[𝓝 0]
        (fun s : ℝ => F (t,0) (coordinates 2 (DS.translate 0 (y t) + s • v))) := by
      filter_upwards [energy_ray_ball (hy t ht).1 (hv 2)] with s hb'
      let u := y t + s • v
      have hu : SmoothEnergy u := fun m => x_add ((hy t ht).2 m) (x_smul s (hv m))
      change F (t,r) (coordinates 2 (DS.translate r (y t) + s • DS.translate r v)) =
        F (t,0) (coordinates 2 (DS.translate 0 (y t) + s • v))
      rw [← sliceTranslate_add_smul, hzeroTr, hObs (t,r) (smoothEnergy_translate hu r), hObs (t,0) hu]
      simp only [sub_zero]
      have hU : inBall B.radius u := hb'
      have hmetric (w : Space3) : liftMetric c (DS.translate r u) (B.lift (DS.translate r u)) w =
          liftMetric c u (B.lift u) (w-r) := reducedSlice_lift_translate B hU r w
      have H (w : Space3) : position (DS.translate r u) sc w = position u sc (w-r) := by
        simpa only [neg_neg, sub_eq_add_neg] using position_translate_neg u sc (-r) w
      simp_rw [H,hmetric]
      exact integral_sub_right_eq_self (μ := volume) (fun w =>
        (contract (J.1 (t,w)) (liftMetric c u (B.lift u) w) + J.2 (t,w) * position u sc w) *
          ρ (t,w)) r
    exact (hs.congr_of_eventuallyEq he.symm).unique h₀
  · intro t ht
    have hM0 (i j : Index) : M i j (t,0) = 0 := by
      ext f
      rw [show M i j (t,0) f = ∫ r, A i j (t,r) * f r by
        simpa only [sub_zero] using translatedCompactLoad_apply (hA i j) hK (hAzK i j) (t,0) f]
      exact integral_eq_zero_of_ae (ae_of_all _ fun r => by
        change A i j (t,r) * f r = 0
        rw [hAz i j (t,r) (fun h => ht (mem_image_of_mem Prod.fst h)), zero_mul])
    have hS0 : S (t,0) = 0 := by
      ext f
      rw [show S (t,0) f = ∫ r, b (t,r) * f r by
        simpa only [sub_zero] using translatedCompactLoad_apply hb hK hbzK (t,0) f]
      exact integral_eq_zero_of_ae (ae_of_all _ fun r => by
        change b (t,r) * f r = 0
        rw [hbz (t,r) (fun h => ht (mem_image_of_mem Prod.fst h)), zero_mul])
    simp only [L, chartSliceReducedLoad, hM0, hS0, ContinuousLinearMap.zero_comp, Finset.sum_const_zero, add_zero]
  · intro t ht v hv
    apply (hDeriv (t,0) ht hv).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro s
    have hu : SmoothEnergy (y t + s • v) := fun m => x_add ((hy t ht).2 m) (x_smul s (hv m))
    simp only [hzeroTr]
    simpa only [sub_zero, ρ] using (hObs (t,0) hu).symm

end QG.Scalar.Fields
