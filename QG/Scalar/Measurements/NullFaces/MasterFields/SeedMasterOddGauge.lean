import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddField

/-! The normalized odd master field of a local Bondi Lie variation vanishes. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular
  lie polarFrame radialMap)
open QG.Canonical.Null (Diamond tangentBlock tangentMix)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedFluxOdd_mix seedFluxOdd_angle seedFluxOdd_change
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix
open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private oddEnergy_integrand from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.oddGauge_mix
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {ξ : Four → Four} {m : Metric4} {a w : QuotientPoint}, a ∈ D.patch →
      (∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap D.q a n.val)) →
      (∀ n : Angle, m (radialMap D.q a n.val) = lie D.g ξ (radialMap D.q a n.val)) →
      ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd → w = (1,0) ∨ w = (0,1) →
        seedFluxOdd_mix D H j m a w =
          a.2^2 * fderiv ℝ (seedFluxOdd_angle H j (P.polarLieCoordinate ξ)) a w := by
  intro D ξ m a w ha hξ hm H j hj hw
  let X := P.polarLieCoordinate ξ
  let U := {n : Space3 | ContDiffAt ℝ 2 X (a,n)}
  have hU : IsOpen U := by
    have h : IsOpen {p : FlatFaceRayPoint | ContDiffAt ℝ 2 X p} :=
      isOpen_iff_mem_nhds.mpr fun p hp => (show ContDiffAt ℝ 2 X p from hp).eventually (by simp)
    exact h.preimage (continuous_const.prodMk continuous_id)
  have hX (n : Angle) : ContDiffAt ℝ 2 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 2 hξ n
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hX ⟨n,hn⟩
  let d := D.V a / a.2
  let f (n : Space3) := (w.1*d+w.2)*(X (a,n)).1.1 + w.1*(X (a,n)).1.2
  have hf : ContDiffOn ℝ 1 f U := by
    intro n hn
    have h := (show ContDiffAt ℝ 2 X (a,n) from hn).comp n
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (((contDiffAt_const.mul h.fst.fst).add
      (contDiffAt_const.mul h.fst.snd)).of_le (by decide)).contDiffWithinAt
  have hZero (q : QuotientPoint) (n : Space3) (i : Axis) :
      tangentMix D (0 : Metric4) q n w i = 0 := by
    simp [tangentMix,metricPair]
  have hChange := seedFluxOdd_change (D := D) (m := (0 : Metric4)) (v := m)
    (a := a) (w := w) H hj hU hSphere hf (fun n i => by
      simp only [hZero]
      exact contDiffAt_const) hX (fun n i => by
    let W := flatFaceScreen n.val (axis i)
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hW : ⟪n.val,W⟫_ℝ = 0 := flatFaceScreen_normal _ hn _
    have hFrame : polarFrame D.q a n.val 0 W = polarFrame D.q a n.val 0 (axis i) := by
      simp only [polarFrame,hW,zero_smul,sub_zero]
      rfl
    have hF : HasFDerivAt (fun y : Space3 => (a,y))
        (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hD := ((hX n).differentiableAt two_ne_zero).hasFDerivAt.comp n.val hF
    have hdf : flatFaceSpherePartial f i n.val =
        (w.1*d+w.2)*(fderiv ℝ X (a,n.val) (0,W)).1.1 +
          w.1*(fderiv ℝ X (a,n.val) (0,W)).1.2 := by
      have h := (hD.fst.fst.const_mul (w.1*d+w.2)).add (hD.fst.snd.const_mul w.1)
      rw [flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq,
        show fderiv ℝ f n.val = _ from h.fderiv]
      rfl
    rw [hZero,zero_add,hdf]
    unfold tangentMix
    rw [hm n,← hFrame]
    have h := (P.polarLieMetric_radialMixed hχ hz (p := (a,n.val)) ha hn
      ((hξ n).of_le (by decide)) hW).2
    rcases hw with rfl | rfl
    · simpa only [d,one_mul,add_zero] using h.2
    · simpa only [zero_mul,zero_add,one_mul,add_zero] using h.1)
  simpa [seedFluxOdd_mix,hZero] using hChange

/-- For the odd read only the radial-angular Bondi row is needed, locally on
the positive sphere. The equality with the Lie variation is a Cartesian germ. -/
theorem SeedDiamondRawInputs.seedMasterOddField_zero_of_lie
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {ξ : Four → Four} {m : Metric4} {a : QuotientPoint}, a ∈ D.patch →
      (∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap D.q a n.val)) →
      (∀ n : Angle, m =ᶠ[𝓝 (radialMap D.q a n.val)] lie D.g ξ) →
      (∀ᶠ q : QuotientPoint in 𝓝 a, ∀ (n : Angle) (i : Axis),
        tangentMix D m q n.val (0,1) i = 0) →
      ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd →
        seedMasterOddField D H j m a = 0 := by
  intro D ξ m a ha hξ hm hBondi H j hj
  let X := P.polarLieCoordinate ξ
  let F := seedFluxOdd_angle H j X
  have hF : ContDiffAt ℝ 2 F a := by
    have hX := P.polarLieCoordinate_smooth_cut hχ hz ha 2 hξ
    exact seedTrace_integral_smoothAt (E := oddEnergy_integrand H j (fun q i => (X q).2 i)) 2
      (fun n => ContDiffAt.sum fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (a,n.val) (hX n).snd).mul
          (((seedOddCurl_contDiffAt H j i n.val).of_le (by decide : (2 : ℕ∞ω) ≤ 3)).comp
            (a,n.val) contDiffAt_snd))
  have hPatch := D.chart.1.mem_nhds ha
  have hq := ((D.chart.2.2.1 0).1.contDiffAt hPatch).continuousAt
  have hNear := (isCompact_sphere (0 : Space3) 1).eventually_forall_of_forall_eventually
    (x₀ := a) (P := fun q n => ContDiffAt ℝ 2 ξ (radialMap D.q q n) ∧
      m (radialMap D.q q n) = lie D.g ξ (radialMap D.q q n)) (fun n hn => by
      have hq' := hq.comp (x := (a,n)) continuous_fst.continuousAt
      have hMap : ContinuousAt (fun p : FlatFaceRayPoint => radialMap D.q p.1 p.2) (a,n) :=
        hq'.fst.prodMk (hq'.snd.smul continuous_snd.continuousAt)
      have hSmooth : ∀ᶠ y in 𝓝 (radialMap D.q a n), ContDiffAt ℝ 2 ξ y :=
        (hξ ⟨n,hn⟩).eventually (by simp)
      exact hMap (hSmooth.and (hm ⟨n,hn⟩)))
  have hMix : ∀ᶠ q : QuotientPoint in 𝓝 a, ∀ w : QuotientPoint, w = (1,0) ∨ w = (0,1) →
      seedFluxOdd_mix D H j m q w = q.2^2 * fderiv ℝ F q w := by
    filter_upwards [hPatch,hNear] with q hq hqNear w hw
    exact SeedDiamondRawInputs.oddGauge_mix P hχ hz hq
      (fun n => (hqNear n.val n.property).1) (fun n => (hqNear n.val n.property).2) H j hj hw
  have hR : (fun q : QuotientPoint => fderiv ℝ F q (0,1)) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [hPatch,hMix,hBondi] with q hq hqMix hqBondi
    have hZ : seedFluxOdd_mix D H j m q (0,1) = 0 := by
      simp [seedFluxOdd_mix,hqBondi]
    rw [hqMix _ (.inr rfl)] at hZ
    exact (mul_eq_zero.mp hZ).resolve_left (pow_ne_zero 2 (D.chart.2.2.2 q hq).2.1.ne')
  have hT : seedMasterReadOddShift D H j m =ᶠ[𝓝 a]
      fun q => -(fderiv ℝ F q (1,0)) / angular j := by
    filter_upwards [hPatch,hMix] with q hq hqMix
    have hRead : seedMasterReadOddShift D H j m q =
        -(seedFluxOdd_mix D H j m q (1,0)) / (q.2^2 * angular j) := by
      simp only [seedMasterReadOddShift,seedSphereOddShiftRead,seedSphereShift,neg_mul,
        Finset.sum_neg_distrib,integral_neg,seedFluxOdd_mix]
    rw [hRead]
    rw [hqMix _ (.inl rfl),← mul_neg]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 (D.chart.2.2.2 q hq).2.1.ne')
  have hD := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hZero : fderiv ℝ (fderiv ℝ F) a (1,0) (0,1) = 0 := by
    have hDeriv := (hD.clm_apply (hasFDerivAt_const ((0,1) : QuotientPoint) a)).congr_of_eventuallyEq
      hR.symm
    simpa using congrArg (fun L => L (1,0)) (hDeriv.unique (hasFDerivAt_const (0 : ℝ) a))
  have hSym := (hF.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)
  have hRad := (hD.clm_apply (hasFDerivAt_const ((1,0) : QuotientPoint) a)).comp_hasDerivAt a.2
    ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))
  have hShift : radialSliceDeriv (seedMasterReadOddShift D H j m) a = 0 := by
    have hEq : (fun r => seedMasterReadOddShift D H j m (a.1,r)) =ᶠ[𝓝 a.2]
        (fun r => -(fderiv ℝ F (a.1,r) (1,0)) / angular j) :=
      hT.comp_tendsto (show Tendsto (fun r : ℝ => (a.1,r)) (𝓝 a.2) (𝓝 a) from
        (continuous_const.prodMk continuous_id).continuousAt)
    rw [radialSliceDeriv,hEq.deriv_eq]
    simpa [Function.comp_def,hSym,hZero] using (hRad.neg.div_const (angular j)).deriv
  simp [seedMasterOddField,seedMasterOddQ,hShift]

end QG.Scalar.Laboratory
