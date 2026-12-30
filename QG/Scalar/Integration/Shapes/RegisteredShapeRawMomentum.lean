import QG.Scalar.Integration.Shapes.RegisteredShapeFourier
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum

/-! Total momentum through the original frame transform and guarded radial reads. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (RecoilTransform RecoilSpace)
open QG.Boson (WaveIndex waveMeasure)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalRecoilMomentum (restored restored_ae restored_fourier_supported)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (jointClass jointClass_sections)
open QG.Scalar.Microscopic.PhysicalOrderedLowResidual (TotalMomentum)
open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (keyIntegral)
open Records.RotorFubini (ae_memLp_fibreSection)
open private momentumEvent totalMomentum_iff_fixed
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedLowResidual
open private positiveMeasure guarded guarded_memLp
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private keyIntegrable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private ae_guardReorder from QG.Scalar.Integration.Shapes.RegisteredShapeRecoil

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- A spatial Fourier cut on the sections before restoration gives the
same total-momentum cut on the framewise transform. -/
theorem frameFourier_totalMomentum {c : Constants} (x : Realized c) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (T : RecoilTransform x.H) (U : Signal x μ) (d : ℝ)
    (h : ∀ᵐ g ∂μ, ∃ u : RecoilSpace x.H,
      (∀ᵐ q : Four ∂volume, U (g,q) = restore x 0 q.2 (u q)) ∧
      (∀ᵐ q : Four ∂volume, d < ‖q.2‖ → T.fourier u q = 0)) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four), BodyPlacement.Supported x (frameFourier x μ T U q)
      (fun _ k _ => ‖q.2.2 + Body.momentum c k‖ ≤ d) := by
  let ν : Measure Four := volume
  let R := frameFourier x μ T U
  have hFibre : ∀ᵐ g ∂μ, ∀ᵐ q : Four ∂ν,
      BodyPlacement.Supported x (R (g,q)) (fun _ k _ => ‖q.2 + Body.momentum c k‖ ≤ d) := by
    filter_upwards [h, frameFourier_section x μ T U] with g hg hFourier
    obtain ⟨u, hu, hCut⟩ := hg
    obtain ⟨v, hv, hTransform⟩ := hFourier
    have he : v = restored (x := x) u := by
      apply Lp.ext
      filter_upwards [hv, hu, restored_ae (x := x) u] with q hvq huq hrq
      exact hvq.trans (huq.trans hrq.symm)
    have hSupport := restored_fourier_supported T u
      (A := {p : Space3 | ‖p‖ ≤ d})
      (measurableSet_le continuous_norm.measurable measurable_const)
      (hCut.mono fun _ hq hNot => hq (lt_of_not_ge hNot))
    rw [he] at hTransform
    filter_upwards [hTransform, hSupport] with q hq hsq
    change frameFourier x μ T U (g,q) = _ at hq
    exact hq.symm ▸ hsq
  have hSpin (i : WaveIndex) : ∀ᵐ q ∂μ.prod ν, ∀ᵐ k : Shell i.1 ∂volume,
      x.F.wave i.1 (R q) k i.2 ≠ 0 → ‖q.2.2 + Body.momentum c k‖ ≤ d := by
    let hR := Lp.memLp R
    let W := jointClass x.F hR i
    let good (q : (Mat3 × Four) × Shell i.1) :=
      W q ≠ 0 → ‖q.1.2.2 + Body.momentum c q.2‖ ≤ d
    have hGood : MeasurableSet {q | good q} := by
      have hZ : MeasurableSet {q | W q = 0} :=
        measurableSet_eq_fun (Lp.stronglyMeasurable W).measurable measurable_const
      have hM : MeasurableSet {q : (Mat3 × Four) × Shell i.1 |
          ‖q.1.2.2 + Body.momentum c q.2‖ ≤ d} :=
        measurableSet_le (by unfold Body.momentum; fun_prop) measurable_const
      convert hZ.union hM using 1
      ext q
      simp only [good, Set.mem_ofPred_eq, Set.mem_union]
      tauto
    let E : ((Mat3 × Four) × Shell i.1) ≃ᵐ Mat3 × Four × Shell i.1 :=
      MeasurableEquiv.prodAssoc
    have hJoint := Measure.ae_ae_of_ae_prod
      ((measurePreserving_prodAssoc μ ν (waveMeasure i)).quasiMeasurePreserving.ae
        (p := fun q : Mat3 × Four × Shell i.1 => good (E.symm q))
        (by
          apply (Measure.ae_prod_iff_ae_ae (E.symm.measurable hGood)).mpr
          filter_upwards [hFibre,
            Measure.ae_ae_of_ae_prod (jointClass_sections x.F hR i)] with g hg hW
          have hOuter : MeasurableSet {q : Four × Shell i.1 | good ((g,q.1),q.2)} :=
            (Measurable.prodMk (measurable_const.prodMk measurable_fst) measurable_snd) hGood
          apply (Measure.ae_prod_iff_ae_ae hOuter).mpr
          filter_upwards [hg, hW] with q hq hw
          filter_upwards [hq i.1, hw] with k hk hWk
          exact fun hne => hk i.2 (hWk ▸ hne)))
    filter_upwards [hJoint, jointClass_sections x.F hR i] with q hGoodq hW
    filter_upwards [hGoodq, hW] with k hk hw
    exact fun hne => hk (hw.symm ▸ hne)
  filter_upwards [ae_all_iff.mpr hSpin] with q hq n
  exact ae_all_iff.mpr fun σ : Spins n => hq ⟨n,σ⟩

variable {c : Constants} (x : Realized c) {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} [IsProbabilityMeasure μ]

private theorem guardedKey_fixed (M : Mat3 × Space3 → Op x.H) (R : Signal x μ)
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four), M (q.1,q.2.2) (R q) = R q)
    {key : Wave} (hk : MemLp key 2 positiveMeasure) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3),
      M q (keyIntegral key (fun η => guarded s R (q,η))) =
        keyIntegral key (fun η => guarded s R (q,η)) := by
  have hFibre := Measure.ae_ae_of_ae_prod (ae_guardReorder μ h)
  have hMem := ae_memLp_fibreSection (guarded_memLp (s := s) (Lp.memLp R))
  filter_upwards [hFibre, hMem] with q hq hMemq
  rw [keyIntegral, ← (M q).integral_comp_comm (keyIntegrable hk hMemq)]
  apply integral_congr_ae
  filter_upwards [hq] with η hη
  have hGuard : M q (guarded s R (q,η)) = guarded s R (q,η) := by
    by_cases hCut : ‖q.2‖ ≤ r s.1 ^ (3 / 4 : ℝ)
    · simpa only [guarded, hCut, ite_true] using hη
    · simp only [guarded, hCut, ite_false, map_zero]
  rw [map_smul, hGuard]

/-- The literal guarded key integral preserves the total-momentum cut
at the given frame and carrier momentum. -/
theorem recoil_totalMomentum (p : Packed s) (keys : ∀ j, MemLp (p.key j) 2 volume)
    (R : Signal x μ)
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four), TotalMomentum x s q.2.2 (R q))
    (j : Fin p.n) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3), TotalMomentum x s q.2 (recoil x p keys j R q) := by
  let M (q : Mat3 × Space3) := QG.Scalar.Binding.RowMomentum.cut x (momentumEvent s q.2)
  have hFixed := guardedKey_fixed x (s := s) M R
    (h.mono fun q hq => (totalMomentum_iff_fixed q.2.2 (R q)).mp hq) ((keys j).restrict _)
  filter_upwards [recoil_ae x p keys j R, hFixed] with q hFormula hq
  apply (totalMomentum_iff_fixed q.2 _).mpr
  change M q (recoil x p keys j R q) = recoil x p keys j R q
  rw [hFormula]
  exact hq

/-- Both scalar characters preserve the same cut after the original
positive-energy integration at each packed key. -/
theorem signedRecoil_totalMomentum (p : Packed s) (keys : ∀ j, MemLp (p.key j) 2 volume)
    (R : PartnerFrame.Signs → Signal x μ)
    (h : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four), TotalMomentum x s q.2.2 (R a q))
    (e : PartnerFrame.Signs) (j : Fin p.n) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3), TotalMomentum x s q.2 (signedRecoil x p keys R e j q) := by
  let M (q : Mat3 × Space3) := QG.Scalar.Binding.RowMomentum.cut x (momentumEvent s q.2)
  have hFixed (b : Bool) := guardedKey_fixed x (s := s) M (R (e.1,b))
    ((h (e.1,b)).mono fun q hq => (totalMomentum_iff_fixed q.2.2 (R (e.1,b) q)).mp hq)
    ((keys j).restrict _)
  filter_upwards [signedRecoil_ae x p keys R, ae_all_iff.mpr hFixed] with q hFormula hq
  apply (totalMomentum_iff_fixed q.2 _).mpr
  change M q (signedRecoil x p keys R e j q) = signedRecoil x p keys R e j q
  rw [hFormula e j, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, hq b]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
