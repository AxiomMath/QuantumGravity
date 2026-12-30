import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalBulk
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalShift
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
import QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
import QG.Scalar.Geometry.MassVariation.MassRayPhaseAction

/-! Orthogonal transport of the first-order stationary problem, including
the tensor data in a general smooth perturbation of a radial seed. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Geometry QG.Canonical QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Canonical.BH.RegularFlow
open private pureRotation rotation_point from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private rotation_fields rotation_smooth rotation_bounded auxiliary_rotation_gradients
  variation_rotation rotatedAux_line rotatedAux_inverse
  from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation
open private phaseValueCoordinates phaseValueCoordinates_apply
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseAction
open private shiftPart_integrable from QG.Scalar.Geometry.Dirichlet.FieldFinite

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants} {y z : Amp} {a : Aux} {R : ℝ}

private theorem sphericalDensity (c : Constants) (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (h : Energy.data z = (pureRotation U).data (Energy.data y))
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f) (x : Space3) :
    let b := rotatedAux U a
    Energy.bulk c (Energy.data z) (Energy.potentials b) x =
      Energy.bulk c (Energy.data y) (Energy.potentials a) (U.symm x) ∧
    Energy.lapse c (Energy.data z) (Energy.potentials b) b.2.1 x =
      Energy.lapse c (Energy.data y) (Energy.potentials a) a.2.1 (U.symm x) ∧
    (∑ i, Energy.shift c (Energy.data z) (Energy.potentials b) i (b.2.2 i) x) =
      ∑ i, Energy.shift c (Energy.data y) (Energy.potentials a) i (a.2.2 i) (U.symm x) := by
  let T := pureRotation U
  have hφ : Differentiable ℝ (Energy.data y).phi :=
    (Energy.position_smooth hy sc).differentiable (by decide)
  have hY (i : Axis) : Differentiable ℝ ((Energy.potentials a).Y i) :=
    (ha _ (auxiliarySlot_mem a (false,some i))).differentiable one_ne_zero
  have hv (i : Axis) : Differentiable ℝ (a.2.2 i) :=
    (ha _ (auxiliarySlot_mem a (true,some i))).differentiable one_ne_zero
  have hn : Differentiable ℝ a.2.1 :=
    (ha _ (auxiliarySlot_mem a (true,none))).differentiable one_ne_zero
  have hh : MatSmooth 1 ((Energy.data y).metric c (Energy.potentials a)) := by
    have hu : ContDiff ℝ 1 a.1.1 := ha _ (auxiliarySlot_mem a (false,none))
    intro i j
    simp only [Fields.metric,Energy.data,Energy.potentials,Matrix.of_apply]
    exact ((contDiff_const.add hu).mul contDiff_const).add
      (contDiff_const.mul ((Energy.position_smooth hy (tt i j)).of_le (by norm_num)))
  have hB := stationSpherical_bulk T rfl c _ _ a.2.1 hh hφ hY hn x
  have hV := stationSpherical_shift T rfl c _ _ a.2.2 hh hφ hY hv x
  intro b
  rw [h,← rotation_point U]
  exact ⟨hB.1,hB.2,hV⟩

/-- Each separate shift integral exists. Invariance of the sum of the
densities alone would leave this part of the stationary class open. -/
private theorem sphericalShiftIntegrable (c : Constants) (hy : SmoothEnergy y)
    (hs : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hl : ∀ f ∈ auxFields a, MemLp f 6 volume) (hr : SmallBranch.smallAux R a)
    (i : Axis) :
    Integrable (Energy.shift c (Energy.data y) (Energy.potentials a) i (a.2.2 i)) := by
  obtain ⟨p,rfl,_,_⟩ := exists_auxiliary_of_smooth a hs hl hr.1
  let H := phaseValueCoordinates c (coordinates 2 y,p)
  have he (x : Space3) : H x = (baseDensityValues c y (realizeAux p) x).coords := by
    rw [show H x = _ from phaseValueCoordinates_apply c (coordinates 2 y,p) x,
      fieldValues_eq_baseDensityValues c hy]
  apply shiftPart_integrable (H := baseDensityValues c y (realizeAux p))
    (D := baseDensityRates c y (realizeAux p)) (K := ‖H‖)
  · simpa only [← he] using H.continuous
  · intro x
    rw [← he]
    exact H.norm_coe_le_norm x
  · intro j
    exact (Lp.memLp _).ae_eq (fieldRate_ae c hy p j)

private theorem sphericalAction (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (h : Energy.data z = (pureRotation U).data (Energy.data y))
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f)
    (hf : Energy.finite c y 0 a) (hf' : Energy.finite c z 0 (rotatedAux U a)) :
    Energy.action c z 0 (rotatedAux U a) = Energy.action c y 0 a := by
  have he := sphericalDensity c U h hy ha
  have hb := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).1)
  have hn := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).2.1)
  have hv := integral_congr_ae (μ := volume) (.of_forall fun x => (he x).2.2)
  have hi (f : Function3) : (∫ x, f (U.symm x)) = ∫ x, f x :=
    U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding f
  rw [hi] at hb hn
  rw [hi (fun x => ∑ i, Energy.shift c (Energy.data y) (Energy.potentials a) i (a.2.2 i) x)] at hv
  simp only [Energy.action,Energy.functional,Energy.source_off c z 0 _ _ rfl,
    Energy.source_off c y 0 _ _ rfl,integral_zero,add_zero,hb]
  rw [← integral_finsetSum _ (fun i _ => hf'.2.2.1 i),
    ← integral_finsetSum _ (fun i _ => hf.2.2.1 i)]
  exact congrArg₂ (· + ·) (congrArg (_ + ·) hn) hv

/-- Transport the critical point and its full compact test planes.
The auxiliary bound is used only for integrability of individual shifts. -/
theorem stationSpherical_stationary (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (hy : SmoothEnergy y) (hz : SmoothEnergy z)
    (h : Energy.data z = (pureRotation U).data (Energy.data y))
    (ha : Energy.Stationary c y 0 a) (hr : SmallBranch.smallAux R (rotatedAux U a)) :
    Energy.Stationary c z 0 (rotatedAux U a) := by
  let b := rotatedAux U a
  have hs (f : Function3) (hf : f ∈ auxFields b) (n : ℕ) : ContDiff ℝ n f :=
    rotation_smooth U (fun g hg => (ha.regular g hg).1 n) f hf
  have hd := rotation_bounded U (fun g hg => (ha.regular g hg).2.1)
  have hg := auxiliary_rotation_gradients U
    (fun f hf => ((ha.regular f hf).1 1).differentiable one_ne_zero)
    (fun f hf => (ha.regular f hf).2.2)
  have hl : ∀ f ∈ auxFields b, MemLp f 6 volume := by
    apply rotation_fields U ha.dirichlet
    · exact fun _ hf => hf.comp_measurePreserving U.symm.measurePreserving
    · exact fun _ _ hf => memLp_finsetSum _ fun i _ => (hf i).const_mul _
  have hm (x : Space3) : (spatialMetric c z b x).PosDef ∧ 0 < 1 + b.2.1 x := by
    let T := pureRotation U
    change ((Energy.data z).metric c (T.potentials (Energy.potentials a)) x).PosDef ∧
      0 < 1 + a.2.1 (T.point x)
    rw [h,T.data_metric]
    exact ⟨T.mat_posDef (ha.margins (T.point x)).1,(ha.margins (T.point x)).2.1⟩
  have hb : Energy.finite c z 0 b := by
    have he := sphericalDensity c U h hy (fun f hf => (ha.regular f hf).1 1)
    refine ⟨?_,?_,sphericalShiftIntegrable c hz hs hl hr,?_⟩
    · change Integrable (Energy.bulk c (Energy.data z) (Energy.potentials b))
      rw [funext fun x => (he x).1]
      exact U.symm.measurePreserving.integrable_comp_of_integrable ha.defined.1
    · change Integrable (Energy.lapse c (Energy.data z) (Energy.potentials b) b.2.1)
      rw [funext fun x => (he x).2.1]
      exact U.symm.measurePreserving.integrable_comp_of_integrable ha.defined.2.1
    · change Integrable (Energy.source c z 0 b)
      rw [show Energy.source c z 0 b = 0 from funext fun x => Energy.source_off c z 0 b x rfl]
      exact integrable_zero _ _ _
  have hreg := regularPoint_of_smooth_fields hz hs hm
  have hplanes := fun v w hv hw =>
    zeroSource_planes_of_regular hreg hz hs hb (v := v) (w := w) hv hw
  refine ⟨fun f hf => ⟨hs f hf,hd f hf,hg f hf⟩,hl,
    fun x => ⟨(hm x).1,(hm x).2,zeroSource_margins (hm x).1 (hm x).2⟩,hb,?_,hplanes⟩
  intro v hv
  let V := rotatedAux U.symm v
  have hV : variation V := variation_rotation U.symm hv
  have he (t : ℝ) : rotatedAux U (a + t • V) = b + t • v := by
    rw [rotatedAux_line,rotatedAux_inverse]
  have hline : Tendsto (fun t : ℝ => (t,(0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  apply (ha.critical V hV).congr_of_eventuallyEq
  filter_upwards [hline.eventually (ha.planes V 0 hV compactVariation_zero).1,
    hline.eventually (hplanes v 0 hv compactVariation_zero).1] with t hf hf'
  change Energy.action c z 0 (b + t • v) = Energy.action c y 0 (a + t • V)
  rw [← he]
  apply sphericalAction U h hy
  · intro f hfa
    obtain ⟨i,rfl⟩ := mem_auxFields_iff.mp hfa
    have hslot : auxiliarySlot (a + t • V) i = auxiliarySlot a i + t • auxiliarySlot V i := by
      simpa only [zero_smul,add_zero] using auxiliarySlot_plane a V 0 t 0 i
    rw [hslot]
    exact ((ha.regular _ (auxiliarySlot_mem a i)).1 1).add
      (((hV _ (auxiliarySlot_mem V i)).2 1).const_smul t)
  · simpa only [zero_smul,add_zero] using hf
  · rw [he]
    simpa only [zero_smul,add_zero] using hf'

end QG.Scalar.Measurements.Stations
