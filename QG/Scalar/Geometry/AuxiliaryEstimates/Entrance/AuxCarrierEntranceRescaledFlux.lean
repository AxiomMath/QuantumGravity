import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCharge
import QG.Canonical.EnergyBoundary

/-! A rescaled connection current with unchanged integrated divergence. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.ADM QG.Geometry.SpatialSimilarity
open private CylinderInitialSlice.entrance_regular_constraints from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCharge

theorem surface_limit_of_rescaledFlux {F V : Vector3} {b : Function3} {B : ℝ}
    (hF : Current F) (hV : Current V) (hb : ContDiff ℝ 1 b)
    (hbounded : ∀ x, ‖b x‖ ≤ B) (hb₆ : MemLp (fun x => b x - 1) 6 volume)
    (hdb : ∀ i, MemLp (partialD b i) 2 volume)
    (hF₂ : ∀ i, MemLp (F i) 2 volume) (hDiv : Integrable (divergence F))
    (hEnd : ∀ i, Falls 10 (fun x => b x * F i x - V i x)) :
    Tendsto (surfaceFlux V) atTop (𝓝 (∫ x, divergence F x)) := by
  let W : Vector3 := fun i x => b x * F i x
  let J : Vector3 := fun i x => (b x - 1) * F i x
  have hW : Current W := fun i => hb.mul (hF i)
  have hJ : Current J := fun i => (hb.sub contDiff_const).mul (hF i)
  have hW' : W = F + J := by
    funext i x
    change b x * F i x = F i x + (b x - 1) * F i x
    ring
  have he : divergence W = fun x => b x * divergence F x + ∑ i, partialD b i x * F i x := by
    funext x
    simp only [divergence, W, partialD_mul (hb.differentiable one_ne_zero x)
      ((hF _).differentiable one_ne_zero x), Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hWd : Integrable (divergence W) := by
    rw [he]
    exact (hDiv.bdd_mul hb.continuous.aestronglyMeasurable (.of_forall hbounded)).add
      (integrable_finsetSum _ fun i _ => (spatial_holder_pair (hdb i) (hF₂ i)).1)
  have hd : divergence J = divergence W - divergence F := by
    funext x
    change divergence J x = divergence W x - divergence F x
    rw [hW', Current.div_add hF hJ, add_sub_cancel_left]
  have hJd : Integrable (divergence J) := by rw [hd]; exact hWd.sub hDiv
  have hZero := Energy.divergence_zero_mul_memLp hb₆ hF₂ hJ hJd
  change (∫ x, divergence J x) = 0 at hZero
  have hSame : (∫ x, divergence W x) = ∫ x, divergence F x := by
    have h := congrArg (fun g : Function3 => ∫ x, g x) hd
    simp only [hZero, Pi.sub_apply, integral_sub hWd hDiv] at h
    exact sub_eq_zero.mp h.symm
  have hh := (surface_limit hW hWd).sub (surface_zero hEnd)
  rw [hSame, sub_zero] at hh
  refine hh.congr fun r => ?_
  change surfaceFlux W r - surfaceFlux (W - V) r = _
  rw [surfaceFlux_sub hW hV, sub_sub_cancel]

/-- To recover the ADM mass, it suffices to remove a scalar multiple of
the connection current whose integrated divergence vanishes. -/
theorem CylinderInitialSlice.energy_surface_limit_of_rescaledFlux
    {c : Constants} {a : Aux} {y : Amp} {Z : Development} (h : CylinderInitialSlice c a y Z)
    {b : Function3} {B : ℝ}
    (hb : ContDiff ℝ 1 b) (hbounded : ∀ x, ‖b x‖ ≤ B)
    (hb₆ : MemLp (fun x => b x - 1) 6 volume)
    (hdb : ∀ i, MemLp (partialD b i) 2 volume)
    (hF₂ : ∀ i, MemLp (Energy.flux (Lab.sliceMetric Z (-1)) i) 2 volume)
    (hEnd : ∀ i, Falls 10 (fun x =>
      b x * Energy.flux (Lab.sliceMetric Z (-1)) i x - admVector (Lab.sliceMetric Z (-1)) i x)) :
    Tendsto (fun r => surfaceFlux (admVector (Lab.sliceMetric Z (-1))) r / c.gamma) atTop
      (𝓝 (∫ x, Energy.bulk c (Energy.data y) (Energy.potentials a) x)) := by
  obtain ⟨hr,_⟩ := CylinderInitialSlice.entrance_regular_constraints h
  rw [h.canonicalSlices.1] at hF₂ hEnd ⊢
  let H := (Energy.data y).metric c (Energy.potentials a)
  have hF : Current (Energy.flux H) := Energy.flux_current hr.metric (fun x => (hr.positive x).det_pos)
  have hA : Current (admVector H) := by
    intro i
    exact (ContDiff.sum fun j _ => partialD_smooth (m := 1) (hr.metric i j) j).sub
      (partialD_smooth (m := 1) (ContDiff.sum fun j _ => hr.metric j j) i)
  have hInt : Integrable (divergence (Energy.flux H)) := by
    rw [h.energy_flux_divergence]
    exact h.finite.1.const_mul _
  have hLimit := (surface_limit_of_rescaledFlux hF hA hb hbounded hb₆ hdb hF₂ hInt hEnd).div_const c.gamma
  rw [h.energy_flux_divergence, integral_const_mul, mul_div_cancel_left₀ _ (gamma_pos c).ne'] at hLimit
  exact hLimit

end QG.Scalar.Geometry.AuxiliaryPrice
