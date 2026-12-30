import QG.Scalar.Geometry.Flow.ScaleGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A continuous right hand side at every energy order upgrades a
time derivative known at order one. Integration at the higher order
avoids inverting an unbounded Fourier multiplier on difference quotients. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private theorem lift_time_derivative {a b : ℝ} {f g : ℝ → Phase}
    (hc : ContinuousOn g (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (scaleBase ∘ f) (scaleBase (g t)) t)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt f (g t) t := by
  have hinj : Function.Injective scaleBase := scaleDrop_injective 1
  have hint (s : ℝ) (hs : s ∈ Ioo a b) : IntervalIntegrable g volume t s :=
    (hc.mono (ordConnected_Ioo.uIcc_subset ht hs)).intervalIntegrable
  have hprimitive := intervalIntegral.integral_hasDerivAt_right (hint t ht)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  apply (hprimitive.add_const (f t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hsub : uIcc t s ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset ht hs
  have hint' : IntervalIntegrable (fun u => scaleBase (g u)) volume t s :=
    ((scaleBase.continuous.comp_continuousOn hc).mono hsub).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (hsub hu)) hint'
  apply hinj
  rw [map_add, ← scaleBase.intervalIntegral_comp_comm (hint s hs), he]
  exact (sub_add_cancel _ _).symm

/-- The weak order-one time equation determines the equation at all
orders when the force is continuous in every weighted norm. -/
theorem time_derivative_all_orders {a b : ℝ} {v f : ℝ → Amp}
    (hv : ∀ t ∈ Ioo a b, SmoothEnergy (v t))
    (hf : ∀ t ∈ Ioo a b, SmoothEnergy (f t))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ f) (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (coordinates 1 ∘ v) (coordinates 1 (f t)) t) :
    ∀ m, ∀ t ∈ Ioo a b, HasDerivAt (coordinates m ∘ v) (coordinates m (f t)) t := by
  have h0 (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (coordinates 0 ∘ v) (coordinates 0 (f t)) t := by
    rw [coordinates_lower (hf t ht 1)]
    apply (scaleBase.hasFDerivAt.comp_hasDerivAt t (hd t ht)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact coordinates_lower (hv u hu 1)
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    intro t ht
    refine lift_time_derivative (f := coordinates (m + 1) ∘ v) (hc (m + 1)) ?_ ht
    intro s hs
    change HasDerivAt _ (scaleBase (coordinates (m + 1) (f s))) s
    rw [← coordinates_lower (hf s hs (m + 1))]
    apply (ih s hs).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact (coordinates_lower (hv u hu (m + 1))).symm

end QG.Scalar.Geometry.Dirichlet
