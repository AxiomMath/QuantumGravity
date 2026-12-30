import QG.Scalar.Geometry.Flow.TangentWindow
import QG.Scalar.Geometry.Flow.ScaleSlope

/-! Differentiating a difference of directions under the continuous tangent
propagator when the directions coincide at the base parameter. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace TangentInterval
variable {c : Constants} {F : EinsteinFlow c} {K T t : ℝ} {x a b : Amp}

/-- The propagated direction depends only on the a.e. class of the
initial direction. -/
theorem input_congr (h : F.TangentInterval K x T) (ht : |t| ≤ T)
    (ha : SmoothEnergy a) (hb : SmoothEnergy b) (he : a =ᵐ[volume] b) :
    F.tangent x a t =ᵐ[volume] F.tangent x b t :=
  h.unique le_rfl (h.equation a ha) (h.equation b hb)
    ((h.initial a ha).trans (he.trans (h.initial b hb).symm)) t ht

/-- Scalar multiplication of a smooth initial direction commutes with
propagation on the full closed interval. -/
theorem apply_smul (h : F.TangentInterval K x T) (ht : |t| ≤ T)
    (ha : SmoothEnergy a) (α : ℝ) :
    F.tangent x (α • a) t =ᵐ[volume] α • F.tangent x a t := by
  have hS : SmoothEnergy (α • a) := fun m => x_smul α (ha m)
  have hy (s : ℝ) (hs : |s| ≤ T) : inBall F.gradient.radius (F.flow x s) := by
    have hb := (h.solved.2 s (abs_le.mp hs)).1
    exact ⟨hb.1, hb.2.trans_le F.subset⟩
  exact h.unique le_rfl (h.equation _ hS) (F.gradient.tangent_smul α hy (h.equation a ha))
    ((h.initial _ hS).trans ((h.initial a ha).const_smul α).symm) t ht

/-- Subtraction of smooth initial directions commutes with interior
propagation. -/
theorem apply_sub (h : F.TangentInterval K x T) (ht : |t| < T)
    (ha : SmoothEnergy a) (hb : SmoothEnergy b) :
    F.tangent x (a - b) t =ᵐ[volume] F.tangent x a t - F.tangent x b t := by
  simpa only [neg_one_smul, neg_add_eq_sub] using h.linear ht hb ha (-1)

end TangentInterval

/-- The tangent propagator carries the derivative of the vanishing
difference of the two directions. Both the base and the propagation date
may vary continuously with the parameter. -/
theorem TangentWindow.propagated_slope {c : Constants} {F : EinsteinFlow c} {d K δ r : ℝ}
    {x a b : ℝ → Amp} {t : ℝ → ℝ} {w : Amp} {f : ℝ → Amp}
    (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d) (hr : 0 < r)
    (hs : ∀ h ∈ Icc (-r) r, SmoothEnergy (x h) ∧ SmoothEnergy (a h) ∧
      SmoothEnergy (b h) ∧ xNorm 6 (x h) ≤ δ ∧ |t h| < F.time / δ)
    (hx : ∀ m, ContinuousOn (coordinates m ∘ x) (Icc (-r) r))
    (ht : ContinuousOn t (Icc (-r) r))
    (hc : ∀ m, ContinuousOn (fun h => coordinates m (a h) - coordinates m (b h)) (Icc (-r) r))
    (hw : SmoothEnergy w)
    (hd : ∀ m, HasDerivAt (fun h => coordinates m (a h) - coordinates m (b h)) (coordinates m w) 0)
    (he : a 0 =ᵐ[volume] b 0)
    (hf : ∀ h ∈ Icc (-r) r, f h =ᵐ[volume] F.tangent (x h) (a h) (t h) ∧
      f 0 =ᵐ[volume] F.tangent (x h) (b h) (t h)) (m : ℕ) :
    HasDerivAt (coordinates m ∘ f) (coordinates m (F.tangent (x 0) w (t 0))) 0 := by
  let J := Icc (-r) r
  have hJ : J ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have hJₑ : ∀ᶠ h in 𝓝 (0 : ℝ), h ∈ J := hJ
  have h0 : (0 : ℝ) ∈ J := mem_of_mem_nhds hJ
  let z (h : ℝ) := a h - b h
  let q := filledSlope z w
  have hz (h : ℝ) (hh : h ∈ J) : SmoothEnergy (z h) :=
    fun j => x_sub ((hs h hh).2.1 j) ((hs h hh).2.2.1 j)
  have hz0 : z 0 =ᵐ[volume] 0 := by
    filter_upwards [he] with k hk
    simp only [z, Pi.sub_apply, hk, sub_self, Pi.zero_apply]
  have hzc (j : ℕ) (h : ℝ) (hh : h ∈ J) :
      (coordinates j ∘ z) h = coordinates j (a h) - coordinates j (b h) :=
    coordinates_sub ((hs h hh).2.1 j) ((hs h hh).2.2.1 j)
  have hzd (j : ℕ) : HasDerivAt (coordinates j ∘ z) (coordinates j w) 0 :=
    (hd j).congr_of_eventuallyEq (hJₑ.mono fun h hh => hzc j h hh)
  have hqS (h : ℝ) (hh : h ∈ J) : SmoothEnergy (q h) := by
    by_cases hzero : h = 0
    · simpa only [q, filledSlope, ite_eq_left hzero] using hw
    · simpa only [q, filledSlope, ite_eq_right hzero] using
        (show SmoothEnergy (variationQuotient h (z h) (z 0)) from
          fun j => variationQuotient_X h (hz h hh j) (hz 0 h0 j))
  have hqC (j : ℕ) : ContinuousOn (coordinates j ∘ q) J :=
    filledSlope_continuousOn h0 hz hw ((fun j => (hc j).congr (hzc j))) hzd j
  let u (h : ℝ) := F.tangent (x h) (q h) (t h)
  have hC : ContinuousOn (fun h => coordinates m (u h)) J :=
    W.continuous hδ isCompact_Icc
      (fun h hh => ⟨(hs h hh).1, hqS h hh, (hs h hh).2.2.2.1, (hs h hh).2.2.2.2.le⟩)
      hx hqC ht m
  have hq0 : q 0 = w := by simp only [q, filledSlope, ite_true]
  have hlimit : Tendsto (fun h => coordinates m (u h)) (𝓝[≠] (0 : ℝ))
      (𝓝 (coordinates m (F.tangent (x 0) w (t 0)))) := by
    have hl : Tendsto (fun h => coordinates m (u h)) (𝓝[≠] (0 : ℝ)) (𝓝 (coordinates m (u 0))) :=
      ((hC 0 h0).continuousAt hJ).tendsto.mono_left nhdsWithin_le_nhds
    have heq : u 0 = F.tangent (x 0) w (t 0) := by dsimp only [u]; rw [hq0]
    simpa only [heq] using hl
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hlimit.congr' ?_
  have hJ' : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ J := hJₑ.filter_mono nhdsWithin_le_nhds
  filter_upwards [hJ', self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  obtain ⟨hxS, haS, hbS, hsize, htime⟩ := hs h hh
  have hInt := W.interval hδ hxS hsize
  have hfS : X m (f h) := x_of_ae ((hInt.equation (a h) haS (t h) htime.le).1 m) (hf h hh).1.symm
  have hf0S : X m (f 0) := x_of_ae ((hInt.equation (b h) hbS (t h) htime.le).1 m) (hf h hh).2.symm
  have hqae : q h =ᵐ[volume] h⁻¹ • z h := by
    filter_upwards [hz0] with k hk
    simp only [q, filledSlope, ite_eq_right hne', variationQuotient, Pi.smul_apply,
      Pi.sub_apply, hk, Pi.zero_apply, sub_zero]
  have hprop : u h =ᵐ[volume] h⁻¹ • (f h - f 0) := by
    calc
      u h =ᵐ[volume] F.tangent (x h) (h⁻¹ • z h) (t h) :=
        hInt.input_congr htime.le (hqS h hh) (fun j => x_smul _ (hz h hh j)) hqae
      _ =ᵐ[volume] h⁻¹ • F.tangent (x h) (z h) (t h) :=
        hInt.apply_smul htime.le (hz h hh) _
      _ =ᵐ[volume] h⁻¹ • (F.tangent (x h) (a h) (t h) - F.tangent (x h) (b h) (t h)) :=
        (hInt.apply_sub htime haS hbS).const_smul _
      _ =ᵐ[volume] h⁻¹ • (f h - f 0) := ((hf h hh).1.symm.sub (hf h hh).2.symm).const_smul _
  have hcoord := SmallBranch.coordinates_congr ((hInt.equation (q h) (hqS h hh) (t h) htime.le).1 m)
    (x_smul h⁻¹ (x_sub hfS hf0S)) hprop
  change coordinates m (u h) = h⁻¹ • (coordinates m (f (0 + h)) - coordinates m (f 0))
  rw [zero_add, hcoord, coordinates_smul _ (x_sub hfS hf0S), coordinates_sub hfS hf0S]

end QG.Scalar.Geometry.EinsteinFlow
