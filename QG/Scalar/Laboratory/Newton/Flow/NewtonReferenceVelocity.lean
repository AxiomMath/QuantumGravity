import QG.Scalar.Laboratory.Newton.Flow.NewtonReferenceDerivative

/-! Physical velocity of the signed reference curve. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open Geometry.Dirichlet (x_sub coordinates_sub freeSpace_closed freeSpace_realize_order
  coordinates_mem_freeSpace_of_order xNorm_sub_tendsto_of_coordinates amplitude_norm_of_order)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- The forward-sheared curve has an ordinary physical L² derivative whose
order-two coordinates are the differentiated shear, including at the signed endpoints. -/
theorem newton_reference_velocity
    {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {S : History → Tangent} {z : Label} {δ T : ℝ}
    (h : Geometry.ShortSignedEntrance e S z δ T)
    {s : ℝ} (hs : |s| ≤ T) :
    let u := e.flow (energyData c z)
    let x := fun r => newtonStrongCentre c (u r)
    let p := coordinates 2 (u s)
    let v := coordinates 2 (vectorField (e.grad (u s)))
    ∃ b : Amp, X 2 b ∧
      coordinates 2 b =
        v + trialEinsteinStrongShear c v p + trialEinsteinStrongShear c p v ∧
      HasDerivAt (fun r => ampLp (x r)) (ampLp b) s := by
  intro u x p v
  let d := v + trialEinsteinStrongShear c v p + trialEinsteinStrongShear c p v
  let q (t : ℝ) := t⁻¹ • (x (s + t) - x s)
  have hNear := abs_lt.mp (hs.trans_lt h.horizon.2)
  have hx (r : ℝ) (hr : r ∈ Ioo (-(e.time / δ)) (e.time / δ)) : X 2 (x r) :=
    (newton_strong_centre_coordinates c ((h.solves.2 r (Ioo_subset_Icc_self hr)).2.1 2)).1
  have hxs := hx s hNear
  have hTranslate : ContinuousAt (fun t : ℝ => s + t) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hMem : ∀ᶠ t in 𝓝 (0 : ℝ), s + t ∈ Ioo (-(e.time / δ)) (e.time / δ) :=
    hTranslate.eventually_mem (by simpa only [add_zero] using Ioo_mem_nhds hNear.1 hNear.2)
  have hShift : ∀ᶠ t in 𝓝[≠] (0 : ℝ), X 2 (x (s + t)) :=
    (hMem.filter_mono nhdsWithin_le_nhds).mono fun t ht => hx (s + t) ht
  have hq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), X 2 (q t) :=
    hShift.mono fun t ht => Geometry.x_smul t⁻¹ (x_sub ht hxs)
  have hCoord : Tendsto (fun t => coordinates 2 (q t)) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    refine (newton_reference_derivative h hs).tendsto_slope_zero.congr' ?_
    filter_upwards [hShift] with t ht
    change t⁻¹ • (coordinates 2 (x (s + t)) - coordinates 2 (x s)) = coordinates 2 (q t)
    dsimp only [q]
    rw [Geometry.coordinates_smul _ (x_sub ht hxs), coordinates_sub ht hxs]
  obtain ⟨b, hb, hbd⟩ := freeSpace_realize_order 2
    (freeSpace_closed.mem_of_tendsto hCoord
      (hq.mono fun _ ht => coordinates_mem_freeSpace_of_order ht))
  refine ⟨b, hb, hbd, hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  have hNorm := xNorm_sub_tendsto_of_coordinates hb hq (by rwa [hbd])
  have hbA := (amplitude_norm_of_order hb).1
  have hLp : Tendsto (fun t => ampLp (q t)) (𝓝[≠] (0 : ℝ)) (𝓝 (ampLp b)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hNorm
    filter_upwards [hq] with t ht
    have htA := (amplitude_norm_of_order ht).1
    rw [dist_eq_norm, ← ampLp_sub htA hbA, ampLp_norm (amplitude_sub htA hbA)]
    exact (amplitude_norm_of_order (x_sub ht hb)).2
  refine hLp.congr' ?_
  filter_upwards [hShift] with t ht
  have htA := (amplitude_norm_of_order ht).1
  have hsA := (amplitude_norm_of_order hxs).1
  change ampLp (q t) = t⁻¹ • (ampLp (x (s + t)) - ampLp (x s))
  dsimp only [q]
  rw [ampLp_real_smul (amplitude_sub htA hsA), ampLp_sub htA hsA]

end QG.Scalar.Laboratory
