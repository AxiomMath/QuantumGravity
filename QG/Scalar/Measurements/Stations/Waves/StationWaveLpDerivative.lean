import QG.Scalar.Measurements.Stations.Waves.StationWaveLpLimit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Strong derivatives of radial slices from dominated scalar difference quotients. -/

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A common bound on pointwise derivatives and difference quotients on a
bounded radial interval gives a continuous strong derivative of the slices. -/
theorem stationWaveLpDerivative {I : Set ℝ} (ho : IsOpen I)
    {U : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {f g : ℝ → ℝ → ℝ} {C R : ℝ}
    (hu : ∀ s ∈ I, ⇑(U s) =ᵐ[volume] f s)
    (hg : ∀ s ∈ I, MemLp (g s) 2 volume)
    (hb : ∀ s ∈ I, ∀ x, |g s x| ≤ (if x ∈ Icc 0 R then C else 0) ∧
      ∀ u ∈ I, u ≠ s → |(u-s)⁻¹ * (f u x - f s x)| ≤ if x ∈ Icc 0 R then C else 0)
    (hd : ∀ s ∈ I, ∀ᵐ x ∂volume, ContinuousAt (fun u => g u x) s ∧
      HasDerivAt (fun u => f u x) (g s x) s) :
    ∃ V : ℝ → Lp ℝ 2 (volume : Measure ℝ), ContinuousOn V I ∧
      ∀ s ∈ I, ⇑(V s) =ᵐ[volume] g s ∧ HasDerivAt U (V s) s := by
  classical
  let V (s : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
    if hs : s ∈ I then (hg s hs).toLp (g s) else 0
  have hV (s : ℝ) (hs : s ∈ I) : ⇑(V s) =ᵐ[volume] g s := by
    simpa only [V, dite_eq_left hs] using (hg s hs).coeFn_toLp
  refine ⟨V,?_,?_⟩
  · intro s hs
    have hNear : ∀ᶠ u in 𝓝 s, u ∈ I := ho.eventually_mem hs
    have hCont : ContinuousAt V s := stationWaveLpLimit
      (hNear.mono fun u huI => hV u huI) (hV s hs)
      (hNear.mono fun u huI x => (hb u huI x).1) (fun x => (hb s hs x).1)
      ((hd s hs).mono fun _ hx => hx.1)
    exact hCont.continuousWithinAt
  · intro s hs
    refine ⟨hV s hs, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
    have hNear : ∀ᶠ u in 𝓝[≠] s, u ∈ I := nhdsWithin_le_nhds (ho.eventually_mem hs)
    have hAway : ∀ᶠ u in 𝓝[≠] s, u ≠ s := self_mem_nhdsWithin
    refine stationWaveLpLimit (f := fun u x => slope (fun v => f v x) s u)
      ?_ (hV s hs) ?_ (fun x => (hb s hs x).1) ?_
    · filter_upwards [hNear] with u huI
      rw [slope_def_module]
      filter_upwards [Lp.coeFn_smul (u-s)⁻¹ (U u - U s), Lp.coeFn_sub (U u) (U s),
        hu u huI, hu s hs] with x hsmul hsub hfu hfs
      simp only [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hfu, hfs,
        slope_def_module, smul_eq_mul]
    · filter_upwards [hNear,hAway] with u huI hus
      intro x
      simpa only [slope_def_module, smul_eq_mul] using (hb s hs x).2 u huI hus
    · exact (hd s hs).mono fun _ hx => hx.2.tendsto_slope

end QG.Scalar.Measurements.Stations
