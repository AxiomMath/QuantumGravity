import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySum
import QG.Canonical.CellFrame
import QG.Scalar.Scattering.Radial.RadialTranslateComposition
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! Strong free ends from target cells and the adjoint defects. -/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.RadialGroup

variable {c : Constants} {x : Realized c} {ι : Type*}
variable {X Z L : ι → Op x.H} {U : Unitary x.H x.H}

private theorem fittedInverse_free_on_target (h : FittedUnitarySum X Z L U)
    (hComm : ∀ i t, Commute (Z i) (x.F.free t))
    (hDecay : ∀ i, Canonical.CellFrame.decaysOnFree x ((L i).adjoint - Z i))
    (out : Bool) (i : ι) (v : x.H.E) :
    Tendsto (fun t => freeTranslate x U.symm t (Z i v)) (times out) (𝓝 (Z i v)) := by
  have hd : Tendsto (fun t =>
      x.F.free (-t) (((L i).adjoint - Z i) (x.F.free t v))) (times out) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [free_norm, times] using tendsto_zero_iff_norm_tendsto_zero.mp (hDecay i out v)
  have he := hd.add (tendsto_const_nhds (x := Z i v))
  rw [zero_add] at he
  apply he.congr
  intro t
  have hc : Z i (x.F.free t v) = x.F.free t (Z i v) :=
    DFunLike.congr_fun (hComm i t).eq v
  have hInv : x.F.free (-t) (x.F.free t (Z i v)) = Z i v := by
    simpa only [neg_neg] using delay_free_cancel x (-t) (Z i v)
  rw [freeTranslate_apply, ← hc, h.target, sub_apply, map_sub, hc, hInv, sub_add_cancel]

private theorem freeTranslate_sub_norm (U : Unitary x.H x.H) (t : ℝ) (v : x.H.E) :
    ‖freeTranslate x U t v - v‖ = ‖U (x.F.free t v) - x.F.free t v‖ := by
  have hInv : x.F.free (-t) (x.F.free t v) = v := by
    simpa only [neg_neg] using delay_free_cancel x (-t) v
  rw [← free_norm (-t) (U (x.F.free t v) - x.F.free t v), map_sub, hInv, freeTranslate_apply]

/-- Each inverse free translate has a strong identity limit on the
entire Hilbert space. The approximation uses finite target sums and
the individual adjoint defects along the whole free orbit. -/
theorem FittedUnitarySum.inverse_strong_free_ends (h : FittedUnitarySum X Z L U)
    (hSum : ∀ v, HasSum (fun i => Z i v) v)
    (hComm : ∀ i t, Commute (Z i) (x.F.free t))
    (hDecay : ∀ i, Canonical.CellFrame.decaysOnFree x ((L i).adjoint - Z i))
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => freeTranslate x U.symm t v) (times out) (𝓝 v) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hlim : Tendsto (fun s : Finset ι => ∑ i ∈ s, Z i v) atTop (𝓝 v) := hSum v
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 hlim (ε / 4) (by positivity)).exists
  let w := ∑ i ∈ s, Z i v
  have hw : ‖v - w‖ < ε / 4 := by
    rw [dist_eq_norm, norm_sub_rev] at hs
    exact hs
  have hFinite : Tendsto (fun t => freeTranslate x U.symm t w) (times out) (𝓝 w) := by
    simpa only [w, map_sum] using (tendsto_finsetSum s fun i _ =>
      fittedInverse_free_on_target h hComm hDecay out i v)
  filter_upwards [Metric.tendsto_nhds.1 hFinite (ε / 2) (by positivity)] with t ht
  rw [dist_eq_norm] at ht ⊢
  calc
    _ = ‖freeTranslate x U.symm t (v - w) + (freeTranslate x U.symm t w - w) + (w - v)‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖freeTranslate x U.symm t (v - w)‖ + ‖freeTranslate x U.symm t w - w‖ + ‖w - v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by rw [freeTranslate_norm, norm_sub_rev w v]; linarith

/-- Both fitted directions converge strongly to the identity at both
free ends. The forward error norm equals the inverse error norm for
every time and vector by unitarity. -/
theorem FittedUnitarySum.strong_free_ends (h : FittedUnitarySum X Z L U)
    (hSum : ∀ v, HasSum (fun i => Z i v) v)
    (hComm : ∀ i t, Commute (Z i) (x.F.free t))
    (hDecay : ∀ i, Canonical.CellFrame.decaysOnFree x ((L i).adjoint - Z i))
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => freeTranslate x U t v) (times out) (𝓝 v) ∧
      Tendsto (fun t => freeTranslate x U.symm t v) (times out) (𝓝 v) := by
  have hInv := h.inverse_strong_free_ends hSum hComm hDecay out v
  refine ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, hInv⟩
  filter_upwards [Metric.tendsto_nhds.1 hInv ε hε] with t ht
  rw [dist_eq_norm, freeTranslate_sub_norm] at ht ⊢
  have he : ‖U (x.F.free t v) - x.F.free t v‖ = ‖U.symm (x.F.free t v) - x.F.free t v‖ := by
    rw [norm_sub_rev (U.symm _), ← U.norm_map (x.F.free t v - U.symm (x.F.free t v)),
      map_sub, U.apply_symm_apply]
  exact he.trans_lt ht

end QG.Scalar.Scattering
