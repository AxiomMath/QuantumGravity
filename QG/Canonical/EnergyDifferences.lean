import QG.Canonical.DensityIdentity
import QG.Canonical.CompactCurrent
import QG.Canonical.RegularPoint
import QG.Canonical.PlaneMargins
import QG.Canonical.EnergyBoundary

/-! Volume I, `sp:I:cl:functional`. Integrate the change on a compact variation plane
directly. This also identifies the second variation in the two-sided Dirichlet estimate. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry

variable {c : Constants} {y : Amp} {r : Space3 → Tensor} {a v w : Aux}

theorem integral_density (hf : finite c y r a) :
    Integrable (density c y r a) ∧ (∫ x, density c y r a x) = action c y r a := by
  obtain ⟨hb, hl, hs, hr⟩ := hf
  have hsum : Integrable (fun x => ∑ i, shift c (data y) (potentials a) i ((multipliers a).Y i) x) :=
    integrable_finsetSum _ fun i _ => hs i
  refine ⟨((hb.add hl).add hsum).add hr, ?_⟩
  refine (integral_add' ((hb.add hl).add hsum) hr).trans ?_
  rw [integral_add' (hb.add hl) hsum, integral_add' hb hl,
    integral_finsetSum Finset.univ (fun i _ => hs i)]
  rfl

/-- Comparison of the absolute integrals when both exist and the
full current has the integrability needed for a vanishing flux. -/
theorem agreement_of_memLp (ha : RegularPoint c y a) (hf : finite c y r a)
    (hr : Integrable (ScalarModel.integrand c y r a))
    (hb : ∀ i, MemLp (boundary c y a i) (3/2) volume) :
    action c y r a = ScalarModel.action c y r a := by
  have he : divergence (boundary c y a) = density c y r a - ScalarModel.integrand c y r a := by
    ext x
    rw [Pi.sub_apply, density_eq_integrand_add_divergence ha, add_sub_cancel_left]
  obtain ⟨hd, hint⟩ := integral_density hf
  have hdiv : Integrable (divergence (boundary c y a)) := he.symm ▸ hd.sub hr
  have hz := divergence_zero_memLp (boundary_current ha) hb hdiv
  rw [he, integral_sub' hd hr, hint] at hz
  exact sub_eq_zero.mp hz

/-- Subtract inside the integral at the same field and source. -/
def rawDifference (c : Constants) (y : Amp) (r : Space3 → Tensor) (a b : Aux) :=
  ∫ x, ScalarModel.integrand c y r b x - ScalarModel.integrand c y r a x

theorem compact_difference (h : Stationary c y r a) (hy : SmoothEnergy y)
    (hv : variation v) (hw : variation w) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 (0, 0),
      let b := a + t.1 • v + t.2 • w
      Integrable (fun x => ScalarModel.integrand c y r b x - ScalarModel.integrand c y r a x) ∧
      rawDifference c y r a b = action c y r b - action c y r a := by
  have ha := regularPoint_of_stationary h hy
  obtain ⟨ia, ea⟩ := integral_density h.defined
  filter_upwards [plane_margins ha hv hw, (h.planes v w hv hw).1] with t hm hf
  let b := a + t.1 • v + t.2 • w
  have hb : RegularPoint c y b := regularPoint_of_stationary_two_variations h hy hv hw _ _ hm
  obtain ⟨ib, eb⟩ := integral_density (show finite c y r b from hf)
  let J := boundary c y b - boundary c y a
  have hc : Current J := (boundary_current hb).sub (boundary_current ha)
  have hk (i : Axis) : HasCompactSupport (J i) :=
    boundary_sub_hasCompactSupport hv hw a c y _ _ i
  have hd : Integrable (divergence J) :=
    integrable_finsetSum _ fun i _ => (partialD_continuous (hc i) i).integrable_of_hasCompactSupport
      ((hk i).fderiv_apply ℝ (axis i))
  have hz := divergence_zero_memLp hc
    (fun i => (hc i).continuous.memLp_of_hasCompactSupport (hk i)) hd
  have he : (fun x => ScalarModel.integrand c y r b x - ScalarModel.integrand c y r a x) =
      (density c y r b - density c y r a) - divergence J := by
    ext x
    rw [Pi.sub_apply, Pi.sub_apply, density_eq_integrand_add_divergence hb,
      density_eq_integrand_add_divergence ha, Current.div_sub (boundary_current hb) (boundary_current ha)]
    ring
  refine ⟨he.symm ▸ (ib.sub ia).sub hd, ?_⟩
  unfold rawDifference
  rw [he, integral_sub' (ib.sub ia) hd, integral_sub' ib ia, hz, sub_zero, eb, ea]

theorem raw_critical (h : Stationary c y r a) (hy : SmoothEnergy y) (hv : variation v) :
    HasDerivAt (fun t : ℝ => rawDifference c y r a (a + t • v)) 0 0 := by
  refine ((h.critical v hv).sub_const (action c y r a)).congr_of_eventuallyEq ?_
  filter_upwards [(compact_difference h hy hv hv).curry_nhds] with t ht
  simpa only [zero_smul, add_zero] using ht.self_of_nhds.2

theorem mixed_variation (h : Stationary c y r a) (hy : SmoothEnergy y)
    (hv : variation v) (hw : variation w) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => rawDifference c y r a (a + t • v + s • w)) 0) 0 =
      deriv (fun t : ℝ => deriv (fun s : ℝ => action c y r (a + t • v + s • w)) 0) 0 := by
  apply EventuallyEq.deriv_eq
  filter_upwards [(compact_difference h hy hv hw).curry_nhds] with t ht
  have he : (fun s : ℝ => rawDifference c y r a (a + t • v + s • w)) =ᶠ[𝓝 0]
      (fun s => action c y r (a + t • v + s • w) - action c y r a) :=
    ht.mono fun _ hs => hs.2
  rw [he.deriv_eq, deriv_sub_const]

theorem inverse_iff (h : Stationary c y r a) (hy : SmoothEnergy y) (C : ℝ) :
    InverseBound (rawDifference c y r a) a C ↔ InverseBound (action c y r) a C := by
  unfold InverseBound
  refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun hu => ?_
  apply and_congr
  · refine forall_congr' fun z => forall_congr' fun hz => ?_
    rw [mixed_variation h hy hu hz]
  · refine exists_congr fun z => and_congr_right fun hz => ?_
    rw [mixed_variation h hy hu hz]

end QG.Canonical.Energy
