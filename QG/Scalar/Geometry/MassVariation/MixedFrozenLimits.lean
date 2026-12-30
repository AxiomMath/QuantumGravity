import QG.Scalar.Geometry.MassVariation.MixedSelectedVacuumRigidity
import QG.Scalar.Geometry.MassVariation.MassRayScalarCoordinateLimits

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation
open QG.Canonical.BH.RegularFlow (Phase coordinates)

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3072

open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private freezeAuxiliaryMultipliers_two from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private freeMassRate_spatialJetMemLp_two from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private spatialJetMemLp_three_of_two from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private rateCoordinates_memLp_three_of_entries from QG.Scalar.Geometry.MassVariation.MassRayFrozenConvergence
open private rateEntry_memLp_of_rateCoordinates from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixRateComparison
open private lpNorm_rateCoordinates_sub_le from QG.Scalar.Geometry.MassVariation.MassRaySelectedCoordinates
open private strongRayAuxiliary_value_gradient_convergence
  from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance

open private onBranch_recenter from QG.Scalar.Geometry.MassVariation.MassRayScalarContinuity
open private physical_coordinate_limits completed_slots_add_sub selected_slots_gradient_memLp
  from QG.Scalar.Geometry.MassVariation.MassRayScalarCoordinateLimits

/-- At every interior point of the original signed mixed ray, the
selected primal values and ordered spatial derivatives through order
three converge uniformly, and the primal gradients converge in Lebesgue L³. -/
theorem onBranch_mixed_primal_continuous_at
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) d) :
    let F (s : ℝ) (k : Option Axis) := auxiliarySlot (solve (y+s • w)) (false,k)
    (∀ k (l : List Axis), l.length ≤ 3 → ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 t, ∀ x,
      ‖spatialDerivative (F s k) l x - spatialDerivative (F t k) l x‖ < ε) ∧
    ∀ k (i : Axis), Tendsto (fun s => lpNorm (partialD (F s k) i - partialD (F t k) i) 3 volume)
      (𝓝 t) (𝓝 0) := by
  intro F
  let u := y+t • w
  have hu : SmoothEnergy u := fun m => x_add (hy m) (x_smul t (hw m))
  have hNear : xNorm 6 (u-y) < d := by
    rw [show u-y = t • w from by dsimp only [u]; abel, xNorm_smul t (hw 6)]
    have ht' : |t| < d := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans_lt (by simpa only [mul_one] using ht')
  let r := d - xNorm 6 (u-y)
  have hr : 0 < r := sub_pos.mpr hNear
  have hc := onBranch_recenter hbranch hy hu
  have hv := onBranch_mixed_primal_uniform hc hr hu hw hn
  have hm (k : Option Axis) (i : Axis) := onBranch_gradient_three_tendsto_of_uniform_values
    hc hr hu hw hn (false,k) (hv k [] (by simp)) i
  have hEq (s : ℝ) (k : Option Axis) : auxiliarySlot (solve (u + s • w)) (false,k) = F (s+t) k := by
    unfold F
    rw [show u+s • w = y+(s+t) • w by simp only [u, add_smul]; abel]
  have hSub : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) :=
    sub_self t ▸ (continuous_id.sub continuous_const).continuousAt.tendsto
  constructor
  · intro k l hl ε hε
    filter_upwards [hSub.eventually (hv k l hl ε hε)] with s h x
    simpa only [Function.comp_apply, hEq, sub_add_cancel, F, u] using h x
  · intro k i
    refine ((hm k i).comp hSub).congr (fun s => ?_)
    simp only [Function.comp_apply, hEq, sub_add_cancel, F, u]

/-- At a coincidence on the mixed ray, freezing the graph multipliers
and retaining the selected primal potentials gives continuous physical
values and Lebesgue L³ rates. -/
theorem mixed_frozen_coordinate_limits
    {y w : Amp} {a₀ : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (chart : Canonical.BH.onBranch y a₀ 6 d B solve)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (p : ℝ → Phase) (z : ℝ → AuxiliarySlot → ScalarCompletion 6) (t : ℝ)
    (ht : t ∈ Metric.ball (0 : ℝ) d) (hz : ContinuousAt z t)
    (hA : ∀ᶠ s in 𝓝 t, Energy.RegularPoint units (y+s • w) (phaseSixAuxiliary a₀ (p s,z s)) ∧
      ∀ f ∈ auxFields (phaseSixAuxiliary a₀ (p s,z s)), ContDiff ℝ 2 f)
    (he : phaseSixAuxiliary a₀ (p t,z t) = solve (y+t • w))
    (hRep : ∀ s ∈ Metric.ball (0 : ℝ) d, ∃ u : AuxiliarySlot → ScalarCompletion 6,
      ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot (solve (y+s • w)) q x)
    (hD₀ : MemLp (fun x => (baseDensityRates units (y+t • w) (solve (y+t • w)) x).coords)
      3 volume) :
    let f (s : ℝ) := freezeAuxiliaryMultipliers (phaseSixAuxiliary a₀ (p s,z s)) (solve (y+s • w))
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (y+s • w) (f s) x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (y+s • w) (f s) x).coords
    (∀ᶠ s in 𝓝 t, Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 t, ∀ x,
      ‖V s x - (baseDensityValues units (y+t • w) (solve (y+t • w)) x).coords‖ < ε) ∧
    Tendsto (fun s => lpNorm (D s -
      fun x => (baseDensityRates units (y+t • w) (solve (y+t • w)) x).coords) 3 volume)
      (𝓝 t) (𝓝 0) := by
  intro f V D
  let b (s : ℝ) := solve (y+s • w)
  let a (s : ℝ) := phaseSixAuxiliary a₀ (p s,z s)
  let Y := y+t • w
  have hY : SmoothEnergy Y := fun n => x_add (hy n) (x_smul t (hw n))
  have hAdd : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by
    have hc : Continuous (fun s : ℝ => t+s) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.continuousAt (x := (0 : ℝ)).tendsto
  have hSub : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) :=
    sub_self t ▸ (continuous_id.sub continuous_const).continuousAt.tendsto
  have hYeq (s : ℝ) : Y+s • w = y+(t+s) • w := by simp [Y, add_smul, add_assoc]
  have hStat (s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) d) : Energy.Stationary units (y+s • w) 0 (b s) := by
    apply (chart.2 _ (fun n => x_add (hy n) (x_smul s (hw n))) ?_).1
    rw [add_comm y, add_sub_cancel_right, xNorm_smul s (hw 6)]
    have h := (mul_le_mul_of_nonneg_left hn (abs_nonneg s))
    exact (h.trans_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,mul_one] using hs))
  have hB : ∀ᶠ s in 𝓝 t, Energy.RegularPoint units (y+s • w) (b s) ∧
      ∀ v ∈ auxFields (b s), ContDiff ℝ 2 v :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Metric.ball (0 : ℝ) d from Metric.isOpen_ball.mem_nhds ht).mono fun s hs =>
      ⟨Energy.regularPoint_of_stationary (hStat s hs) (fun n => x_add (hy n) (x_smul s (hw n))),
        fun v hv => ((hStat s hs).regular v hv).1 2⟩
  have hF : ∀ᶠ s in 𝓝 t, Energy.RegularPoint units (y+s • w) (f s) ∧
      ∀ v ∈ auxFields (f s), ContDiff ℝ 2 v := by
    filter_upwards [hA,hB] with s ha hb
    exact freezeAuxiliaryMultipliers_two (fun n => x_add (hy n) (x_smul s (hw n)))
      ha.1 hb.1 ha.2 hb.2
  have hZ : Tendsto (fun s => z (t+s)-z t) (𝓝 0) (𝓝 0) :=
    sub_self (z t) ▸ (hz.tendsto.comp hAdd).sub tendsto_const_nhds
  have htA (q : AuxiliarySlot) : ContDiff ℝ 1 (auxiliarySlot (a t) q) :=
    ((mem_of_mem_nhds hA).2 _ (auxiliarySlot_mem _ q)).of_le (by decide)
  have hbEq : b t = a t := he.symm
  obtain ⟨hVa,hGa,hLa⟩ := strongRayAuxiliary_value_gradient_convergence htA hZ
  have hAeq (s : ℝ) (q : AuxiliarySlot) := completed_slots_add_sub (a := a₀) p z t s q
  obtain ⟨hVb,hGb⟩ := onBranch_mixed_primal_continuous_at chart hy hw hn ht
  have hV (q : AuxiliarySlot) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (f (t+s)) q x - auxiliarySlot (b t) q x‖ < ε := by
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false,spatialDerivative,List.foldr_nil,b] using
        hAdd.eventually (hVb k [] (by simp) ε hε)
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true,hAeq,hbEq,a] using hVa (true,k) ε hε
  have hG (q : AuxiliarySlot) (i : Axis) :
      Tendsto (fun s => lpNorm (partialD (auxiliarySlot (f (t+s)) q) i -
        partialD (auxiliarySlot (b t) q) i) 3 volume) (𝓝 0) (𝓝 0) := by
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false,Function.comp_def,b] using
        (hGb k i).comp hAdd
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true,hAeq,hbEq,a] using hGa (true,k) i
  obtain ⟨ut,hut⟩ := hRep t ht
  have hLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ i : Axis,
      MemLp (partialD (auxiliarySlot (f (t+s)) q) i - partialD (auxiliarySlot (b t) q) i) 3 volume := by
    filter_upwards [hAdd.eventually (Metric.isOpen_ball.mem_nhds ht)] with s hs q i
    rcases q with ⟨(_ | _), k⟩
    · obtain ⟨u,hu⟩ := hRep (t+s) hs
      simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false] using
        (selected_slots_gradient_memLp u hu (false,k) i).sub
          (selected_slots_gradient_memLp ut hut (false,k) i)
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true,hAeq,hbEq,a] using hLa s (true,k) i
  have hreg : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (Y+s • w) (f (t+s)) ∧
      ∀ v ∈ auxFields (f (t+s)), ContDiff ℝ 2 v := by
    simpa only [hYeq] using hAdd.eventually hF
  obtain ⟨hR,hV',hD'⟩ := physical_coordinate_limits hY hw (fun v hv => ((hStat t ht).regular v hv).1 2)
    hD₀ (fun s => f (t+s)) hreg hV hG hLp
  have hs (s : ℝ) : t+(s-t)=s := by abel
  have hShift (s : ℝ) : Y+(s-t) • w = y+s • w := (hYeq _).trans (by rw [hs])
  refine ⟨?_,?_,?_⟩
  · simpa only [hShift,hs,V,D] using hSub.eventually hR
  · intro ε hε
    simpa only [hShift,hs,V] using hSub.eventually (hV' ε hε)
  · simpa only [Function.comp_def,hShift,hs,D,Y,b] using hD'.comp hSub

end QG.Scalar.Geometry.Dirichlet
