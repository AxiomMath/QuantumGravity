import QG.Scalar.Geometry.MassVariation.MassRayFrozenCoordinates
import QG.Scalar.Geometry.MassVariation.MassRayFrozenMultiplier

/-! Build the physical ADM convergence required by the frozen-multiplier
comparison from the ordinary auxiliary values and gradients. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

private local instance frozenConvergenceThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

open private freeMassRate_spatialJetMemLp_two rateDirection_eq_sum from
  QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private spatialJetMemLp_three_of_two from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private rateCoordinates_norm_le_sum lpNorm_rateCoordinates_sub_le from
  QG.Scalar.Geometry.MassVariation.MassRaySelectedCoordinates

private theorem canonical_rates_entry_memLp_two {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary units y 0 a) (i : RateIndex) :
    MemLp (fun x => (baseDensityRates units y a x).entry i) 2 volume := by
  have h := funext (baseDensityRates_eq_free_add hy
    (fun f hf => ((ha.regular f hf).1 1).differentiable one_ne_zero) i)
  rw [h]
  change MemLp (freeMassRate y i + fun x => (densityRatesDirection a x).entry i) 2 volume
  rw [rateDirection_eq_sum]
  exact ((freeMassRate_spatialJetMemLp_two hy i).memLp []).add
    (memLp_finsetSum' _ fun l _ =>
      ((ha.regular _ (auxiliarySlot_mem a l.1)).2.2 l.2).const_smul (rateGradientEntry l i))

private theorem rateCoordinates_memLp_three_of_entries (D : Space3 → DensityRates)
    (hc : Continuous (fun x => (D x).coords))
    (hD : ∀ i : RateIndex, MemLp (fun x => (D x).entry i) 3 volume) :
    MemLp (fun x => (D x).coords) 3 volume := by
  have h := memLp_finsetSum' Finset.univ (fun i _ => (hD i).norm)
  refine h.mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Finset.sum_apply]
  have he (r : DensityRates) : DensityRates.ofCoords r.coords = r := by cases r; rfl
  simpa only [he] using rateCoordinates_norm_le_sum (D x).coords

/-- For a frozen path, convergence of the physical auxiliary values
and of the gradients in L² and L³ supplies both the full weak residual
coordinates and the Hessian multiplier convergence. -/
theorem continuation_frozen_coordinates_of_auxiliary
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (b : ℝ → Aux)
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (A.y t+s • w) (b s) ∧
      ∀ f ∈ auxFields (b s), ContDiff ℝ 2 f)
    (hvalues : ∀ q : AuxiliarySlot, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (b s) q x - auxiliarySlot (A.a t) q x‖ < ε)
    (hLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ i : Axis,
      let F := partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot (A.a t) q) i
      MemLp F 2 volume ∧ MemLp F 3 volume)
    (hgrad : ∀ q : AuxiliarySlot, ∀ i : Axis,
      let F (s : ℝ) := partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot (A.a t) q) i
      Tendsto (fun s => lpNorm (F s) 2 volume) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun s => lpNorm (F s) 3 volume) (𝓝 0) (𝓝 0)) :
    let y (s : ℝ) := A.y t + s • w
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (y s) (b s) x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (y s) (b s) x).coords
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖V s x - V₀ x‖ < ε) ∧
    Tendsto (fun s => lpNorm (D s - D₀) 3 volume) (𝓝 0) (𝓝 0) ∧
    (∃ Z : ℝ → WeakADMCoordinates, ∃ Z₀ : WeakADMCoordinates,
      RepresentsWeakADMCoordinates units Z₀ (A.y t) (A.a t) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), RepresentsWeakADMCoordinates units (Z s) (y s) (b s)) ∧
      Tendsto Z (𝓝 0) (𝓝 Z₀)) := by
  intro y V D V₀ D₀
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  obtain ⟨M,m,hm,hM⟩ := continuation_centre_value_margin A t
  let E (s : ℝ) (i : RateIndex) (x : Space3) := (baseDensityRates units (y s) (b s) x).entry i
  let E₀ (i : RateIndex) (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).entry i
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) := by
    filter_upwards [hb] with s hs
    have hy' : SmoothEnergy (y s) := fun n => x_add (hy n) (x_smul s (hw n))
    have h := planeInputs_continuous hs.1 hy' hs.2 variation_zero variation_zero
    exact ⟨h.fst,h.snd.fst⟩
  have hdiff (p : ℝ≥0∞) := canonical_rate_entry_tendsto_of_auxiliary (p := p) hy hw
    (fun f hf => ((hstat.regular f hf).1 1).differentiable one_ne_zero)
    (hb.mono fun _ hs f hf => (hs.2 f hf).differentiable (by norm_num))
  have htwo (i : RateIndex) :
      (∀ᶠ s in 𝓝 (0 : ℝ), MemLp (E s i - E₀ i) 2 volume) ∧
      Tendsto (fun s => lpNorm (E s i - E₀ i) 2 volume) (𝓝 0) (𝓝 0) :=
    hdiff 2 (by norm_num) (fun i => (freeMassRate_spatialJetMemLp_two hw i).memLp [])
      (hLp.mono fun _ hs q i => (hs q i).1) (fun q i => (hgrad q i).1) i
  have hthree (i : RateIndex) :
      (∀ᶠ s in 𝓝 (0 : ℝ), MemLp (E s i - E₀ i) 3 volume) ∧
      Tendsto (fun s => lpNorm (E s i - E₀ i) 3 volume) (𝓝 0) (𝓝 0) :=
    hdiff 3 (by norm_num) (fun i => (spatialJetMemLp_three_of_two (freeMassRate_spatialJetMemLp_two hw i)).memLp [])
      (hLp.mono fun _ hs q i => (hs q i).2) (fun q i => (hgrad q i).2) i
  have hD₀ : MemLp D₀ 3 volume := (continuation_centre_rate_spatialJetMemLp A t).memLp []
  have hE₀ (i : RateIndex) : MemLp (E₀ i) 2 volume ∧ MemLp (E₀ i) 3 volume := by
    refine ⟨canonical_rates_entry_memLp_two hy hstat i, ?_⟩
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
    · exact hD₀.fst.eval k |>.eval i |>.eval j
    · exact hD₀.snd.fst.eval i |>.eval j
    · exact hD₀.snd.snd.fst
    · exact hD₀.snd.snd.snd.fst.eval i
    · exact hD₀.snd.snd.snd.snd.fst.eval i
    · exact hD₀.snd.snd.snd.snd.snd.eval i |>.eval j
  have hE : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, MemLp (E s i) 2 volume ∧ MemLp (E s i) 3 volume := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(htwo i).1,(hthree i).1] with s hs ht
    simpa only [sub_add_cancel] using And.intro (hs.add (hE₀ i).1) (ht.add (hE₀ i).2)
  have hreg : ∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume := by
    filter_upwards [hc,hE] with s hs he
    exact ⟨hs.1,hs.2,rateCoordinates_memLp_three_of_entries _ hs.2 (fun i => (he i).2)⟩
  have hvalue := canonical_values_tendsto_of_auxiliary hy hw hvalues
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => (hthree i).2)
  simp only [Finset.sum_const_zero] at hsum
  have hrate : Tendsto (fun s => lpNorm (D s-D₀) 3 volume) (𝓝 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ => lpNorm_nonneg) ?_
    filter_upwards [hreg] with s hs
    exact lpNorm_rateCoordinates_sub_le hs.2.2 hD₀
  refine ⟨hreg,hvalue,hrate,?_⟩
  exact exists_weakADMCoordinates_tendsto units y b (A.y t) (A.a t)
    ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
    ⟨M,fun x => (hM x).1⟩ hE₀
    (by filter_upwards [hc,hE] with s hs hE; exact ⟨hs.1,hE⟩)
    hvalue (fun i => ⟨(htwo i).2,(hthree i).2⟩)

end QG.Scalar.Geometry.Dirichlet
