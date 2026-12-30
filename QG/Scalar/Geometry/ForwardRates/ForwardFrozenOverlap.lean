import QG.Scalar.Geometry.Radial.Evolution.RadialForwardLowerOverlap
import QG.Scalar.Geometry.ForwardRates.ForwardBufferedPrimal

/-! On an accepted slab slice only the actual primal slots enter frozen uniqueness. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open scoped ENNReal

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open private freezeAuxiliaryMultipliers_two from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private baseRates_continuous from QG.Scalar.Geometry.Dirichlet.PerturbAction
open private lpNorm_prodMk_le from QG.Scalar.Geometry.MassVariation.MassRayHomogeneousNorm

/-- Coordinates of the density-value test controlled by the actual primal. -/
def forwardMetricValue (y : Amp) (a : Aux) (x : Space3) : Axis → Axis → ℝ :=
  spatialMetric units y a x

/-- Coordinates of the density-rate test controlled by the actual primal.
The frozen lapse and shift, and the common scalar field, use the lower root. -/
def forwardPrimalRate (y : Amp) (a : Aux) (x : Space3) :
    (Axis → Axis → Axis → ℝ) × (Axis → Axis → ℝ) :=
  (fun k i j => entryD (spatialMetric units y a) k i j x, spatialMomentum units y a x)

private theorem frozen_value_decompose (Y : Amp) (a b : Aux) (x : Space3) :
    (baseDensityValues units Y (freezeAuxiliaryMultipliers a b) x).coords =
      (forwardMetricValue Y b x, ((baseDensityValues units Y a x).coords).2) := by
  simp only [baseDensityValues, densityValues, DensityValues.coords, forwardMetricValue,
    Energy.metric_data]
  rfl

private theorem frozen_rate_decompose (Y : Amp) (a b : Aux) (x : Space3) :
    (baseDensityRates units Y (freezeAuxiliaryMultipliers a b) x).coords =
      ((forwardPrimalRate Y b x).1,
        (forwardPrimalRate Y b x).2, ((baseDensityRates units Y a x).coords).2.2) := by
  simp only [baseDensityRates, densityRates, DensityRates.coords, forwardPrimalRate,
    Energy.metric_data, Energy.momentum_data]
  rfl

/-- On each accepted date, compare the lower root and the literal
order-six slab solver. Smallness of the actual full metric in the
uniform norm and of the full metric-gradient and momentum in spatial
Lebesgue L³ suffices for the upper endpoint. The scalar and multiplier
parts of the frozen test are supplied by the lower root. -/
theorem radial_forward_orderFive_overlap_of_primal_close
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ v > (0 : ℝ), ∃ k > (0 : ℝ), ∀ t ∈ K,
      ∀ {I : Set ℝ} {f : ℝ → Amp} {d : ℝ} {B : ℕ → ℝ},
      t ∈ I → slab I A.y d f A.solve →
      Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t) →
      ∀ (a : Aux) (z : AuxiliarySlot → ScalarCompletion 5),
      Energy.RegularPoint units (f t) a → (∀ u ∈ auxFields a, ContDiff ℝ 2 u) →
      (∀ w : TestAux, compactAux w → weakVariation units (f t) a (testAux w) = 0) →
      (∀ q x, dirichletValue 3 (z q) x = auxiliarySlot a q x) →
      let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
      let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
      let V (x : Space3) := (baseDensityValues units (f t) a x).coords
      let D (x : Space3) := (baseDensityRates units (f t) a x).coords
      let H := forwardMetricValue (f t) (A.solve t (f t))
      let H₀ := forwardMetricValue (A.y t) (A.a t)
      let R := forwardPrimalRate (f t) (A.solve t (f t)) - forwardPrimalRate (A.y t) (A.a t)
      (∀ x, ‖V x - V₀ x‖ < v ∧ ‖H x - H₀ x‖ < v) →
      MemLp (D - D₀) 3 volume → lpNorm (D - D₀) 3 volume < k →
      MemLp R 3 volume → lpNorm R 3 volume < k →
      a = A.solve t (f t) := by
  obtain ⟨v,hv,k,hk,hUnique⟩ := radial_lowerStationary_eq_of_frozenPrimal_close_on_compact A hK 2
  refine ⟨v,hv,k/4,by positivity,fun t ht I f d B hIn hSlab hChart a z ha hAs hA₀ hz => ?_⟩
  intro V₀ D₀ V D H H₀ R hV hDLp hD hRLp hR
  let Y := f t
  let b := A.solve t Y
  let F := freezeAuxiliaryMultipliers a b
  let VF (x : Space3) := (baseDensityValues units Y F x).coords
  let DF (x : Space3) := (baseDensityRates units Y F x).coords
  have hY := (hSlab.2 t hIn).1.1
  have hNear := (hSlab.2 t hIn).1.2
  have hb : Energy.Stationary units Y 0 b := (hSlab.2 t hIn).2.1
  have hbr := Energy.regularPoint_of_stationary hb hY
  have hBs (u : Function3) (hu : u ∈ auxFields b) := (hb.regular u hu).1 2
  choose w _ hw using fun q => radial_chart_auxiliary_representative (s := 3) (j := 6) (by decide)
    hChart hY hNear q
  have hReg {c : Aux} (hp : Energy.RegularPoint units Y c)
      (hs : ∀ u ∈ auxFields c, ContDiff ℝ 2 u) :
      Continuous (fun x => (baseDensityValues units Y c x).coords) ∧
        Continuous (fun x => (baseDensityRates units Y c x).coords) := by
    obtain ⟨hM,hP,hPi,hPhi,hN,hShift⟩ := baseRates_continuous hp hY hs
    exact ⟨(continuous_pi fun i => continuous_pi fun j => (hp.metric i j).continuous).prodMk
      (hp.n.continuous.prodMk (continuous_pi fun i => (hp.v i).continuous)),
      (continuous_pi fun k => continuous_pi fun i => continuous_pi fun j => hM k i j).prodMk
        ((continuous_pi fun i => continuous_pi fun j => hP i j).prodMk
          (hPi.prodMk ((continuous_pi hPhi).prodMk ((continuous_pi hN).prodMk
            (continuous_pi fun i => continuous_pi fun j => hShift i j)))))⟩
  have hVa := hReg ha hAs
  obtain ⟨hf,hFs⟩ := freezeAuxiliaryMultipliers_two hY ha hbr hAs hBs
  have hVf := hReg hf hFs
  have hRate0 : MemLp D₀ 3 volume := (continuation_centre_rate_spatialJetMemLp A t).memLp []
  have hRateA : MemLp D 3 volume := by
    simpa only [sub_add_cancel] using hDLp.add hRate0
  let r₁ (x : Space3) := (R x).1
  let r₂ (x : Space3) := (R x).2
  let r₃ (x : Space3) := ((D-D₀) x).2.2
  have h₁ : MemLp r₁ 3 volume := hRLp.fst
  have h₂ : MemLp r₂ 3 volume := hRLp.snd
  have h₃ : MemLp r₃ 3 volume := hDLp.snd.snd
  have hEq : DF-D₀ = fun x => (r₁ x,r₂ x,r₃ x) := by
    funext x
    change DF x - D₀ x = _
    rw [show DF x = (forwardPrimalRate Y b x |>.1, forwardPrimalRate Y b x |>.2, (D x).2.2)
      from frozen_rate_decompose Y a b x]
    simp only [r₁,r₂,r₃,R,D₀,baseDensityRates,densityRates,DensityRates.coords,
      Energy.metric_data,Energy.momentum_data,forwardPrimalRate,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,Y,b]
    rfl
  have h₂₃ : MemLp (fun x => (r₂ x,r₃ x)) 3 volume := MemLp.of_fst_snd ⟨h₂,h₃⟩
  have hRateFSub : MemLp (DF-D₀) 3 volume := by rw [hEq]; exact MemLp.of_fst_snd ⟨h₁,h₂₃⟩
  have hRateF : MemLp DF 3 volume := by
    simpa only [sub_add_cancel] using hRateFSub.add hRate0
  have h₁b : lpNorm r₁ 3 volume ≤ lpNorm R 3 volume := by
    simpa only [lpNorm_norm hRLp.aestronglyMeasurable] using
      lpNorm_mono_real hRLp.norm (f := r₁) (fun x => norm_fst_le (R x))
  have h₂b : lpNorm r₂ 3 volume ≤ lpNorm R 3 volume := by
    simpa only [lpNorm_norm hRLp.aestronglyMeasurable] using
      lpNorm_mono_real hRLp.norm (f := r₂) (fun x => norm_snd_le (R x))
  have h₃b : lpNorm r₃ 3 volume ≤ lpNorm (D-D₀) 3 volume := by
    simpa only [lpNorm_norm hDLp.aestronglyMeasurable] using
      lpNorm_mono_real hDLp.norm (f := r₃)
        (fun x => (norm_snd_le ((D-D₀) x).2).trans (norm_snd_le ((D-D₀) x)))
  have hFb : lpNorm (DF-D₀) 3 volume < k := by
    rw [hEq]
    have hSum := (lpNorm_prodMk_le h₁ h₂₃).trans
      (add_le_add le_rfl (lpNorm_prodMk_le h₂ h₃))
    linarith
  refine hUnique t ht Y a b hY ha hbr hAs hBs hA₀
    (stationary_compact_weak_zero hb hY) z w hz hw
    ⟨hVa.1,hVf.1,hVa.2,hVf.2,hRateA,hRateF⟩ ?_ ⟨by linarith,hFb⟩
  intro x
  have hTail := (norm_snd_le (V x - V₀ x)).trans_lt (hV x).1
  refine ⟨(hV x).1, ?_⟩
  change ‖VF x - V₀ x‖ < v
  rw [show VF x = (forwardMetricValue Y b x,(V x).2) from frozen_value_decompose Y a b x]
  apply max_lt_iff.mpr
  refine ⟨?_, hTail⟩
  simp only [V₀,baseDensityValues,densityValues,DensityValues.coords,Energy.metric_data,Prod.fst_sub]
  exact (hV x).2

end QG.Scalar.Geometry.Dirichlet
