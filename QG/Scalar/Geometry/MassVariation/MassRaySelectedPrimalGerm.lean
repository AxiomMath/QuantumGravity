import QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalKernel
import QG.Scalar.Geometry.MassVariation.MassRayFrozenConvergence
import QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance

/-! The actual selected ray agrees with the implicit stationary germ
using only uniform values and Lebesgue L³ rates of the four potentials. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.Calibration
open QG.Approximation

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

open private freezeAuxiliaryMultipliers_regular from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private freeMassRate_spatialJetMemLp_two from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private spatialJetMemLp_three_of_two from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private rateCoordinates_memLp_three_of_entries from QG.Scalar.Geometry.MassVariation.MassRayFrozenConvergence
open private lpNorm_rateCoordinates_sub_le from QG.Scalar.Geometry.MassVariation.MassRaySelectedCoordinates
open private strongRayAuxiliary_value_gradient_convergence from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance

private theorem continuation_coordinates_of_uniform_and_l3
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (f : ℝ → Aux)
    (hf : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (A.y t+s • w) (f s) ∧
      ∀ v ∈ auxFields (f s), ContDiff ℝ 2 v)
    (hvalue : ∀ q : AuxiliarySlot, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (f s) q x - auxiliarySlot (A.a t) q x‖ < ε)
    (hgrad : ∀ q : AuxiliarySlot, ∀ i : Axis, Tendsto (fun s => lpNorm
      (partialD (auxiliarySlot (f s) q) i - partialD (auxiliarySlot (A.a t) q) i) 3 volume) (𝓝 0) (𝓝 0))
    (hLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ i : Axis,
      MemLp (partialD (auxiliarySlot (f s) q) i - partialD (auxiliarySlot (A.a t) q) i) 3 volume) :
    let y (s : ℝ) := A.y t + s • w
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (y s) (f s) x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (y s) (f s) x).coords
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖V s x - V₀ x‖ < ε) ∧
    Tendsto (fun s => lpNorm (D s-D₀) 3 volume) (𝓝 0) (𝓝 0) := by
  intro y V D V₀ D₀
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  let E (s : ℝ) (i : RateIndex) (x : Space3) := (baseDensityRates units (y s) (f s) x).entry i
  let E₀ (i : RateIndex) (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).entry i
  have hE (i : RateIndex) :
      (∀ᶠ s in 𝓝 (0 : ℝ), MemLp (E s i - E₀ i) 3 volume) ∧
      Tendsto (fun s => lpNorm (E s i-E₀ i) 3 volume) (𝓝 0) (𝓝 0) :=
    canonical_rate_entry_tendsto_of_auxiliary hy hw
      (fun f hf => ((hstat.regular f hf).1 1).differentiable one_ne_zero)
      (hf.mono fun _ hs f hf => (hs.2 f hf).differentiable (by norm_num))
      (p := 3) (by norm_num)
      (fun i => (spatialJetMemLp_three_of_two (freeMassRate_spatialJetMemLp_two hw i)).memLp [])
      hLp hgrad i
  have hD₀ : MemLp D₀ 3 volume := (continuation_centre_rate_spatialJetMemLp A t).memLp []
  have hE₀ (i : RateIndex) : MemLp (E₀ i) 3 volume := by
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
    · exact hD₀.fst.eval k |>.eval i |>.eval j
    · exact hD₀.snd.fst.eval i |>.eval j
    · exact hD₀.snd.snd.fst
    · exact hD₀.snd.snd.snd.fst.eval i
    · exact hD₀.snd.snd.snd.snd.fst.eval i
    · exact hD₀.snd.snd.snd.snd.snd.eval i |>.eval j
  have hreg : ∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume := by
    filter_upwards [hf,Filter.eventually_all.mpr (fun i => (hE i).1)] with s hs he
    have h := planeInputs_continuous hs.1 (fun n => x_add (hy n) (x_smul s (hw n)))
      hs.2 variation_zero variation_zero
    exact ⟨h.fst,h.snd.fst,rateCoordinates_memLp_three_of_entries _ h.snd.fst (fun i => by
      change MemLp (E s i) 3 volume
      simpa only [sub_add_cancel] using (he i).add (hE₀ i))⟩
  refine ⟨hreg,canonical_values_tendsto_of_auxiliary hy hw hvalue,?_⟩
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => (hE i).2)
  simp only [Finset.sum_const_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => lpNorm_nonneg) (hreg.mono fun _ hs => lpNorm_rateCoordinates_sub_le hs.2.2 hD₀)

/-- Uniform convergence of the physical conformal and longitudinal
values and L³ convergence of their actual gradients imply exact
identification on a signed interval, including smoothness jointly in
space and the parameter of the normalized free ray. -/
theorem continuation_selected_entrance_of_primal_uniform_and_l3
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (hn : xNorm 6 w ≤ 1) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hbranch : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hvalue : ∀ k : Option Axis, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (A.solve t (A.y t+s • w)) (false,k) x -
        auxiliarySlot (A.a t) (false,k) x‖ < ε)
    (hgrad : ∀ k : Option Axis, ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm
      (partialD (auxiliarySlot (A.solve t (A.y t+s • w)) (false,k)) i -
        partialD (auxiliarySlot (A.a t) (false,k)) i) 3 volume) (𝓝 0) (𝓝 0)) :
    ∃ U : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 U 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ q x,
        dirichletValue 4 (U s q) x = auxiliarySlot (A.solve t (A.y t+s • w)) q x) ∧
      ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
        ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => auxiliarySlot (A.solve t (A.y t+p.1 • w)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  let y (s : ℝ) := A.y t+s • w
  let b (s : ℝ) := A.solve t (y s)
  let I := Metric.ball (0 : ℝ) d
  have hy := (A.lift t).2.1
  have hyS (s : ℝ) : SmoothEnergy (y s) := fun n => x_add (hy n) (x_smul s (hw n))
  have hnear (s : ℝ) (hs : s ∈ I) : xNorm 6 (y s - A.y t) < d := by
    rw [show y s - A.y t = s • w from by dsimp only [y]; abel, xNorm_smul s (hw 6)]
    have hs' : |s| < d := by simpa only [I, Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hI : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ I := Metric.ball_mem_nhds (0 : ℝ) hd
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (y s) 0 (b s) :=
    hI.mono fun s hs => (hbranch.2 _ (hyS s) (hnear s hs)).1
  choose W _ hW using fun q => onBranch_weakly_continuous_auxiliary_ray hbranch hy hw hn hnear q
  obtain ⟨Z,hZ₀,hZ,ha,_,hJoint⟩ := continuation_entrance_action_germ A t w hw
  let a (s : ℝ) := strongRayAuxiliary (A.a t) (s,Z s)
  let f (s : ℝ) := freezeAuxiliaryMultipliers (a s) (b s)
  obtain ⟨U,hUdiff,hU⟩ := continuation_auxiliary_ray_dirichlet_germ_of_increment A t Z hZ
  have hrep : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ u v : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, dirichletValue 4 (u q) x = auxiliarySlot (a s) q x) ∧
      (∀ q x, dirichletValue 4 (v q) x = auxiliarySlot (b s) q x) :=
    hI.mono fun s hs => ⟨U s,fun q => W q s,fun q x => (hU s q x).symm,fun q x => hW q s hs x⟩
  have hZlim : Tendsto Z (𝓝 0) (𝓝 0) := hZ₀ ▸ hZ.continuousAt.tendsto
  have hcentre := (A.lift t).2.2.2.2.2.1
  obtain ⟨haV,haD,haLp⟩ :=
    strongRayAuxiliary_value_gradient_convergence (fun q => (hcentre.regular _ (auxiliarySlot_mem _ q)).1 1) hZlim
  have haReg : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (y s) (a s) ∧
      ∀ q ∈ auxFields (a s), ContDiff ℝ 2 q :=
    ha.mono fun s hs => ⟨Energy.regularPoint_of_stationary hs (hyS s),fun v hv => (hs.regular v hv).1 2⟩
  obtain ⟨haR,haV',haD'⟩ := continuation_coordinates_of_uniform_and_l3 A t w hw a haReg haV haD
    (.of_forall haLp)
  have hbLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k : Option Axis, ∀ i : Axis,
      MemLp (partialD (auxiliarySlot (b s) (false,k)) i -
        partialD (auxiliarySlot (A.a t) (false,k)) i) 3 volume := by
    obtain ⟨_,_,hL⟩ := auxField_pointwise_l3_auxNorm
    filter_upwards [hI,hb] with s hs hstat k i
    let q : AuxiliarySlot := (false,k)
    have hsmall : SmallBranch.smallAux (SmallBranch.auxNorm (b s)+1) (b s) :=
      ⟨onBranch_memLp_derivative hbranch (hyS s) (hnear s hs),lt_add_one _⟩
    have hsmall₀ : SmallBranch.smallAux (SmallBranch.auxNorm (A.a t)+1) (A.a t) := by
      have h := onBranch_memLp_derivative hbranch (hyS 0) (hnear 0 (Metric.mem_ball_self hd))
      have hzero : b 0 = A.a t := by simp [b,y,hbranch.1]
      rw [← hzero]
      exact ⟨h,lt_add_one _⟩
    exact ((hL hstat hsmall _ (auxiliarySlot_mem _ q)).2 i).1.sub
      ((hL hcentre hsmall₀ _ (auxiliarySlot_mem _ q)).2 i).1
  have hfReg : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (y s) (f s) ∧
      ∀ q ∈ auxFields (f s), ContDiff ℝ 2 q := by
    filter_upwards [ha,hb] with s hs ht
    obtain ⟨hr,hF⟩ := freezeAuxiliaryMultipliers_regular (hyS s) hs ht
    exact ⟨hr,fun v hv => hF v hv 2⟩
  have hfV (q : AuxiliarySlot) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (f s) q x - auxiliarySlot (A.a t) q x‖ < ε := by
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false,b,y] using hvalue k ε hε
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true] using haV (true,k) ε hε
  have hfD (q : AuxiliarySlot) (i : Axis) : Tendsto (fun s => lpNorm
      (partialD (auxiliarySlot (f s) q) i - partialD (auxiliarySlot (A.a t) q) i) 3 volume) (𝓝 0) (𝓝 0) := by
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false,b,y] using hgrad k i
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true] using haD (true,k) i
  have hfLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ i : Axis,
      MemLp (partialD (auxiliarySlot (f s) q) i - partialD (auxiliarySlot (A.a t) q) i) 3 volume := by
    filter_upwards [hbLp] with s hs q i
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false] using hs k i
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true] using haLp s (true,k) i
  obtain ⟨hfR,hfV',hfD'⟩ := continuation_coordinates_of_uniform_and_l3 A t w hw f hfReg hfV hfD hfLp
  have he : a =ᶠ[𝓝 (0 : ℝ)] b :=
    continuation_stationary_eq_of_frozenPrimal_coordinates A t w hw a b ha hb hrep
      (by filter_upwards [haR,hfR] with s hs ht; exact ⟨hs.1,ht.1,hs.2.1,ht.2.1,hs.2.2,ht.2.2⟩)
      (fun ε hε => by filter_upwards [haV' ε hε,hfV' ε hε] with s hs ht x; exact ⟨hs x,ht x⟩)
      (fun ε hε => ((tendsto_order.mp haD').2 ε hε).and ((tendsto_order.mp hfD').2 ε hε))
  refine ⟨U,hUdiff,he.mono (fun s hs q x => ?_),?_⟩
  · exact (hU s q x).symm.trans (congrArg (fun v => auxiliarySlot v q x) hs)
  obtain ⟨ρ,hρ,hJ⟩ := hJoint
  obtain ⟨r,hr,heq⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min r ρ,lt_min hr hρ,fun q => ?_⟩
  refine ((hJ q).mono (prod_mono (Metric.ball_subset_ball (min_le_right r ρ)) Subset.rfl)).congr ?_
  intro p hp
  exact congrArg (fun v => auxiliarySlot v q p.2) (heq (Metric.ball_subset_ball (min_le_left r ρ) hp.1)).symm

/-- The selected finite covariance sum uses its original action Hessian
once the four primal fields converge uniformly with L³ rates on each
normalized covariance direction. -/
theorem continuation_finite_covariance_hessians_of_primal_uniform_and_l3
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hprimal : ∀ a ∈ K, ∀ n, ∀ e : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir e)
      let b (s : ℝ) := A.solve a (packet (A.y a) v s)
      ∀ k : Option Axis,
        (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
          ‖auxiliarySlot (b s) (false,k) x - auxiliarySlot (A.a a) (false,k) x‖ < ε) ∧
        ∀ i : Axis, Tendsto (fun s => lpNorm
          (partialD (auxiliarySlot (b s) (false,k)) i -
            partialD (auxiliarySlot (A.a a) (false,k)) i) 3 volume) (𝓝 0) (𝓝 0)) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I,_,_,hKI,_,_,_,d,hd,_,_,_,⟨B,hB⟩,_⟩ := A.moves K hK
  apply continuation_finite_covariance_hessians_of_joint_lift A hK D
  intro a ha n e
  let w := toEnergy units (normalizedCovariance ((D a n).dir e))
  have hv := ((D a n).regular e).2
  obtain ⟨_,_,_,ρ,hρ,h⟩ := continuation_selected_entrance_of_primal_uniform_and_l3 A a w
    (normalizedCovariance_smooth hv) (normalizedCovariance_xNorm hv) hd (hB a (hKI ha))
    (fun k => (hprimal a ha n e k).1) (fun k => (hprimal a ha n e k).2)
  exact ⟨ρ,hρ,fun q => (h q).of_le (by simp)⟩

end QG.Scalar.Geometry.Dirichlet
