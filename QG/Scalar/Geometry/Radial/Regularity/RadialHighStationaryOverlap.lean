import QG.Scalar.Geometry.Radial.Regularity.RadialHighBranchJets
import QG.Scalar.Geometry.MassVariation.MixedSelectedVacuumRigidity
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryFirstVariation

/-! Equality of the high-order and selected stationary solves on the same affine germ. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped ContDiff ENNReal InnerProductSpace Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Approximation QG.Canonical
open QG.Canonical.BH.RegularFlow (coordinates)
open private evaluationProjection from QG.Scalar.Geometry.MassVariation.MassRayRepresentativeCalculus
open private weakly_continuous_evaluationProjection from QG.Scalar.Geometry.MassVariation.MassRayWeakContinuity
open private continuation_coordinates_of_uniform_and_l3 from QG.Scalar.Geometry.MassVariation.MassRaySelectedPrimalGerm
open private strongRayAuxiliary_value_gradient_convergence from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
open private selected_slots_gradient_memLp from QG.Scalar.Geometry.MassVariation.MassRayScalarCoordinateLimits
open private lpNorm_three_cube_le_of_sup from QG.Scalar.Geometry.MassVariation.MassRayPrimalGradientInterpolation
open private freezeAuxiliaryMultipliers_regular from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

private theorem onBranch_high_weakly_continuous_auxiliary_ray_bounded {m : ℕ} (hm : 6 ≤ m) {y v : Amp} {a : Aux} {d : ℝ}
    {B : ℕ → ℝ} {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a m d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm m v ≤ 1)
    {I : Set ℝ} (hnear : ∀ t ∈ I, xNorm m (y + t • v - y) < d) (q : AuxiliarySlot) :
    ∃ M ≥ (0 : ℝ), ∃ u : ℝ → ScalarCompletion 6,
      (∀ t ∈ I, ‖u t‖ ≤ M) ∧
      (∀ ℓ : ScalarCompletion 6 →L[ℝ] ℝ, ContinuousOn (fun t => ℓ (u t)) I) ∧
      ∀ t ∈ I, ∀ x, dirichletValue 4 (u t) x = auxiliarySlot (solve (y + t • v)) q x := by
  classical
  let F (t : ℝ) := auxiliarySlot (solve (y + t • v)) q
  let C := max (B 0) 0
  let M := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * C
  have hC : 0 ≤ C := le_max_right _ _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hrep (t : ℝ) (ht : t ∈ I) : ∃ u : ScalarCompletion 6, ‖u‖ ≤ M ∧ ∀ x, dirichletValue 4 u x = F t x := by
    have hs := (hbranch.2 _ (fun k => x_add (hy k) (x_smul t (hv k))) (hnear t ht)).1
    have hm := auxiliarySlot_mem (solve (y + t • v)) q
    have he : auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) 0 t) q = F t :=
      funext fun x => by simp only [F, parameterJetAux_apply, iteratedDeriv_zero]
    exact exists_dirichletValue_of_spatial_jets 4 (F t) (hs.regular _ hm).1
      (hs.dirichlet _ hm) hC (fun w hw hw' => he ▸
        onBranch_high_spatial_jet_bound hbranch hy hv hn (hnear t ht) 0 q hw (by omega))
  let f (t : ℝ) : ScalarCompletion 6 := if ht : t ∈ I then (hrep t ht).choose else 0
  have hf_norm (t : ℝ) (ht : t ∈ I) : ‖f t‖ ≤ M := by
    simpa only [f, dite_eq_left ht] using (hrep t ht).choose_spec.1
  have hf_val (t : ℝ) (ht : t ∈ I) (x : Space3) : dirichletValue 4 (f t) x = F t x := by
    simpa only [f, dite_eq_left ht] using (hrep t ht).choose_spec.2 x
  let D (x : Space3) : ScalarCompletion 6 →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue 4
  have hcont (x : Space3) : ContinuousOn (fun t => D x (f t)) I := by
    apply ContinuousOn.congr (f := fun t => F t x)
    · exact fun t ht =>
        (onBranch_high_aux_value_contDiffAt hbranch hy hv (hnear t ht) q x 0).continuousAt.continuousWithinAt
    · exact fun t ht => hf_val t ht x
  obtain ⟨hNorm, hg, hge⟩ := weakly_continuous_evaluationProjection (f := f) hM hf_norm D hcont
  let V := fun x => (InnerProductSpace.toDual ℝ (ScalarCompletion 6)).symm (D x)
  let S := Submodule.span ℝ (Set.range V)
  let u := fun t => evaluationProjection S (f t)
  refine ⟨M, hM, u, hNorm, fun ℓ => ?_, fun t ht x => ?_⟩
  · let w := (InnerProductSpace.toDual ℝ (ScalarCompletion 6)).symm ℓ
    have he (t : ℝ) : ⟪w, u t⟫_ℝ = ℓ (u t) :=
      congrArg (fun F : StrongDual ℝ (ScalarCompletion 6) => F (u t))
        ((InnerProductSpace.toDual ℝ (ScalarCompletion 6)).apply_symm_apply ℓ)
    have hh : ContinuousOn (fun t => ⟪w, u t⟫_ℝ) I := hg w
    simpa only [he] using hh
  · exact (hge x t).trans (hf_val t ht x)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

set_option backward.isDefEq.respectTransparency false in
private theorem selected_ray_auxiliary_increment (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ V : ℝ → AuxiliarySlot → ScalarCompletion 6, Tendsto V (𝓝 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ),
        A.solve t (A.y t+s • w) = strongRayAuxiliary (A.a t) (s,V s) := by
  obtain ⟨_, _, _, _, _, _, hSelected⟩ :=
    continuation_selected_stationary_first_variation A (isCompact_singleton (x := t))
  obtain ⟨_, Z, _, _, _, hZ₀, _, _, _, _, hZ⟩ := hSelected ⟨t, by simp⟩
  obtain ⟨haEq, haDeriv, _, _⟩ := hZ w hw
  let V (s : ℝ) := Z (s • coordinates 6 w)
  refine ⟨V, ?_, haEq.mono fun s hs => hs.symm⟩
  have h := haDeriv.continuousAt.tendsto
  change Tendsto V (𝓝 0) (𝓝 (V 0)) at h
  simpa only [V, zero_smul, hZ₀] using h

/-- A higher chart's stationary solutions agree with the actual selected
solutions on the same normalized free ray near its centre. The chart's
zeroth bound excludes translated primal profiles before applying local
physical stationary uniqueness. -/
theorem continuation_high_chart_ray_eq (A : Canonical.BH.Continuation g J)
    (t : ℝ) {m : ℕ} (hm : 6 ≤ m) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    {solve : Amp → Aux}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) m d B solve)
    (w : Amp) (hw : SmoothEnergy w) (hn : xNorm m w ≤ 1) :
    (fun s : ℝ => A.solve t (A.y t+s • w)) =ᶠ[𝓝 0]
      fun s => solve (A.y t+s • w) := by
  let I := ball (0 : ℝ) d
  let y (s : ℝ) := A.y t+s • w
  let b (s : ℝ) := solve (y s)
  have hI : I ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 hd
  have h₀ : (0 : ℝ) ∈ I := mem_of_mem_nhds hI
  have hy := (A.lift t).2.1
  have hyS (s : ℝ) : SmoothEnergy (y s) := fun i => x_add (hy i) (x_smul s (hw i))
  have hNear (s : ℝ) (hs : s ∈ I) : xNorm m (y s - A.y t) < d := by
    rw [show y s-A.y t = s • w from by dsimp only [y]; abel, xNorm_smul s (hw m)]
    have hs' : |s| < d := by simpa only [I, mem_ball, Real.dist_eq, sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hStat (s : ℝ) (hs : s ∈ I) : Energy.Stationary units (y s) 0 (b s) :=
    (chart.2 _ (hyS s) (hNear s hs)).1
  choose M hM u hu hWeak hRep using
    fun q => onBranch_high_weakly_continuous_auxiliary_ray_bounded hm chart hy hw hn hNear q
  let U (s : ℝ) (q : AuxiliarySlot) := u q s
  let C := ∑ q, M q
  have hBound (s : ℝ) (hs : s ∈ I) : ‖U s‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun q _ => hM q)).mpr
    intro q
    exact (hu q s hs).trans (Finset.single_le_sum (fun r _ => hM r) (Finset.mem_univ q))
  have hb₀ : b 0 = A.a t := by simp only [b,y,zero_smul,add_zero,chart.1]
  have hConv := strongAuxiliary_uniform_primal_of_translated_limits hI U hBound hWeak
    (fun s shift V hsI hs hshift hLimit =>
      mixed_stationary_translated_primal_limit_eq_zero_of_scalar_rigidity
        (fun _ hh hp hend hgrad hpde =>
          conformal_eq_one_of_nonnegative_vacuum_polynomial hh hp hpde hend hgrad)
        hy hw s hs shift hshift (b ∘ s) (fun i => hStat _ (hsI i))
        (U ∘ s) (fun i q x => hRep q _ (hsI i) x) V hLimit)
  have hPrimal (k : Option Axis) (l : List Axis) (hl : l.length ≤ 3)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
        ‖spatialDerivative (auxiliarySlot (b s) (false,k)) l x -
          spatialDerivative (auxiliarySlot (A.a t) (false,k)) l x‖ < ε := by
    filter_upwards [hI, hConv k l hl ε hε] with s hs h x
    have hr : (⇑(dirichletValue 4 (U s (false,k))) : Function3) =
        auxiliarySlot (b s) (false,k) := funext (hRep (false,k) s hs)
    have hr₀ : (⇑(dirichletValue 4 (U 0 (false,k))) : Function3) =
        auxiliarySlot (A.a t) (false,k) := hb₀ ▸ funext (hRep (false,k) 0 h₀)
    simpa only [hr,hr₀] using h x
  have hTwo (s : ℝ) (hs : s ∈ I) (q : AuxiliarySlot) (i : Axis) :
      MemLp (partialD (auxiliarySlot (b s) q) i) 2 volume ∧
      lpNorm (partialD (auxiliarySlot (b s) q) i) 2 volume ≤ max (B 0) 0 := by
    have hJet := onBranch_high_spatial_jet_bound chart hy hw hn (hNear s hs) 0 q
      (l := [i]) (by simp) (by simp)
    have he : auxiliarySlot (parameterJetAux (fun r => solve (y r)) 0 s) q =
        auxiliarySlot (b s) q := funext fun x => by simp only [parameterJetAux_apply, iteratedDeriv_zero, b]
    rw [he] at hJet
    exact hJet
  have hbLp (q : AuxiliarySlot) (i : Axis) :
      ∀ᶠ s in 𝓝 (0 : ℝ), MemLp (partialD (auxiliarySlot (b s) q) i -
        partialD (auxiliarySlot (A.a t) q) i) 3 volume := by
    filter_upwards [hI] with s hs
    rw [← hb₀]
    exact (selected_slots_gradient_memLp (U s) (fun r x => hRep r s hs x) q i).sub
      (selected_slots_gradient_memLp (U 0) (fun r x => hRep r 0 h₀ x) q i)
  have hbD (k : Option Axis) (i : Axis) :
      Tendsto (fun s => lpNorm (partialD (auxiliarySlot (b s) (false,k)) i -
        partialD (auxiliarySlot (A.a t) (false,k)) i) 3 volume) (𝓝 0) (𝓝 0) := by
    let G (s : ℝ) := partialD (auxiliarySlot (b s) (false,k)) i -
      partialD (auxiliarySlot (A.a t) (false,k)) i
    let D := max (B 0) 0 + max (B 0) 0
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    refine tendsto_order.mpr ⟨fun z hz => .of_forall fun _ => hz.trans_le lpNorm_nonneg,
      fun ε hε => ?_⟩
    let M := ε^3 / (D^2 + 1)
    have hM : 0 < M := by dsimp only [M]; positivity
    filter_upwards [hI, hbLp (false,k) i, hPrimal k [i] (by simp) M hM] with s hs hLp hSup
    obtain ⟨hm, hb⟩ := hTwo s hs (false,k) i
    obtain ⟨hm₀, hb₀'⟩ := hTwo 0 h₀ (false,k) i
    rw [hb₀] at hm₀ hb₀'
    have hG : MemLp (G s) 2 volume := hm.sub hm₀
    have hB : lpNorm (G s) 2 volume ≤ D :=
      (lpNorm_sub_le hm (by norm_num)).trans (add_le_add hb hb₀')
    have hPow := lpNorm_three_cube_le_of_sup hG hLp hM.le (fun x => (hSup x).le) hB
    have hLt : M * D^2 < ε^3 := by
      dsimp only [M]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith only [show 0 < ε^3 by positivity]
    exact (pow_lt_pow_iff_left₀ lpNorm_nonneg hε.le (by norm_num : (3 : ℕ) ≠ 0)).mp
      (hPow.trans_lt hLt)
  let a (s : ℝ) := A.solve t (y s)
  obtain ⟨V,hV,hRepA'⟩ := selected_ray_auxiliary_increment A t w hw
  have hRepA : ∀ᶠ s in 𝓝 (0 : ℝ), a s = strongRayAuxiliary (A.a t) (s,V s) := hRepA'
  obtain ⟨S, _, _, hKS, _, _, _, d₀, hd₀, _, _, _, ⟨B₀, hLow⟩, _⟩ :=
    A.moves {t} (isCompact_singleton (x := t))
  have hLow := hLow t (hKS (by simp))
  have haStat : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (y s) 0 (a s) := by
    have hc : Continuous (fun s : ℝ => |s| * xNorm 6 w) := continuous_abs.mul continuous_const
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (by simpa using hd₀)] with s hs
    apply (hLow.2 _ (hyS s) ?_).1
    rw [show y s-A.y t = s • w from by dsimp only [y]; abel, xNorm_smul s (hw 6)]
    exact hs
  have hbStat : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (y s) 0 (b s) :=
    Filter.Eventually.mono (show ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ I from hI) hStat
  have hReps : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ u₁ v₁ : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, dirichletValue 4 (u₁ q) x = auxiliarySlot (a s) q x) ∧
      (∀ q x, dirichletValue 4 (v₁ q) x = auxiliarySlot (b s) q x) := by
    filter_upwards [hI,hRepA] with s hs ha
    refine ⟨U 0 + V s,U s,fun q x => ?_,fun q x => hRep q s hs x⟩
    rw [ha, auxiliarySlot_strongRayAuxiliary, Pi.add_apply, map_add, BoundedContinuousFunction.add_apply,
      hRep q 0 h₀]
    simp only [zero_smul, add_zero, chart.1, nativeAuxiliaryIncrement_slot, Pi.add_apply]
  have hCentre := (A.lift t).2.2.2.2.2.1
  obtain ⟨haV,haD,haLp⟩ := strongRayAuxiliary_value_gradient_convergence
    (fun q => (hCentre.regular _ (auxiliarySlot_mem _ q)).1 1) hV
  have haV' (q : AuxiliarySlot) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖auxiliarySlot (a s) q x - auxiliarySlot (A.a t) q x‖ < ε := by
    filter_upwards [hRepA,haV q ε hε] with s hs h x
    rw [hs]
    exact h x
  have haD' (q : AuxiliarySlot) (i : Axis) :
      Tendsto (fun s => lpNorm (partialD (auxiliarySlot (a s) q) i -
        partialD (auxiliarySlot (A.a t) q) i) 3 volume) (𝓝 0) (𝓝 0) :=
    (haD q i).congr' (hRepA.mono fun s hs => by
      simp only [hs])
  have haLp' (q : AuxiliarySlot) (i : Axis) :
      ∀ᶠ s in 𝓝 (0 : ℝ), MemLp (partialD (auxiliarySlot (a s) q) i -
        partialD (auxiliarySlot (A.a t) q) i) 3 volume :=
    hRepA.mono fun s hs => by
      rw [hs]
      exact haLp s q i
  have haReg : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (y s) (a s) ∧
      ∀ q ∈ auxFields (a s), ContDiff ℝ 2 q :=
    haStat.mono fun s hs => ⟨Energy.regularPoint_of_stationary hs (hyS s),
      fun q hq => (hs.regular q hq).1 2⟩
  obtain ⟨haR,haVC,haDC⟩ := continuation_coordinates_of_uniform_and_l3 A t w hw a haReg
    haV' haD' (Filter.eventually_all.mpr fun q => Filter.eventually_all.mpr (haLp' q))
  let f (s : ℝ) := freezeAuxiliaryMultipliers (a s) (b s)
  have hfReg : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (y s) (f s) ∧
      ∀ q ∈ auxFields (f s), ContDiff ℝ 2 q := by
    filter_upwards [haStat,hbStat] with s hs ht
    obtain ⟨hr,hF⟩ := freezeAuxiliaryMultipliers_regular (hyS s) hs ht
    exact ⟨hr,fun q hq => hF q hq 2⟩
  have hfV (q : AuxiliarySlot) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖auxiliarySlot (f s) q x - auxiliarySlot (A.a t) q x‖ < ε := by
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f, freezeAuxiliaryMultipliers_slot, Bool.false_eq_true, ite_false,
        spatialDerivative, List.foldr_nil] using hPrimal k [] (by simp) ε hε
    · simpa only [f, freezeAuxiliaryMultipliers_slot, ite_true] using haV' (true,k) ε hε
  have hfD (q : AuxiliarySlot) (i : Axis) :
      Tendsto (fun s => lpNorm (partialD (auxiliarySlot (f s) q) i -
        partialD (auxiliarySlot (A.a t) q) i) 3 volume) (𝓝 0) (𝓝 0) := by
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false] using hbD k i
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true] using haD' (true,k) i
  have hfLp : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : AuxiliarySlot, ∀ i : Axis,
      MemLp (partialD (auxiliarySlot (f s) q) i -
        partialD (auxiliarySlot (A.a t) q) i) 3 volume := by
    apply Filter.eventually_all.mpr
    intro q
    apply Filter.eventually_all.mpr
    intro i
    rcases q with ⟨(_ | _), k⟩
    · simpa only [f,freezeAuxiliaryMultipliers_slot,Bool.false_eq_true,ite_false] using hbLp (false,k) i
    · simpa only [f,freezeAuxiliaryMultipliers_slot,ite_true] using haLp' (true,k) i
  obtain ⟨hfR,hfVC,hfDC⟩ := continuation_coordinates_of_uniform_and_l3 A t w hw f hfReg hfV hfD hfLp
  exact continuation_stationary_eq_of_frozenPrimal_coordinates A t w hw a b haStat hbStat hReps
    (by filter_upwards [haR,hfR] with s hs ht; exact ⟨hs.1,ht.1,hs.2.1,ht.2.1,hs.2.2,ht.2.2⟩)
    (fun ε hε => by filter_upwards [haVC ε hε,hfVC ε hε] with s hs ht x; exact ⟨hs x,ht x⟩)
    (fun ε hε => ((tendsto_order.mp haDC).2 ε hε).and ((tendsto_order.mp hfDC).2 ε hε))

end QG.Scalar.Geometry.Dirichlet
