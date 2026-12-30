import QG.Scalar.Geometry.MassVariation.MassRayEntranceAction
import QG.Scalar.Geometry.MassVariation.MassRayEntrancePhysicalGerm
import QG.Scalar.Geometry.MassVariation.MassRaySelectedLift
import QG.Scalar.Geometry.MassVariation.MassRaySelectedSecant

/-! Identify the selected continuation on its actual normalized ray
from strong spatial L² convergence of the selected weak gradients. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.Calibration QG.Approximation

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private baseCoords_continuous from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift

private theorem dirichletWord_value (l : List Axis) {m n : ℕ} (h : l.length+(m+2) ≤ n+2)
    (u : ScalarCompletion (n+2)) :
    ⇑(dirichletValue m (dirichletWord l (m+2) h u)) = spatialDerivative (dirichletValue n u) l := by
  induction l generalizing m with
  | nil =>
    change ⇑(dirichletValue m (dirichletForget _ u)) = ⇑(dirichletValue n u)
    apply congrArg (fun g : BoundedField => ⇑g)
    refine (dense_scalar (n+2)).induction_on u (isClosed_eq ((dirichletValue m).continuous.comp
      (dirichletForget (by simpa using h)).continuous) (dirichletValue n).continuous) ?_
    intro f
    ext x
    simp only [dirichletForget_test, dirichletValue_test]
  | cons i l ih =>
    rw [dirichletWord, ContinuousLinearMap.comp_apply, ← dirichletValue_partialD m i, ih]
    rfl

private theorem represented_auxiliary_smallAux {a : Aux} {u : AuxiliarySlot → ScalarCompletion 6}
    (hu : RepresentsStrongAuxiliary u a) : SmallBranch.smallAux (SmallBranch.auxNorm a + 1) a := by
  refine ⟨fun p => ?_, lt_add_one _⟩
  let f := (auxFields a)[p.1.val]?.getD (0 : Function3)
  have hlen : p.1.val < (auxFields a).length := by simp [auxFields]
  have hf : f ∈ auxFields a := by
    change (auxFields a).getD p.1.val 0 ∈ _
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  obtain ⟨q,hq⟩ := mem_auxFields_iff.mp hf
  let l := List.ofFn p.2.2
  have hl : 0 < l.length ∧ l.length ≤ 3 := by
    simp only [l, List.length_ofFn]
    exact ⟨Nat.succ_pos _,p.2.1.isLt⟩
  change MemLp (spatialDerivative f l) 2 volume
  rw [hq, ← funext (hu q)]
  obtain ⟨i,L,hL⟩ := List.exists_cons_of_ne_nil (l := l) (by
    intro he
    rw [he, List.length_nil] at hl
    exact (lt_irrefl 0) hl.1)
  have hLt : L.length+2 ≤ 6 := by rw [hL, List.length_cons] at hl; omega
  let U := dirichletWord L 2 hLt (u q)
  have he : spatialDerivative (dirichletValue 4 (u q)) L = ⇑(dirichletValue 0 U) :=
    (dirichletWord_value L (m := 0) (n := 4) hLt (u q)).symm
  have hU : MemLp (partialD (dirichletValue 0 U) i) 2 volume := by
    change MemLp (partialD (scalarDerivativeBCF [] (by simp)
      (dirichletForget (le_refl 2) U)) i) 2 volume
    rw [scalarDerivativeBCF_partialD]
    exact (Lp.memLp _).ae_eq (scalarDerivativeBCF_ae_L2 [i] (by simp) (by simp) _).symm
  rw [hL]
  change MemLp (partialD (spatialDerivative (dirichletValue 4 (u q)) L) i) 2 volume
  rw [he]
  exact hU

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem strongRayAuxiliary_value_gradient_convergence {a : Aux}
    (ha : ∀ q : AuxiliarySlot, ContDiff ℝ 1 (auxiliarySlot a q))
    {Z : ℝ → AuxiliarySlot → ScalarCompletion 6} (hZ : Tendsto Z (𝓝 0) (𝓝 0)) :
    let b (s : ℝ) := strongRayAuxiliary a (s,Z s)
    (∀ q : AuxiliarySlot, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (b s) q x - auxiliarySlot a q x‖ < ε) ∧
    (∀ q : AuxiliarySlot, ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm
      (partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot a q) i) 3 volume) (𝓝 0) (𝓝 0)) ∧
    (∀ (s : ℝ) (q : AuxiliarySlot) (i : Axis),
      MemLp (partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot a q) i) 3 volume) := by
  intro b
  have he (s : ℝ) (q : AuxiliarySlot) : auxiliarySlot (b s) q =
      auxiliarySlot a q + dirichletValue 4 (Z s q) := by
    simp only [b, auxiliarySlot_strongRayAuxiliary, nativeAuxiliaryIncrement_slot]
  have hq (q : AuxiliarySlot) : Tendsto (fun s => Z s q) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.mp hZ q
  have hnative (u : ScalarCompletion 6) : Differentiable ℝ (⇑(dirichletValue 4 u)) := by
    change Differentiable ℝ (⇑(scalarDerivativeBCF [] (by simp) (dirichletForget _ u)))
    exact (scalarDerivativeBCF_contDiff _).differentiable one_ne_zero
  have hd (s : ℝ) (q : AuxiliarySlot) (i : Axis) : partialD (auxiliarySlot (b s) q) i -
      partialD (auxiliarySlot a q) i = partialD (dirichletValue 4 (Z s q)) i := by
    rw [he]
    funext x
    simp only [partialD, Pi.sub_apply, fderiv_add ((ha q).differentiable one_ne_zero x)
      (hnative (Z s q) x), add_apply, add_sub_cancel_left]
  let L (i : Axis) : ScalarCompletion 6 →L[ℝ] SpatialLp 3 :=
    scalarDerivativeL3 [i] (by simp) (by simp) ∘L dirichletForget (by decide)
  have hL (i : Axis) (u : ScalarCompletion 6) :
      partialD (dirichletValue 4 u) i =ᵐ[volume] ⇑(L i u) := by
    change partialD (scalarDerivativeBCF [] (by simp) (dirichletForget _ u)) i =ᵐ[volume] _
    rw [scalarDerivativeBCF_partialD]
    exact scalarDerivativeBCF_ae_L3 [i] (by simp) (by simp) _
  refine ⟨?_,?_,fun s q i => ?_⟩
  · intro q ε hε
    have h := (dirichletValue 4).continuous.continuousAt.tendsto.comp (hq q)
    simp only [map_zero] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : BoundedField) hε)] with s hs x
    rw [he, Pi.add_apply, add_sub_cancel_left]
    exact ((dirichletValue 4 (Z s q)).norm_coe_le_norm x).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right, Function.comp_apply] using hs)
  · intro q i
    have h := ((L i).continuous.continuousAt.tendsto.comp (hq q)).norm
    simp only [map_zero, norm_zero] at h
    refine h.congr' (.of_forall fun s => ?_)
    change ‖L i (Z s q)‖ = lpNorm
      (partialD (auxiliarySlot (b s) q) i - partialD (auxiliarySlot a q) i) 3 volume
    rw [hd, Lp.norm_def, eLpNorm_congr_ae (hL i (Z s q)).symm, toReal_eLpNorm]
  · rw [hd]
    exact (Lp.memLp _).ae_eq (hL i (Z s q)).symm

/-- The completed implicit germ supplies the corresponding exact ADM
coordinate convergence, including stationarity and the full L³ rates. -/
private theorem continuation_implicit_coordinates
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (Z U : ℝ → AuxiliarySlot → ScalarCompletion 6) (hZ : Tendsto Z (𝓝 0) (𝓝 0))
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0
      (strongRayAuxiliary (A.a t) (s,Z s)))
    (hU : ∀ s, RepresentsStrongAuxiliary (U s) (strongRayAuxiliary (A.a t) (s,Z s))) :
    let b (s : ℝ) := strongRayAuxiliary (A.a t) (s,Z s)
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (A.y t+s • w) (b s) x).coords
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (A.y t+s • w) (b s) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖V s x - V₀ x‖ < ε) ∧
      Tendsto (fun s => lpNorm (D s-D₀) 3 volume) (𝓝 0) (𝓝 0) := by
  intro b V V₀ D D₀
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  obtain ⟨_,_,hLp⟩ := baseDensityRates_lpNorm_three units
  have hY (s : ℝ) : SmoothEnergy (A.y t+s • w) := fun n => x_add (hy n) (x_smul s (hw n))
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), MemLp (D s) 3 volume := hb.mono fun s hs =>
    (hLp _ _ _ (hY s) hs (represented_auxiliary_smallAux (hU s))).1
  obtain ⟨hv,hg,hgLp⟩ := strongRayAuxiliary_value_gradient_convergence
    (fun q => (hstat.regular _ (auxiliarySlot_mem _ q)).1 1) hZ
  have hD₀ : MemLp D₀ 3 volume := (continuation_centre_rate_spatialJetMemLp A t).memLp []
  refine ⟨?_,canonical_coordinates_tendsto_of_auxiliary hy hw hstat hb hD₀ hmem hv hg (.of_forall hgLp)⟩
  filter_upwards [hb,hmem] with s hs hm
  obtain ⟨hVc,hDc⟩ := baseCoords_continuous hs (hY s)
  exact ⟨hVc,hDc,hm⟩

/-- Strong L² convergence of all eight selected auxiliary gradients
identifies the selected order-six chart with the exact implicit
stationary germ and gives joint smoothness on a signed interval. -/
theorem continuation_selected_entrance_of_weakGradient
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (hn : xNorm 6 w ≤ 1) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hbranch : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hgrad : ∀ q : AuxiliarySlot, ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm (partialD
      (auxiliarySlot (A.solve t (A.y t+s • w)) q - auxiliarySlot (A.a t) q) i) 2 volume) (𝓝 0) (𝓝 0)) :
    (∃ U : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 U 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), RepresentsStrongAuxiliary (U s) (A.solve t (A.y t+s • w))) ∧
    (∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ 4 Z 0 ∧
      (fun s => A.solve t (A.y t+s • w)) =ᶠ[𝓝 (0 : ℝ)] fun s => strongRayAuxiliary (A.a t) (s,Z s)) ∧
    ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
      ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => auxiliarySlot (A.solve t (A.y t+p.1 • w)) q p.2)
        (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  let a (s : ℝ) := A.solve t (A.y t+s • w)
  let I := Metric.ball (0 : ℝ) d
  have hy := (A.lift t).2.1
  have hnear (s : ℝ) (hs : s ∈ I) : xNorm 6 (A.y t+s • w - A.y t) < d := by
    rw [add_comm (A.y t), add_sub_cancel_right, xNorm_smul s (hw 6)]
    have hs' : |s| < d := by simpa only [I, Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hI : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ I := Metric.ball_mem_nhds (0 : ℝ) hd
  have ha : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0 (a s) :=
    hI.mono fun s hs => (hbranch.2 _ (fun n => x_add (hy n) (x_smul s (hw n))) (hnear s hs)).1
  choose W _hW hWa using fun q => onBranch_weakly_continuous_auxiliary_ray hbranch hy hw hn hnear q
  obtain ⟨Z,hZ₀,hZ,hb,_,hJoint⟩ := continuation_entrance_action_germ A t w hw
  let b (s : ℝ) := strongRayAuxiliary (A.a t) (s,Z s)
  obtain ⟨U,hU,hUb⟩ := continuation_auxiliary_ray_dirichlet_germ_of_increment A t Z hZ
  have hUb' (s : ℝ) : RepresentsStrongAuxiliary (U s) (b s) := fun q x => (hUb s q x).symm
  have hrep : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ u v : AuxiliarySlot → ScalarCompletion 6,
      RepresentsStrongAuxiliary u (a s) ∧ RepresentsStrongAuxiliary v (b s) :=
    hI.mono fun s hs => ⟨fun q => W q s, U s, fun q x => hWa q s hs x, hUb' s⟩
  have hZlim : Tendsto Z (𝓝 0) (𝓝 0) := hZ₀ ▸ hZ.continuousAt.tendsto
  obtain ⟨_,har,hav,had⟩ :=
    onBranch_canonical_coordinates_tendsto_of_weakGradient hbranch hd hy hw hn hgrad
  obtain ⟨hbr,hbv,hbd⟩ := continuation_implicit_coordinates A t w hw Z U hZlim hb hUb'
  have hEq : a =ᶠ[𝓝 (0 : ℝ)] b := by
    apply continuation_stationary_secant_eventually_eq A t w hw a b ha hb hrep
    intro ε hε
    apply continuation_stationary_secant_eventually_kernelBound A t w hw a b ha hb hε
    · filter_upwards [har,hbr] with s hs ht
      exact ⟨hs.1,ht.1,hs.2.1,ht.2.1,hs.2.2,ht.2.2⟩
    · intro e he
      filter_upwards [hav e he,hbv e he] with s hs ht x
      exact ⟨hs x,ht x⟩
    · intro e he
      exact ((tendsto_order.mp had).2 e he).and ((tendsto_order.mp hbd).2 e he)
  refine ⟨⟨U,hU,hEq.mono (fun s hs => ?_)⟩,⟨Z,hZ₀,hZ,hEq⟩,?_⟩
  · change RepresentsStrongAuxiliary (U s) (a s)
    rw [hs]
    exact hUb' s
  obtain ⟨ρ,hρ,hJoint⟩ := hJoint
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hEq
  refine ⟨min r ρ,lt_min hr hρ,fun q => ?_⟩
  refine ((hJoint q).mono (prod_mono (Metric.ball_subset_ball (min_le_right r ρ)) Subset.rfl)).congr ?_
  intro p hp
  exact congrArg (fun c => auxiliarySlot c q p.2) (he (Metric.ball_subset_ball (min_le_left r ρ) hp.1))

/-- Strong L² convergence on the normalized rays of the actual finite
covariance decompositions gives the full action Hessians in the
original unnormalized directions. -/
theorem continuation_finite_covariance_hessians_of_weakGradient
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hgrad : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir i)
      ∀ q : AuxiliarySlot, ∀ j : Axis, Tendsto (fun s : ℝ => lpNorm (partialD
        (auxiliarySlot (A.solve a (packet (A.y a) v s)) q - auxiliarySlot (A.a a) q) j)
        2 volume) (𝓝 0) (𝓝 0)) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I,_,_,hKI,_,_,_,d,hd,_,_,_,⟨B,hB⟩,_⟩ := A.moves K hK
  apply continuation_finite_covariance_hessians_of_dirichlet_lift_germs A hK D
  intro a ha n i
  let w := toEnergy units (normalizedCovariance ((D a n).dir i))
  have hv : SmoothEnergy (toEnergy units ((D a n).dir i)) := ((D a n).regular i).2
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  obtain ⟨⟨U,hU,hrep⟩,_⟩ := continuation_selected_entrance_of_weakGradient A a w hw hn hd
    (hB a (hKI ha)) (hgrad a ha n i)
  exact ⟨U,hU,hrep.mono fun s hs q x => (hs q x).symm⟩

end QG.Scalar.Geometry.Dirichlet
