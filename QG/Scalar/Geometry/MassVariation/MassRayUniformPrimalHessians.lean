import QG.Scalar.Geometry.MassVariation.MassRaySelectedPrimalGerm
import QG.Scalar.Geometry.MassVariation.MassRayPrimalGradientInterpolation
import QG.Scalar.Geometry.MassVariation.MassRayMixed

/-! Uniform convergence of the selected primal values supplies the
selected space-time germ and the finite covariance action Hessians. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.Calibration

set_option synthInstance.maxSize 2048

/-- At a radial continuation entrance, uniform convergence of the
selected primal values on a normalized smooth affine ray identifies
the full selected stationary germ on an open signed interval. -/
theorem continuation_selected_entrance_of_primal_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (hn : xNorm 6 w ≤ 1) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hbranch : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hvalue : ∀ k : Option Axis, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (A.solve t (A.y t+s • w)) (false,k) x -
        auxiliarySlot (A.a t) (false,k) x‖ < ε) :
    ∃ U : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 U 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ q x,
        dirichletValue 4 (U s q) x = auxiliarySlot (A.solve t (A.y t+s • w)) q x) ∧
      ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
        ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => auxiliarySlot (A.solve t (A.y t+p.1 • w)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) :=
  continuation_selected_entrance_of_primal_uniform_and_l3 A t w hw hn hd hbranch hvalue
    (fun k i => onBranch_gradient_three_tendsto_of_uniform_values hbranch hd
      (A.lift t).2.1 hw hn (false,k) (hvalue k) i)

/-- The pointwise first parameter jet of every actual selected
auxiliary field is spatially smooth and has an order-six Dirichlet
representative, including Lebesgue L⁶ integrability. -/
theorem continuation_selected_first_spatial_jet_of_primal_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (hn : xNorm 6 w ≤ 1) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hbranch : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hvalue : ∀ k : Option Axis, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (A.solve t (A.y t+s • w)) (false,k) x -
        auxiliarySlot (A.a t) (false,k) x‖ < ε) :
    ∃ ρ > (0 : ℝ), ∀ s ∈ Metric.ball (0 : ℝ) ρ, ∀ q : AuxiliarySlot,
      let J := auxiliarySlot (parameterJetAux (fun r => A.solve t (A.y t+r • w)) 1 s) q
      (∀ m : ℕ, ContDiff ℝ m J) ∧ MemLp J 6 volume ∧
        ∃ v : ScalarCompletion 6, ∀ x, dirichletValue 4 v x = J x := by
  obtain ⟨U,hU,hrep,ρ,hρ,hJ⟩ := continuation_selected_entrance_of_primal_uniform A t w hw hn hd
    hbranch hvalue
  have hdiff : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q,
      DifferentiableAt ℝ (fun z => U z q) s :=
    (hU.eventually (by simp)).mono fun _ hs q =>
      (contDiffAt_pi.mp hs q).differentiableAt (by norm_num)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp (hrep.and hdiff)
  refine ⟨min r ρ,lt_min hr hρ,fun s hs q => ?_⟩
  let J := auxiliarySlot (parameterJetAux (fun r => A.solve t (A.y t+r • w)) 1 s) q
  have hsR := Metric.ball_subset_ball (min_le_left r ρ) hs
  have hsρ := Metric.ball_subset_ball (min_le_right r ρ) hs
  let W (q : AuxiliarySlot) := deriv (fun z => U z q) s
  have hRep (x : Space3) : dirichletValue 4 (W q) x = J x := by
    let L : ScalarCompletion 6 →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue 4
    have hEq : (fun u => auxiliarySlot (A.solve t (A.y t+u • w)) q x) =ᶠ[𝓝 s]
        (fun z => L (U z q)) :=
      Filter.Eventually.mono (show ∀ᶠ u in 𝓝 s, u ∈ Metric.ball (0 : ℝ) r from
        Metric.isOpen_ball.mem_nhds hsR) (fun u hu => ((hR hu).1 q x).symm)
    have hD := L.hasFDerivAt.comp_hasDerivAt s ((hR hsR).2 q).hasDerivAt
    dsimp only [J]
    rw [parameterJetAux_apply,iteratedDeriv_one]
    exact (hD.congr_of_eventuallyEq hEq).deriv.symm
  refine ⟨fun m => ?_,?_,⟨W q,hRep⟩⟩
  · have h := contDiffOn_iterated_timeDeriv_of_joint Metric.isOpen_ball (n := m) (k := 1)
      ((hJ q).of_le (by simp))
    have hSlice : ContDiff ℝ m (fun x : Space3 => (s,x)) := contDiff_const.prodMk contDiff_id
    have h := h.comp (s := (univ : Set Space3)) hSlice.contDiffOn (fun x _ => ⟨hsρ,mem_univ x⟩)
    rw [contDiffOn_univ] at h
    change ContDiff ℝ m J
    rw [show J = (fun x => iteratedDeriv 1
      (fun u => auxiliarySlot (A.solve t (A.y t+u • w)) q x) s) from
      funext (parameterJetAux_apply _ 1 s q)]
    exact h
  · have h := (nativeAuxiliaryIncrement_dirichlet W q).2.2.2
    simpa only [nativeAuxiliaryIncrement_slot,funext hRep] using h

/-- Uniform convergence of the four primal potentials suffices for
the original finite covariance Hessians. The chart radius and its
order-six envelope are the ones on the compact set of entrance dates. -/
theorem continuation_finite_covariance_hessians_of_primal_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hprimal : ∀ a ∈ K, ∀ n, ∀ e : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir e)
      let b (s : ℝ) := A.solve a (packet (A.y a) v s)
      ∀ k : Option Axis, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
        ‖auxiliarySlot (b s) (false,k) x - auxiliarySlot (A.a a) (false,k) x‖ < ε) :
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
  obtain ⟨_,_,_,ρ,hρ,h⟩ := continuation_selected_entrance_of_primal_uniform A a w
    (normalizedCovariance_smooth hv) (normalizedCovariance_xNorm hv) hd (hB a (hKI ha))
    (hprimal a ha n e)
  exact ⟨ρ,hρ,fun q => (h q).of_le (by simp)⟩

end QG.Scalar.Geometry.Dirichlet
