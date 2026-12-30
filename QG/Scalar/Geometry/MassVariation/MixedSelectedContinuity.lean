import QG.Scalar.Geometry.MassVariation.MixedTranslatedConstraints
import QG.Scalar.Geometry.Spacetime.ConformalMetricLapse
import QG.Scalar.Geometry.MassVariation.MassRaySelectedNoEscape
import QG.Scalar.Geometry.MassVariation.MassRayUniformPrimalHessians

/-! Elimination of translated primal profiles and the selected mixed
germ, conditional on rigidity of a nonnegative scalar vacuum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.Calibration

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

/-- The actual mixed ADM derivatives reduce every escaping translated
primal profile to scalar conformal rigidity. -/
theorem mixed_stationary_translated_primal_limit_eq_zero_of_scalar_rigidity
    (hRigidity : ∀ h : Function3, ContDiff ℝ 4 h → (∀ x, 0 ≤ h x) →
      Tendsto h (Bornology.cobounded Space3) (𝓝 1) →
      (∀ i, MemLp (partialD h i) 2 volume) →
      (∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0) →
      h = 1)
    {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (shift : ℕ → Space3)
    (hs : Tendsto shift atTop (Bornology.cobounded Space3))
    (a : ℕ → Aux) (ha : ∀ n, Energy.Stationary units (y + t n • w) 0 (a n))
    (U : ℕ → AuxiliarySlot → ScalarCompletion 6) (hU : ∀ n, RepresentsStrongAuxiliary (U n) (a n))
    (V : AuxiliarySlot → ScalarCompletion 6) (hLimit : ∀ q (l : List Axis), l.length ≤ 3 →
      ∀ K : Set Space3, IsCompact K → TendstoUniformlyOn
        (fun n => spatialDerivative (dirichletValue 4 (strongAuxiliaryShift (shift n) (U n) q)) l)
        (spatialDerivative (dirichletValue 4 (V q)) l) atTop K) :
    ∀ k : Option Axis, dirichletValue 4 (V (false,k)) = 0 := by
  obtain ⟨hNonneg, hMomentum, hLapse⟩ :=
    mixed_stationary_translated_primal_constraints hy hw t ht shift hs a ha U hU V hLimit
  refine nonnegative_vacuum_primal_profile_of_scalar_rigidity V hRigidity hNonneg
    (fun i x _ => hMomentum i x) ?_
  intro x
  dsimp only
  intro hx
  exact polynomial_lapse_of_conformal_vacuum
    (contDiff_const.add ((orderSix_value_contDiff_four _).of_le (by decide)))
    hx (radialLongitudinal_trace _ x) (hLapse x hx)

/-- Uniform spatial convergence through three derivatives on an actual
mixed affine chart ray, under the scalar rigidity premise. The signed parameter approaches its center,
and the bounds used for the extraction are the zeroth chart bounds. -/
theorem onBranch_mixed_primal_uniform_of_scalar_rigidity
    (hRigidity : ∀ h : Function3, ContDiff ℝ 4 h → (∀ x, 0 ≤ h x) →
      Tendsto h (Bornology.cobounded Space3) (𝓝 1) →
      (∀ i, MemLp (partialD h i) 2 volume) →
      (∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0) →
      h = 1)
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    :
    ∀ (k : Option Axis) (l : List Axis), l.length ≤ 3 → ∀ ε > (0 : ℝ),
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
        ‖spatialDerivative (auxiliarySlot (solve (y+s • w)) (false,k)) l x -
          spatialDerivative (auxiliarySlot a (false,k)) l x‖ < ε := by
  let I := Metric.ball (0 : ℝ) d
  have hI : I ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hd
  have hnear (s : ℝ) (hs : s ∈ I) : xNorm 6 (y + s • w - y) < d := by
    rw [add_comm y, add_sub_cancel_right, xNorm_smul s (hw 6)]
    have hs' : |s| < d := by simpa only [I, Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hstat (s : ℝ) (hs : s ∈ I) : Energy.Stationary units (y+s • w) 0 (solve (y+s • w)) :=
    (hbranch.2 _ (fun m => x_add (hy m) (x_smul s (hw m))) (hnear s hs)).1
  choose M hM u hu hWeak hRep using
    fun q => onBranch_weakly_continuous_auxiliary_ray_bounded hbranch hy hw hn hnear q
  let U (s : ℝ) (q : AuxiliarySlot) := u q s
  let C := ∑ q, M q
  have hBound (s : ℝ) (hs : s ∈ I) : ‖U s‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun q _ => hM q)).mpr
    intro q
    exact (hu q s hs).trans (Finset.single_le_sum (fun r _ => hM r) (Finset.mem_univ q))
  have hCenter : RepresentsStrongAuxiliary (U 0) a := by
    intro q x
    simpa only [U, zero_smul, add_zero, hbranch.1] using hRep q 0 (mem_of_mem_nhds hI) x
  have hClassify (s : ℕ → ℝ) (shift : ℕ → Space3) (V : AuxiliarySlot → ScalarCompletion 6)
      (hsI : ∀ n, s n ∈ I) (hs : Tendsto s atTop (𝓝 0))
      (hshift : Tendsto shift atTop (Bornology.cobounded Space3))
      (hLimit : ∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ 3 → ∀ K : Set Space3, IsCompact K →
        TendstoUniformlyOn (fun n => spatialDerivative
          (dirichletValue 4 (strongAuxiliaryShift (shift n) (U (s n)) q)) l)
          (spatialDerivative (dirichletValue 4 (V q)) l) atTop K) :
      ∀ k : Option Axis, dirichletValue 4 (V (false,k)) = 0 :=
    mixed_stationary_translated_primal_limit_eq_zero_of_scalar_rigidity hRigidity hy hw s hs shift hshift
      (fun n => solve (y+s n • w)) (fun n => hstat _ (hsI n))
      (U ∘ s) (fun n q x => hRep q (s n) (hsI n) x) V hLimit
  have hConv := strongAuxiliary_uniform_primal_of_translated_limits hI U hBound hWeak hClassify
  intro k l hl ε hε
  filter_upwards [hI, hConv k l hl ε hε] with s hs h x
  have hsR : (⇑(dirichletValue 4 (U s (false,k))) : Function3) =
      auxiliarySlot (solve (y+s • w)) (false,k) := funext (hRep (false,k) s hs)
  have h₀R : (⇑(dirichletValue 4 (U 0 (false,k))) : Function3) =
      auxiliarySlot a (false,k) := funext (hCenter (false,k))
  simpa only [hsR, h₀R] using h x

/-- A mixed affine ray through the actual continuation entrance has
the exact selected order-six stationary germ. The four potentials need
no additional norm comparison hypothesis. -/
theorem continuation_selected_mixed_entrance_of_scalar_rigidity
    (hRigidity : ∀ h : Function3, ContDiff ℝ 4 h → (∀ x, 0 ≤ h x) →
      Tendsto h (Bornology.cobounded Space3) (𝓝 1) →
      (∀ i, MemLp (partialD h i) 2 volume) →
      (∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0) →
      h = 1)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (hn : xNorm 6 w ≤ 1) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hbranch : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    :
    ∃ U : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 U 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ q x,
        dirichletValue 4 (U s q) x = auxiliarySlot (A.solve t (A.y t+s • w)) q x) ∧
      ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
        ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => auxiliarySlot (A.solve t (A.y t+p.1 • w)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  apply continuation_selected_entrance_of_primal_uniform A t w hw hn hd hbranch
  exact fun k => onBranch_mixed_primal_uniform_of_scalar_rigidity hRigidity hbranch hd (A.lift t).2.1 hw hn k [] (by simp)

end QG.Scalar.Geometry.Dirichlet
