import QG.Scalar.Geometry.MassVariation.MassRayScalarVacuumLimit
import QG.Scalar.Geometry.MassVariation.MassRaySelectedNoEscape
import QG.Scalar.Geometry.MassVariation.MassRayUniformPrimalHessians

/-! The actual scalar selected affine ray agrees globally in space with
the stationary order-six germ, without any spatial rotation premise. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.Calibration

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

/-- Uniform spatial convergence through three derivatives on an actual
scalar-only affine chart ray. The signed parameter approaches its center,
and the bounds used for the extraction are the zeroth chart bounds. -/
theorem onBranch_scalar_primal_uniform
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (hScalar : ∀ s ∈ Metric.ball (0 : ℝ) d, ScalarOnly (y + s • w)) :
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
    scalar_stationary_translated_primal_limit_eq_zero hy hw s hs shift hshift
      (fun n => solve (y+s n • w)) (fun n => hstat _ (hsI n)) (fun n => hScalar _ (hsI n))
      (U ∘ s) (fun n q x => hRep q (s n) (hsI n) x) V hLimit
  have hConv := strongAuxiliary_uniform_primal_of_translated_limits hI U hBound hWeak hClassify
  intro k l hl ε hε
  filter_upwards [hI, hConv k l hl ε hε] with s hs h x
  have hsR : (⇑(dirichletValue 4 (U s (false,k))) : Function3) =
      auxiliarySlot (solve (y+s • w)) (false,k) := funext (hRep (false,k) s hs)
  have h₀R : (⇑(dirichletValue 4 (U 0 (false,k))) : Function3) =
      auxiliarySlot a (false,k) := funext (hCenter (false,k))
  simpa only [hsR, h₀R] using h x

/-- A scalar-only affine ray through the actual continuation entrance has
the exact selected order-six stationary germ. The four potentials need
no additional norm comparison hypothesis. -/
theorem continuation_selected_scalar_entrance
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (hn : xNorm 6 w ≤ 1) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (hbranch : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hScalar : ∀ s ∈ Metric.ball (0 : ℝ) d, ScalarOnly (A.y t+s • w)) :
    ∃ U : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 U 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ q x,
        dirichletValue 4 (U s q) x = auxiliarySlot (A.solve t (A.y t+s • w)) q x) ∧
      ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
        ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => auxiliarySlot (A.solve t (A.y t+p.1 • w)) q p.2)
          (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  apply continuation_selected_entrance_of_primal_uniform A t w hw hn hd hbranch
  exact fun k => onBranch_scalar_primal_uniform hbranch hd (A.lift t).2.1 hw hn hScalar k [] (by simp)

end QG.Scalar.Geometry.Dirichlet
