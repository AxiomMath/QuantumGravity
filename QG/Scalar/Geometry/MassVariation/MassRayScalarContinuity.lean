import QG.Scalar.Geometry.MassVariation.MassRaySelectedScalarComparison

/-! The original scalar selected branch is continuous in the primal
values and their spatial L³ rates at every interior date on the ray. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.Calibration

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 2048

private theorem scalarOnly_affine {y w : Amp} (hy : ScalarOnly y) (hw : ScalarOnly w)
    (s : ℝ) : ScalarOnly (y+s • w) := by
  filter_upwards [hy,hw] with k hk hkw
  intro i j
  simp [hk i j, hkw i j]

private theorem onBranch_recenter {y u : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hu : SmoothEnergy u) :
    Canonical.BH.onBranch u (solve u) 6 (d - xNorm 6 (u-y)) B solve := by
  refine ⟨rfl, fun z hz hnear => hbranch.2 z hz ?_⟩
  have he : z-y = (z-u)+(u-y) := by abel
  calc
    xNorm 6 (z-y) = xNorm 6 ((z-u)+(u-y)) := congrArg (xNorm 6) he
    _ ≤ xNorm 6 (z-u) + xNorm 6 (u-y) := xNorm_add_le (x_sub (hz 6) (hu 6)) (x_sub (hu 6) (hy 6))
    _ < d := by linarith only [hnear]

/-- The original finite affine direction stays scalar. Every interior
point of its chart interval has uniform primal value limits and strong
Lebesgue L³ limits of the actual primal rates. -/
theorem onBranch_scalar_primal_continuous_at
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (hys : ScalarOnly y) (hws : ScalarOnly w)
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
  have hs (s : ℝ) : ScalarOnly (u+s • w) := scalarOnly_affine (scalarOnly_affine hys hws t) hws s
  have hv := onBranch_scalar_primal_uniform hc hr hu hw hn (fun s _ => hs s)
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

/-- For finite covariance lists consisting of scalar directions, the
selected covariance Hessians on the continued wide chart follow on the
same compact date set. The common chart radius and jet envelope are the
ones in the actual continuation. -/
theorem continuation_scalar_covariance_hessians
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hscalar : ∀ a ∈ K, ∀ n, ∀ e : Fin (D a n).size,
      ScalarOnly (toEnergy units (normalizedCovariance ((D a n).dir e)))) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I,_,_,hKI,_,_,_,d,hd,_,_,_,⟨B,hB⟩,_⟩ := A.moves K hK
  apply continuation_finite_covariance_hessians_of_primal_uniform A hK D
  intro a ha n i
  dsimp only
  intro k
  let w := toEnergy units (normalizedCovariance ((D a n).dir i))
  have hv := ((D a n).regular i).2
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  exact onBranch_scalar_primal_uniform (hB a (hKI ha)) hd (A.lift a).2.1 hw hn
    (fun s _ => scalarOnly_affine (A.lift a).1 (hscalar a ha n i) s) k [] (by simp)

end QG.Scalar.Geometry.Dirichlet
