import QG.Boson.WickForm
import QG.Boson.PhaseGroup.Limit

/-! Strong convergence of the two signs of the Wick exponential. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} (S : Sectors H) (b : WhiteBasis)

namespace WickForm
variable (P : WickForm)

def step (t : ℝ) (n : ℕ) := S.cylinder b (P.measurable b n) t

theorem step_M (t : ℝ) (n : ℕ) (u : realFrameSpace) (v : H.E) :
    P.step S b t n (S.M u v) = S.M u (P.step S b t n v) := S.cylinder_M _ _ _ _ _

theorem step_cauchy (t : ℝ) (u : realFrameSpace) :
    CauchySeq (fun n => P.step S b t n (S.M u S.vac)) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hp : 0 < t^2 + 1 := by positivity
  obtain ⟨N,hN⟩ := P.cauchy b (ε^2 / (t^2+1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hm := (P.mem b N).comp_measurePreserving (initial_preserving hn)
  have hi := (P.mem b n).sub hm
  have he := S.cylinder_dist b (P.measurable b n)
    ((P.measurable b N).comp (initial_preserving hn).measurable)
    ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi) t
  have hx := hN N le_rfl n hn
  rw [lt_div_iff₀ hp, mul_comm, add_mul, one_mul] at hx
  rw [step_M, step_M, LinearIsometryEquiv.dist_map]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  unfold step
  rw [S.cylinder_initial _ (P.measurable b N) hn]
  refine he.trans_lt (lt_of_le_of_lt ?_ hx)
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem phase_exists (t : ℝ) :
    ∃ V : Unitary H H, ∀ v, Tendsto (fun n => P.step S b t n v) atTop (𝓝 (V v)) := by
  apply unitary_limit S.M_total _ (P.step_cauchy S b t)
  intro u
  simp only [step, S.cylinder_symm]
  exact P.step_cauchy S b (-t) u

def action (t : ℝ) : Unitary H H := (P.phase_exists S b t).choose

theorem tendsto (t : ℝ) (v : H.E) :
    Tendsto (fun n => P.step S b t n v) atTop (𝓝 (P.action S b t v)) :=
  (P.phase_exists S b t).choose_spec v

theorem group (t s : ℝ) (v : H.E) :
    P.action S b t (P.action S b s v) = P.action S b (t+s) v := by
  have h := unitary_tendsto_apply (P.tendsto S b t) (P.tendsto S b s v)
  exact tendsto_nhds_unique (h.congr (fun n => S.cylinder_group b (P.measurable b n) t s v))
    (P.tendsto S b (t+s) v)

theorem action_zero (v : H.E) : P.action S b 0 v = v := by
  apply (P.action S b 0).injective
  rw [group, zero_add]

theorem commutes (t : ℝ) (T : Op H) (ht : ∀ u v, T (S.M u v) = S.M u (T v)) (v : H.E) :
    T (P.action S b t v) = P.action S b t (T v) := by
  refine tendsto_nhds_unique (((T.continuous.tendsto _).comp (P.tendsto S b t v)).congr ?_)
    (P.tendsto S b t (T v))
  intro n
  exact S.joint_intertwine b T ht (bb_comp (waveBB t) (P.measurable b n)) v

theorem action_M (t : ℝ) (u : realFrameSpace) (v : H.E) :
    P.action S b t (S.M u v) = S.M u (P.action S b t v) :=
  (P.commutes S b t (unitaryOp (S.M u)) (S.M_comm u) v).symm

theorem vac_bound (t : ℝ) :
    ‖P.action S b t S.vac - S.vac‖ ≤ Real.sqrt (P.moment b) * |t| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq_abs, Real.sq_sqrt (P.moment_nonneg b), mul_comm]
  apply le_of_tendsto (((P.tendsto S b t S.vac).sub_const S.vac).norm.pow 2)
  exact Eventually.of_forall fun n =>
    (S.cylinder_small b (P.measurable b n) (P.mem b n) t).trans
      (mul_le_mul_of_nonneg_left (P.bound b n) (sq_nonneg _))

theorem orbit_bound (u : realFrameSpace) (t : ℝ) :
    ‖P.action S b t (S.M u S.vac) - S.M u S.vac‖ ≤ Real.sqrt (P.moment b) * |t| := by
  rw [action_M, ← map_sub, LinearIsometryEquiv.norm_map]
  exact P.vac_bound S b t

end WickForm
end QG.Boson
