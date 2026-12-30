import QG.Scalar.Scattering.Collision.Generators.DuhamelJetStrongLimit
import QG.Scalar.Scattering.Collision.Mixed.WeightedPhysicalExitHigherLogJets

/-! Passing the smooth finite occupation approximations to the physical
crossing. Pointwise strong convergence suffices on the open mass chart. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Scattering

open private norm_duhamel_taylor_sub_le from QG.Scalar.Scattering.Collision.Generators.DuhamelJetStrongLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem tendsto_deriv_of_duhamelJetBounds
    (F G H : ℕ → ℝ → E) (f : ℝ → E) {x r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hF : ∀ N y, y ∈ Metric.ball x r → HasDerivAt (F N) (G N y) y)
    (hG : ∀ N y, y ∈ Metric.ball x r → HasDerivAt (G N) (H N y) y)
    (hB : ∀ N y, y ∈ Metric.ball x r → ‖H N y‖ ≤ C)
    (hf : ∀ y ∈ Metric.ball x r, Tendsto (fun N => F N y) atTop (𝓝 (f y))) :
    HasDerivAt f (deriv f x) x ∧ Tendsto (fun N => G N x) atTop (𝓝 (deriv f x)) := by
  have hCauchy : CauchySeq (fun N => G N x) := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨d,hd,hdr⟩ := exists_between (lt_min hr (show 0 < ε / (4*(C+1)) by positivity))
    have hSmall : C*d < ε/4 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 4*(C+1))).mp (lt_min_iff.mp hdr).2
      nlinarith
    have hy : x+d ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
      exact (lt_min_iff.mp hdr).1
    have hSeg : uIcc x (x+d) ⊆ Metric.ball x r := by
      intro z hz
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      exact (abs_sub_left_of_mem_uIcc hz).trans_lt hy
    let D := fun n => F n (x+d) - F n x
    have ht : CauchySeq D :=
      ((hf _ hy).sub (hf x (Metric.mem_ball_self hr))).cauchySeq
    have hD (n : ℕ) : dist (D n) (d • G n x) ≤ C*d^2 := by
      rw [dist_eq_norm]
      simpa only [D, add_sub_cancel_left, Real.norm_of_nonneg hd.le] using
        norm_duhamel_taylor_sub_le hC (fun z hz => hF n z (hSeg hz))
          (fun z hz => hG n z (hSeg hz)) (fun z hz => hB n z (hSeg hz))
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht (d*ε/2) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    apply lt_of_mul_lt_mul_left _ hd.le
    calc
      _ = dist (d • G n x) (d • G m x) := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le]
      _ ≤ dist (d • G n x) (D n) + dist (D n) (D m) + dist (D m) (d • G m x) :=
        dist_triangle4 _ _ _ _
      _ ≤ C*d^2 + d*ε/2 + C*d^2 :=
        add_le_add (add_le_add ((dist_comm _ _).trans_le (hD n)) (hN n hn m hm).le) (hD m)
      _ < d*ε := by nlinarith [mul_lt_mul_of_pos_right hSmall hd]
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hCauchy
  have h := hasDerivAt_duhamelJetStrongLimit F G H f g hr hC hF hG hB hf hg
  rw [h.deriv]
  exact ⟨h,hg⟩

/-- A strong limit on an open chart inherits the derivatives of every
order, with the same pointwise continuous majorants as the finite cuts.
The assertion is for Banach-valued functions, in particular for the
measured angular product space. -/
theorem contDiffOn_duhamelJetStrongLimit {s : Set ℝ} (hs : IsOpen s)
    (F : ℕ → ℝ → E) (f : ℝ → E) (B : ℕ → ℝ → ℝ)
    (hF : ∀ N, ContDiffOn ℝ ∞ (F N) s)
    (hB : ∀ j, ContinuousOn (B j) s)
    (hBound : ∀ N j x, x ∈ s → ‖iteratedDeriv j (F N) x‖ ≤ B j x)
    (hf : ∀ x ∈ s, Tendsto (fun N => F N x) atTop (𝓝 (f x))) :
    ContDiffOn ℝ ∞ f s ∧ ∀ j x, x ∈ s →
      Tendsto (fun N => iteratedDeriv j (F N) x) atTop (𝓝 (iteratedDeriv j f x)) ∧
        ‖iteratedDeriv j f x‖ ≤ B j x := by
  let J (k N : ℕ) := iteratedDeriv k (F N)
  let g (k : ℕ) := iteratedDeriv k f
  have hJ (k N : ℕ) : ContDiffOn ℝ ∞ (J k N) s := by
    induction k with
    | zero => simpa only [J,iteratedDeriv_zero] using hF N
    | succ k ih =>
      simpa only [J,iteratedDeriv_succ] using (contDiffOn_infty_iff_deriv_of_isOpen hs).mp ih |>.2
  have hd (k N : ℕ) (x : ℝ) (hx : x ∈ s) : HasDerivAt (J k N) (J (k+1) N x) x := by
    have h := ((contDiffOn_infty_iff_deriv_of_isOpen hs).mp (hJ k N)).1.differentiableAt (hs.mem_nhds hx)
    simpa only [J,iteratedDeriv_succ] using h.hasDerivAt
  have step (k : ℕ) (h : ∀ y ∈ s, Tendsto (fun N => J k N y) atTop (𝓝 (g k y)))
      (x : ℝ) (hx : x ∈ s) :
      HasDerivAt (g k) (g (k+1) x) x ∧
        Tendsto (fun N => J (k+1) N x) atTop (𝓝 (g (k+1) x)) := by
    let C := B (k+2) x + 1
    have hC : 0 ≤ C := (norm_nonneg _).trans ((hBound 0 (k+2) x hx).trans (by unfold C; linarith))
    have hNear : ∀ᶠ y in 𝓝 x, B (k+2) y < C :=
      ((hB _).continuousAt (hs.mem_nhds hx)).eventually (gt_mem_nhds (by unfold C; linarith))
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) hNear)
    have hstep := tendsto_deriv_of_duhamelJetBounds (J k) (J (k+1)) (J (k+2)) (g k) hr hC
      (fun N y hy => hd k N y (hBall hy).1) (fun N y hy => hd (k+1) N y (hBall hy).1)
      (fun N y hy => (hBound N _ y (hBall hy).1).trans (hBall hy).2.le)
      (fun y hy => h y (hBall hy).1)
    simpa only [g, iteratedDeriv_succ] using hstep
  have hLimit (k : ℕ) : ∀ x ∈ s, Tendsto (fun N => J k N x) atTop (𝓝 (g k x)) := by
    induction k with
    | zero => simpa only [g,J,iteratedDeriv_zero] using hf
    | succ k ih => exact fun x hx => (step k ih x hx).2
  refine ⟨contDiffOn_infty.mpr fun n => ?_,fun k x hx => ⟨hLimit k x hx,?_⟩⟩
  · have h := contDiffOn_of_prescribed_logJets hs g n
      (fun j _ x hx => (step j (hLimit j) x hx).1.continuousAt.continuousWithinAt)
      (fun j _ x hx => (step j (hLimit j) x hx).1)
    simpa only [g,iteratedDeriv_zero] using h
  · exact le_of_tendsto (hLimit k x hx).norm (Eventually.of_forall fun N => hBound N k x hx)

end QG.Scalar.Scattering
