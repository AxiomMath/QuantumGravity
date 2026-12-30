import QG.ScalarModel.WordArray
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Strong group from symmetric finite-count compressions with propagation one. -/

noncomputable section
open Filter NormedSpace Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Scattering.FiniteCount
open ScalarModel

/-- Consistent symmetric cutoffs on an increasing count filtration.
Consistency is required only once a single raising step fits in the cutoff. -/
structure Action (H : Hilbert) where
  core : ℕ → Submodule ℂ H.E
  mono : Monotone core
  dense : Dense (⋃ n, (core n : Set H.E))
  compression : ℕ → Op H
  selfAdjoint : ∀ N, IsSelfAdjoint (compression N)
  C : ℝ
  C_pos : 0 < C
  norm_le : ∀ N, ‖compression N‖ ≤ C * ((N : ℝ) + 1)
  propagate : ∀ {N n v}, n + 1 ≤ N → v ∈ core n → compression N v ∈ core (n+1)
  consistent : ∀ {N n v}, n + 1 ≤ N → v ∈ core n →
    compression N v = compression (n+1) v

variable {H : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

namespace Action

def evolve (A : Action H) (N : ℕ) (t : ℝ) : Op H :=
  exp (t • (Complex.I • A.compression N))

theorem evolve_norm (A : Action H) (N : ℕ) (t : ℝ) (v : H.E) :
    ‖A.evolve N t v‖ = ‖v‖ := by
  have hskew : t • (Complex.I • A.compression N) ∈ skewAdjoint (Op H) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, (A.selfAdjoint N).star_eq]
    simp [Complex.conj_I]
  have hu := (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hskew)).1
  exact ((A.evolve N t).norm_map_iff_adjoint_comp_self.mpr hu) v

theorem evolve_add (A : Action H) (N : ℕ) (s t : ℝ) (v : H.E) :
    A.evolve N s (A.evolve N t v) = A.evolve N (s+t) v := by
  have hcomm := ((Commute.refl (Complex.I • A.compression N)).smul_left s).smul_right t
  simp only [evolve, add_smul, exp_add_of_commute hcomm]
  rfl

theorem evolve_zero (A : Action H) (N : ℕ) (v : H.E) : A.evolve N 0 v = v := by
  simp [evolve]

theorem evolve_continuous (A : Action H) (N : ℕ) (v : H.E) :
    Continuous (fun t : ℝ => A.evolve N t v) := by
  unfold evolve
  exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const

private theorem pow_mem (A : Action H) {n N : ℕ} {v : H.E} (hv : v ∈ A.core n) :
    ∀ {j}, n+j ≤ N → (A.compression N ^ j) v ∈ A.core (n+j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hv
  | succ j ih =>
    intro h
    rw [pow_succ', mul_apply_eq_comp]
    exact A.propagate h (ih (by omega))

/-- Agreement of the `j`th power on a core vector when all raising steps
are contained in both cutoffs. -/
theorem pow_eq (A : Action H) {n N M : ℕ} {v : H.E} (hv : v ∈ A.core n) :
    ∀ {j}, n+j ≤ N → n+j ≤ M → (A.compression N ^ j) v = (A.compression M ^ j) v := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hN hM
    have hj : n+j ≤ N := by omega
    have hj' : n+j ≤ M := by omega
    have hmem := A.pow_mem hv hj
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ← ih hj hj', A.consistent hN hmem, A.consistent hM hmem]

private theorem pow_norm_le (A : Action H) {n : ℕ} {v : H.E} (hv : v ∈ A.core n)
    (N j : ℕ) :
    ‖(A.compression N ^ j) v‖ ≤ A.C ^ j * ((n+j+1).factorial : ℝ) * ‖v‖ := by
  induction j with
  | zero =>
    have hf : (1 : ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
    simpa only [pow_zero, one_mul, Nat.add_zero, one_apply_eq_self] using
      mul_le_mul_of_nonneg_right hf (norm_nonneg v)
  | succ j ih =>
    let w := (A.compression N ^ j) v
    have hstep : ‖A.compression N w‖ ≤ A.C * ((n+j+2 : ℕ) : ℝ) * ‖w‖ := by
      by_cases hN : n+j+1 ≤ N
      · rw [A.consistent hN (A.pow_mem hv (by omega : n+j ≤ N))]
        have h := (A.compression (n+j+1)).le_opNorm w
        have hb := A.norm_le (n+j+1)
        rw [show (((n+j+1 : ℕ) : ℝ) + 1) = ((n+j+2 : ℕ) : ℝ) by push_cast; ring] at hb
        exact h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      · have hn : ((N : ℝ) + 1) ≤ ((n+j+2 : ℕ) : ℝ) := by exact_mod_cast (show N+1 ≤ n+j+2 by omega)
        exact ((A.compression N).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right ((A.norm_le N).trans (mul_le_mul_of_nonneg_left hn A.C_pos.le))
            (norm_nonneg _))
    rw [pow_succ', mul_apply_eq_comp]
    refine hstep.trans ((mul_le_mul_of_nonneg_left ih (by positivity [A.C_pos])).trans_eq ?_)
    rw [show n + (j+1) + 1 = (n+j+1) + 1 by omega, Nat.factorial_succ (n+j+1), Nat.cast_mul, pow_succ]
    ring

/-- The time interval is uniform in the count of the input and in the cutoffs. -/
def radius (A : Action H) : ℝ := 1 / (4 * A.C)

theorem radius_pos (A : Action H) : 0 < A.radius := by
  unfold radius
  positivity [A.C_pos]

/-- A scalar summable majorant for the exponential applied to a count-core vector. -/
def powerMajorant (n : ℕ) (v : H.E) (j : ℕ) : ℝ :=
  (1/4 : ℝ)^j * ((n+j+1).factorial : ℝ) * ‖v‖ / (j.factorial : ℝ)

private theorem weight_nonneg (n : ℕ) (v : H.E) (j : ℕ) : 0 ≤ powerMajorant n v j := by
  unfold powerMajorant
  positivity

theorem powerMajorant_summable (n : ℕ) (v : H.E) : Summable (powerMajorant n v) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop n] with j hj
  rw [Real.norm_of_nonneg (weight_nonneg n v _), Real.norm_of_nonneg (weight_nonneg n v _)]
  have hj' : ((n+j+2 : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
    exact_mod_cast (show n+j+2 ≤ 2 * (j+1) by omega)
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hjs : 0 < (j : ℝ) + 1 := by positivity
  unfold powerMajorant
  rw [show n + (j+1) + 1 = (n+j+1)+1 by omega, Nat.factorial_succ (n+j+1),
    Nat.factorial_succ j, Nat.cast_mul, Nat.cast_mul, pow_succ]
  push_cast
  rw [div_le_iff₀ (mul_pos hjs hf)]
  have he : (1/2 : ℝ) *
      ((1/4 : ℝ)^j * ↑(n+j+1).factorial * ‖v‖ / ↑j.factorial) * (((j : ℝ) + 1) * ↑j.factorial) =
      ((j : ℝ) + 1) / 2 * ((1/4 : ℝ)^j * ↑(n+j+1).factorial * ‖v‖) := by
    field_simp [hf.ne']
  rw [he, show (1/4 : ℝ)^j * (1/4) *
      ((((n : ℝ) + j + 1) + 1) * ↑(n+j+1).factorial) * ‖v‖ =
    (((n : ℝ) + j + 1) + 1) / 4 * ((1/4 : ℝ)^j * ↑(n+j+1).factorial * ‖v‖) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast at hj'
  linarith

private def term (A : Action H) (N j : ℕ) (t : ℝ) (v : H.E) : H.E :=
  (((t : ℂ) * Complex.I)^j / (j.factorial : ℂ)) • (A.compression N ^ j) v

private theorem evolve_hasSum (A : Action H) (N : ℕ) (t : ℝ) (v : H.E) :
    HasSum (fun j => A.term N j t v) (A.evolve N t v) := by
  let ev : Op H →L[ℂ] H.E := ContinuousLinearMap.apply ℂ H.E v
  have ht : t • (Complex.I • A.compression N) = ((t : ℂ) * Complex.I) • A.compression N := by
    rw [← Complex.coe_smul, smul_smul]
  have h := ev.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (t • (Complex.I • A.compression N)))
  have he (j : ℕ) : ev ((j.factorial : ℂ)⁻¹ • (t • Complex.I • A.compression N)^j) = A.term N j t v := by
    simp only [ev, ContinuousLinearMap.apply_apply, ht, smul_pow, smul_smul,
      smul_apply, term, div_eq_mul_inv]
    rw [mul_comm ((j.factorial : ℂ)⁻¹)]
  simpa only [evolve, ev, ContinuousLinearMap.apply_apply, ← he] using h

private theorem term_norm_le (A : Action H) {n : ℕ} {v : H.E} (hv : v ∈ A.core n)
    (N j : ℕ) {t : ℝ} (ht : |t| ≤ A.radius) :
    ‖A.term N j t v‖ ≤ powerMajorant n v j := by
  have hc : |t| * A.C ≤ 1/4 := by
    unfold radius at ht
    have hp : 0 < 4 * A.C := by positivity [A.C_pos]
    have h := (le_div_iff₀ hp).mp ht
    nlinarith
  have hd : ‖((j.factorial : ℕ) : ℂ)‖ = (j.factorial : ℝ) := by
    exact Complex.norm_natCast _
  rw [term, norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, hd]
  refine (mul_le_mul_of_nonneg_left (A.pow_norm_le hv N j) (by positivity)).trans ?_
  rw [show |t|^j / (j.factorial : ℝ) * (A.C^j * ((n+j+1).factorial : ℝ) * ‖v‖) =
    (|t| * A.C)^j * ((n+j+1).factorial : ℝ) * ‖v‖ / (j.factorial : ℝ) by rw [mul_pow]; ring]
  unfold powerMajorant
  gcongr
  exact mul_nonneg (abs_nonneg _) A.C_pos.le

private theorem weight_tail_tendsto (n : ℕ) (v : H.E) :
    Tendsto (fun k => ∑' j : ℕ, powerMajorant n v (j+k)) atTop (𝓝 0) := by
  have hs := powerMajorant_summable n v
  have he (k : ℕ) : (∑' j : ℕ, powerMajorant n v (j+k)) =
      (∑' j, powerMajorant n v j) - ∑ j ∈ Finset.range k, powerMajorant n v j :=
    eq_sub_of_add_eq (by rw [add_comm]; exact hs.sum_add_tsum_nat_add k)
  simpa only [he, sub_self] using
    (tendsto_const_nhds (x := ∑' j, powerMajorant n v j)).sub hs.hasSum.tendsto_sum_nat

private theorem evolve_tail_bound (A : Action H) {n : ℕ} {v : H.E} (hv : v ∈ A.core n)
    (N k : ℕ) {t : ℝ} (ht : |t| ≤ A.radius) :
    dist (A.evolve N t v) (∑ j ∈ Finset.range k, A.term N j t v) ≤
      ∑' j, powerMajorant n v (j+k) := by
  have hs := A.evolve_hasSum N t v
  have hn : Summable (fun j : ℕ => ‖A.term N (j+k) t v‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => A.term_norm_le hv N (j+k) ht)
      ((summable_nat_add_iff k).mpr (powerMajorant_summable n v))
  rw [dist_eq_norm, ← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add k, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun j => A.term_norm_le hv N (j+k) ht)
      ((summable_nat_add_iff k).mpr (powerMajorant_summable n v)))

/-- On each core vector the time-uniform difference of two cutoffs is
bounded by twice the tail of one summable scalar majorant. -/
theorem local_core_bound (A : Action H) {n : ℕ} {v : H.E} (hv : v ∈ A.core n)
    {N M k : ℕ} (hN : n+k ≤ N) (hM : n+k ≤ M) {t : ℝ} (ht : |t| ≤ A.radius) :
    dist (A.evolve N t v) (A.evolve M t v) ≤ 2 * (∑' j, powerMajorant n v (j+k)) := by
  let P := ∑ j ∈ Finset.range k, A.term N j t v
  have he : P = ∑ j ∈ Finset.range k, A.term M j t v := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [term, A.pow_eq hv (by omega : n+j ≤ N) (by omega : n+j ≤ M)]
  have h1 := A.evolve_tail_bound hv N k ht
  have h2 := A.evolve_tail_bound hv M k ht
  rw [← he] at h2
  calc
    _ ≤ dist (A.evolve N t v) P + dist (A.evolve M t v) P := by
      rw [dist_comm (A.evolve M t v) P]
      exact dist_triangle _ _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add h1 h2

theorem local_core_cauchy (A : Action H) {n : ℕ} {v : H.E} (hv : v ∈ A.core n) :
    UniformCauchySeqOn (fun N t => A.evolve N t v) atTop {t | |t| ≤ A.radius} := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hh := (weight_tail_tendsto n v).const_mul 2
  have h := hh.eventually (gt_mem_nhds (show (2 : ℝ) * 0 < ε by simpa using hε))
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  refine ⟨n+k, fun N hN M hM t ht => ?_⟩
  exact (A.local_core_bound hv hN hM ht).trans_lt (hk k le_rfl)

theorem evolve_dist (A : Action H) (N : ℕ) (t : ℝ) (v w : H.E) :
    dist (A.evolve N t v) (A.evolve N t w) = dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, A.evolve_norm]

/-- Strong Cauchy convergence is uniform on the same time interval for
every input vector. -/
theorem local_cauchy (A : Action H) (v : H.E) :
    UniformCauchySeqOn (fun N t => A.evolve N t v) atTop {t | |t| ≤ A.radius} := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨w, hw, hd⟩ := A.dense.exists_dist_lt v (show 0 < ε / 3 by positivity)
  obtain ⟨n, hn⟩ := mem_iUnion.mp hw
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (A.local_core_cauchy hn)
    (ε / 3) (by positivity)
  refine ⟨N, fun M hM L hL t ht => ?_⟩
  have hh := dist_triangle4 (A.evolve M t v) (A.evolve M t w)
    (A.evolve L t w) (A.evolve L t v)
  rw [A.evolve_dist, A.evolve_dist, dist_comm w v] at hh
  exact hh.trans_lt (by linarith [hN M hM L hL t ht])

private theorem exists_local_limit (A : Action H) (v : H.E) (t : ℝ) (ht : |t| ≤ A.radius) :
    ∃ w, Tendsto (fun N => A.evolve N t v) atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (A.local_cauchy v) ε hε
  exact ⟨N, fun M hM L hL => hN M hM L hL t ht⟩

/-- The finite-unitary cutoff sequence has a local strong limit, uniformly
in time on the closed interval of radius `1 / (4*C)`. -/
theorem local_uniform_convergence (A : Action H) (v : H.E) :
    ∃ f : ℝ → H.E, TendstoUniformlyOn (fun N t => A.evolve N t v) f atTop
      {t | |t| ≤ A.radius} := by
  let f (t : ℝ) := if ht : |t| ≤ A.radius then (A.exists_local_limit v t ht).choose else 0
  refine ⟨f, (A.local_cauchy v).tendstoUniformlyOn_of_tendsto ?_⟩
  intro t ht
  change |t| ≤ A.radius at ht
  simpa only [f, dite_eq_left ht] using (A.exists_local_limit v t ht).choose_spec

private theorem tendsto_evolve_varying (A : Action H) (t : ℝ)
    {v : ℕ → H.E} {w z : H.E}
    (hv : Tendsto v atTop (𝓝 w))
    (hz : Tendsto (fun N => A.evolve N t w) atTop (𝓝 z)) :
    Tendsto (fun N => A.evolve N t (v N)) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hz (ε/2) (half_pos hε)] with N hN hNz
  calc
    _ ≤ dist (A.evolve N t (v N)) (A.evolve N t w) + dist (A.evolve N t w) z :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (A.evolve_dist N t (v N) w ▸ hN) hNz
    _ = ε := add_halves ε

private theorem evolve_nat_mul (A : Action H) (N k : ℕ) (t : ℝ) :
    A.evolve N ((k : ℝ) * t) = A.evolve N t ^ k := by
  unfold evolve
  rw [← smul_smul, Nat.cast_smul_eq_nsmul ℝ, exp_nsmul]

private theorem exists_pow_limit (A : Action H) (t : ℝ) (ht : |t| ≤ A.radius) :
    ∀ (k : ℕ) (v : H.E), ∃ w, Tendsto (fun N => (A.evolve N t ^ k) v) atTop (𝓝 w) := by
  intro k
  induction k with
  | zero =>
    intro v
    exact ⟨v, by simpa only [pow_zero, one_apply_eq_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v))⟩
  | succ k ih =>
    intro v
    obtain ⟨w, hw⟩ := ih v
    obtain ⟨z, hz⟩ := A.exists_local_limit w t ht
    exact ⟨z, by simpa only [pow_succ', mul_apply_eq_comp] using A.tendsto_evolve_varying t hw hz⟩

private theorem exists_limit (A : Action H) (t : ℝ) (v : H.E) :
    ∃ w, Tendsto (fun N => A.evolve N t v) atTop (𝓝 w) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / A.radius)
  have hkpos : 0 < (k : ℝ) :=
    (div_nonneg (abs_nonneg _) A.radius_pos.le).trans_lt hk
  let s : ℝ := t / k
  have hs : |s| ≤ A.radius := by
    unfold s
    rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
    exact (by rw [mul_comm]; exact ((div_lt_iff₀ A.radius_pos).mp hk).le)
  have htime : (k : ℝ) * s = t := by
    unfold s
    field_simp [hkpos.ne']
  obtain ⟨w, hw⟩ := A.exists_pow_limit s hs k v
  exact ⟨w, by simpa only [← A.evolve_nat_mul, htime] using hw⟩

private def limit (A : Action H) (t : ℝ) (v : H.E) : H.E :=
  (A.exists_limit t v).choose

private theorem tendsto_limit (A : Action H) (t : ℝ) (v : H.E) :
    Tendsto (fun N => A.evolve N t v) atTop (𝓝 (A.limit t v)) :=
  (A.exists_limit t v).choose_spec

private theorem limit_zero (A : Action H) (v : H.E) : A.limit 0 v = v := by
  apply tendsto_nhds_unique (A.tendsto_limit 0 v)
  simpa only [A.evolve_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v))

private theorem limit_addTime (A : Action H) (s t : ℝ) (v : H.E) :
    A.limit s (A.limit t v) = A.limit (s+t) v := by
  have h := A.tendsto_evolve_varying s (A.tendsto_limit t v) (A.tendsto_limit s (A.limit t v))
  rw [show (fun N => A.evolve N s (A.evolve N t v)) = fun N => A.evolve N (s+t) v by
    funext N; exact A.evolve_add N s t v] at h
  exact tendsto_nhds_unique h (A.tendsto_limit (s+t) v)

private def limitIsometry (A : Action H) (t : ℝ) : Iso H H where
  toFun := A.limit t
  map_add' v w := by
    apply tendsto_nhds_unique (A.tendsto_limit t (v+w))
    simpa only [map_add] using (A.tendsto_limit t v).add (A.tendsto_limit t w)
  map_smul' c v := by
    apply tendsto_nhds_unique (A.tendsto_limit t (c • v))
    simpa only [map_smul, RingHom.id_apply] using (A.tendsto_limit t v).const_smul c
  norm_map' v := by
    apply tendsto_nhds_unique (A.tendsto_limit t v).norm
    simpa only [A.evolve_norm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖v‖) atTop (𝓝 ‖v‖))

/-- The strong limit of the bounded finite-count exponential cutoffs forms
a unitary group on the complete Hilbert space. -/
def unitaryGroup (A : Action H) (t : ℝ) : Unitary H H :=
  LinearIsometryEquiv.ofSurjective (A.limitIsometry t) fun v => ⟨A.limit (-t) v, by
    change A.limit t (A.limit (-t) v) = v
    rw [A.limit_addTime, add_neg_cancel, A.limit_zero]⟩

theorem unitaryGroup_tendsto (A : Action H) (t : ℝ) (v : H.E) :
    Tendsto (fun N => A.evolve N t v) atTop (𝓝 (A.unitaryGroup t v)) :=
  A.tendsto_limit t v

theorem unitaryGroup_zero (A : Action H) (v : H.E) :
    A.unitaryGroup 0 v = v := A.limit_zero v

theorem unitaryGroup_add (A : Action H) (s t : ℝ) (v : H.E) :
    A.unitaryGroup s (A.unitaryGroup t v) = A.unitaryGroup (s+t) v :=
  A.limit_addTime s t v

theorem unitaryGroup_tendstoUniformlyOn (A : Action H) (v : H.E) :
    TendstoUniformlyOn (fun N t => A.evolve N t v) (fun t => A.unitaryGroup t v) atTop
      {t | |t| ≤ A.radius} :=
  (A.local_cauchy v).tendstoUniformlyOn_of_tendsto fun t _ => A.unitaryGroup_tendsto t v

/-- Strong continuity supplies the final hypothesis of the canonical Stone
spectrum construction. -/
theorem unitaryGroup_continuous (A : Action H) (v : H.E) :
    Continuous (fun t => A.unitaryGroup t v) := by
  have hc := (A.unitaryGroup_tendstoUniformlyOn v).continuousOn
    ((Eventually.of_forall fun N => (A.evolve_continuous N v).continuousOn).frequently)
  have hnbhd : {t : ℝ | |t| ≤ A.radius} ∈ 𝓝 (0 : ℝ) := by
    refine Metric.mem_nhds_iff.mpr ⟨A.radius, A.radius_pos, ?_⟩
    intro t ht
    have hh : dist t 0 < A.radius := ht
    simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] using hh.le
  have hz : (0 : ℝ) ∈ {t | |t| ≤ A.radius} := by simpa using A.radius_pos.le
  have h0 : ContinuousAt (fun t => A.unitaryGroup t v) 0 :=
    (hc 0 hz).continuousAt hnbhd
  apply continuous_iff_continuousAt.mpr
  intro t
  have he : (fun s => A.unitaryGroup s v) =
      (fun s => A.unitaryGroup t (A.unitaryGroup (s-t) v)) := by
    funext s
    rw [A.unitaryGroup_add, show t + (s-t) = s by ring]
  rw [he]
  have hsub : ContinuousAt (fun s : ℝ => s - t) t := continuousAt_id.sub continuousAt_const
  have hinner : ContinuousAt (fun s : ℝ => A.unitaryGroup (s-t) v) t :=
    h0.comp_of_eq (f := fun s : ℝ => s-t) hsub (sub_self t)
  exact (A.unitaryGroup t).continuous.continuousAt.comp hinner

private theorem evolve_hasDerivAt (A : Action H) (N : ℕ) (t : ℝ) (v : H.E) :
    HasDerivAt (fun s => A.evolve N s v)
      (A.evolve N t (Complex.I • A.compression N v)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • A.compression N) t
  have he := ((ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa only [evolve, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, mul_apply_eq_comp, smul_apply] using he

/-- On a count-core input the derivative at zero is the symmetric action
from any cutoff which contains its first raising step. -/
theorem unitaryGroup_hasDerivAt_zero (A : Action H) {n : ℕ} {v : H.E} (hv : v ∈ A.core n) :
    HasDerivAt (fun t => A.unitaryGroup t v) (Complex.I • A.compression (n+1) v) 0 := by
  let w := Complex.I • A.compression (n+1) v
  let B := Metric.ball (0 : ℝ) A.radius
  have hB : B ⊆ {t | |t| ≤ A.radius} := by
    intro t ht
    have h : dist t 0 < A.radius := ht
    simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] using h.le
  have he : ∀ᶠ N in atTop, ∀ t ∈ B, HasDerivAt (fun s => A.evolve N s v) (A.evolve N t w) t := by
    filter_upwards [eventually_ge_atTop (n+1)] with N hN t _
    simpa only [w, A.consistent hN hv] using A.evolve_hasDerivAt N t v
  have hd := hasDerivAt_of_tendstoUniformlyOn (Metric.isOpen_ball (x := 0) (ε := A.radius))
    ((A.unitaryGroup_tendstoUniformlyOn w).mono hB) he
    (fun t _ => A.unitaryGroup_tendsto t v) (Metric.mem_ball_self A.radius_pos)
  simpa only [A.unitaryGroup_zero, w] using hd

end Action
end QG.Scalar.Scattering.FiniteCount
