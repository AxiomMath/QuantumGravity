import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.Collision.Generators.FiniteLift
import QG.Scalar.Scattering.PairComparison.Signed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed

/-! Analytic-vector estimates for a generator filtered by upper occupation. The graph-orbit
theorem applies to a pre-closure partial operator once its core action and norm are
controlled. The signed specialization uses the realized graph in `GeneratorLaw`. For a
pre-realization lift one also needs a core norm estimate and an analytic-vector criterion
for essential self-adjointness. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

section CutMonotonicity

variable {c : Constants} {x : Realized c}

theorem finiteCount_mono {N M : ℕ} (h : N ≤ M) {v : x.H.E}
    (hv : finiteCount x N v) : finiteCount x M v :=
  (finiteCount_iff M v).mpr fun n hn => (finiteCount_iff N v).mp hv n (h.trans_lt hn)

theorem boundedEnergy_mono {d D : ℝ} (h : d ≤ D) {v : x.H.E}
    (hv : boundedEnergy x d v) : boundedEnergy x D v :=
  (boundedEnergy_iff D v).mpr fun n => ((boundedEnergy_iff d v).mp hv n).mono
    fun _ hzero hD => hzero (h.trans_lt hD)

end CutMonotonicity

/-- For a nearest-neighbor count matrix, exact-sector column norm estimates
give an upper-count estimate at cost `√3`. The two norm identities are the
input and output orthogonal sector decompositions. -/
theorem norm_count_band_le {E : Type*} [NormedAddCommGroup E] (N : ℕ)
    (u w : E) (uCount : Fin (N + 1) → E) (block : Fin (N + 2) → Fin (N + 1) → E)
    {C : ℝ} (hC : 0 ≤ C)
    (hu : ‖u‖ ^ 2 = ∑ j, ‖uCount j‖ ^ 2)
    (hw : ‖w‖ ^ 2 = ∑ i, ‖∑ j, block i j‖ ^ 2)
    (hband : ∀ i j, i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 ∨ block i j = 0)
    (hcol : ∀ j, (∑ i, ‖block i j‖ ^ 2) ≤ (C * ((j.val : ℝ) + 1)) ^ 2 * ‖uCount j‖ ^ 2) :
    ‖w‖ ≤ (Real.sqrt 3 * C) * ((N : ℝ) + 1) * ‖u‖ := by
  let B (i : Fin (N + 2)) : Finset (Fin (N + 1)) := Finset.univ.filter fun j =>
    i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1
  have hcard (i : Fin (N + 2)) : (B i).card ≤ 3 := by
    rw [← Finset.card_range 3]
    apply Finset.card_le_card_of_injOn (fun j : Fin (N + 1) => j.val + 1 - i.val)
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      apply Finset.mem_range.mpr
      change j.val + 1 - i.val < 3
      omega
    · intro j hj k hk he
      have h₁ := (Finset.mem_filter.mp hj).2
      have h₂ := (Finset.mem_filter.mp hk).2
      change j.val + 1 - i.val = k.val + 1 - i.val at he
      exact Fin.ext (by omega)
  have hrow (i : Fin (N + 2)) : ‖∑ j, block i j‖ ^ 2 ≤ 3 * ∑ j, ‖block i j‖ ^ 2 := by
    have hzero (j : Fin (N + 1)) (hj : j ∉ B i) : block i j = 0 :=
      (hband i j).resolve_left (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have horig : (∑ j ∈ B i, block i j) = ∑ j, block i j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hzero j hj
    have hsquare : (∑ j ∈ B i, ‖block i j‖ ^ 2) = ∑ j, ‖block i j‖ ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by rw [hzero j hj, norm_zero]; norm_num
    rw [← horig]
    calc
      _ ≤ (∑ j ∈ B i, ‖block i j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((B i).card : ℝ) * ∑ j ∈ B i, ‖block i j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        rw [hsquare]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i)
          (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hcol' (j : Fin (N + 1)) : (∑ i, ‖block i j‖ ^ 2) ≤
      (C * ((N : ℝ) + 1)) ^ 2 * ‖uCount j‖ ^ 2 := by
    have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hle : C * ((j.val : ℝ) + 1) ≤ C * ((N : ℝ) + 1) := by gcongr
    exact (hcol j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hle 2) (sq_nonneg _))
  have hsq : ‖w‖ ^ 2 ≤ 3 * (C * ((N : ℝ) + 1)) ^ 2 * ‖u‖ ^ 2 := by
    rw [hw, hu]
    calc
      _ ≤ ∑ i, 3 * ∑ j, ‖block i j‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = 3 * ∑ j, ∑ i, ‖block i j‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 3 * ∑ j, (C * ((N : ℝ) + 1)) ^ 2 * ‖uCount j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcol' j) (by norm_num)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hsq.trans_eq ?_)
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- Iterating a bound linear in upper occupation gives the exact rising
factorial. The constant is the one for the full upper-count subspace. -/
theorem norm_count_iterate_le {E : Type*} [NormedAddCommGroup E] (v : ℕ → E) (N : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hstep : ∀ k, ‖v (k + 1)‖ ≤ C * ((N + k : ℕ) + 1 : ℝ) * ‖v k‖)
    (k : ℕ) : ‖v k‖ ≤ C ^ k * (((N + k).factorial : ℝ) / N.factorial) * ‖v 0‖ := by
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    calc
      _ ≤ C * ((N + k : ℕ) + 1 : ℝ) * ‖v k‖ := hstep k
      _ ≤ C * ((N + k : ℕ) + 1 : ℝ) *
          (C ^ k * (((N + k).factorial : ℝ) / N.factorial) * ‖v 0‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by
        rw [show N + (k + 1) = (N + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        push_cast
        ring

/-- Absolute convergence of the analytic-vector series for every complex
parameter in the disk `‖s‖ * C < 1`. -/
theorem summable_norm_count_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ℕ → E) (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ k, ‖v (k + 1)‖ ≤ C * ((N + k : ℕ) + 1 : ℝ) * ‖v k‖)
    (s : ℂ) (hs : ‖s‖ * C < 1) : Summable fun k => ‖(s ^ k / (k.factorial : ℂ)) • v k‖ := by
  let r := ‖s‖ * C
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg s) hC)]
  have hmajor := (summable_choose_mul_geometric_of_norm_lt_one N hr).mul_right ‖v 0‖
  refine hmajor.of_norm_bounded fun k => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_count_iterate_le v N hC hstep k) (by positivity)).trans_eq ?_
  have hchoose : (((N + k).choose N : ℕ) : ℝ) * N.factorial * k.factorial = (N + k).factorial := by
    exact_mod_cast (show (N + k).choose N * N.factorial * k.factorial = (N + k).factorial from
      by simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right N k))
  dsimp only [r]
  rw [mul_pow, add_comm k N, ← hchoose]
  field_simp

/-- One-step control on each upper-count piece supplies a graph orbit on the
common core. This formulation also applies before a linear partial map has
been shown closed. -/
theorem exists_count_analytic_orbit {H : Hilbert} (T : PartialOp H)
    (grade : ℕ → H.E → Prop) (N : ℕ) {u : H.E} (hu : grade N u) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ n v, grade n v → ∃ w, Graph T v w ∧ grade (n + 1) w ∧
      ‖w‖ ≤ C * ((n : ℝ) + 1) * ‖v‖) :
    ∃ v : ℕ → H.E, v 0 = u ∧ (∀ k, grade (N + k) (v k)) ∧ (∀ k, Graph T (v k) (v (k + 1))) ∧
      (∀ k, ‖v k‖ ≤ C ^ k * (((N + k).factorial : ℝ) / N.factorial) * ‖u‖) ∧
      ∀ s : ℂ, ‖s‖ * C < 1 → Summable (fun k => ‖(s ^ k / (k.factorial : ℂ)) • v k‖) := by
  let step (k : ℕ) (v : {v : H.E // grade (N + k) v}) : {w : H.E // grade (N + (k + 1)) w} :=
    ⟨(hstep (N + k) v v.property).choose, (hstep (N + k) v v.property).choose_spec.2.1⟩
  let w : (k : ℕ) → {v : H.E // grade (N + k) v} := Nat.rec ⟨u, hu⟩ step
  let v (k : ℕ) := (w k).val
  have hrec (k : ℕ) := (hstep (N + k) (v k) (w k).property).choose_spec
  have hnorm (k : ℕ) : ‖v (k + 1)‖ ≤ C * ((N + k : ℕ) + 1 : ℝ) * ‖v k‖ := (hrec k).2.2
  exact ⟨v, rfl, fun k => (w k).property, fun k => (hrec k).1,
    norm_count_iterate_le v N hC hnorm, summable_norm_count_analytic v N hC hnorm⟩

theorem prescribed_false_upper_count (c : Constants) (A : CollisionData) (r s : ℕ)
    (h : r + 1 < s) : prescribedBlock A c false r s = 0 := by
  simp only [prescribed_false]
  split <;> first | omega | rfl

/-- A lift with a one-step upper arity jump has no matrix elements from an input with
count at most `N` to a test whose count is strictly above `N+1`. -/
theorem liftElement_upper_count_zero {c : Constants} {x : Realized c} (p : Packets x)
    (B : BlockLaw) (hB : ∀ r s, r + 1 < s → B r s = 0) (N M : ℕ) {u v : x.H.E} (hu : finiteCount x N u)
    (hv : ∀ n ≤ N + 1, x.F.wave n v =ᵐ[volume] 0) :
    liftElement p B M u v = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  by_cases ha : N < a
  · exact lifted_zero_wave p _ _ _ (.inl ((finiteCount_iff N u).mp hu _ (by omega)))
  by_cases hb : b ≤ N + 1
  · exact lifted_zero_wave p _ _ _ (.inr (hv _ (by omega)))
  exact lifted_zero_block p _ _ _ _ _ _ (hB _ _ (by omega))

/-- The signed pair-and-mark lift has no matrix elements from an input with
count at most `N` to a test whose count is strictly above `N+1`. -/
theorem liftElement_signed_upper_count_zero {c : Constants} {x : Realized c} (p : Packets x)
    (A : CollisionData) (N M : ℕ) {u v : x.H.E} (hu : finiteCount x N u)
    (hv : ∀ n ≤ N + 1, x.F.wave n v =ᵐ[volume] 0) :
    liftElement p (prescribedBlock A c false) M u v = 0 :=
  liftElement_upper_count_zero p _ (prescribed_false_upper_count c A) N M hu hv

section SignedLift

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem signed_graph_energy (g : GeneratorLaw p A false) {D : ℝ} {u v : x.H.E}
    (hu : boundedEnergy x D u) (hv : Graph x.K.operator u v) : boundedEnergy x D v := by
  have hcut := generator_charge g (measurable_fst (t := Iic D) measurableSet_Iic) hv
  have he := x.F.totalEnergy (Iic D) measurableSet_Iic
  rw [← he, hu] at hcut
  obtain ⟨h₁, e₁⟩ := hv
  obtain ⟨h₂, e₂⟩ := hcut
  exact e₂.symm.trans e₁

/-- Upper count grows by at most one for the generator with the signed
pair-and-mark prescription. Energy is held fixed. -/
theorem signed_graph_finiteCount_succ (g : GeneratorLaw p A false) {D : ℝ} {N : ℕ}
    {u v : x.H.E} (huE : boundedEnergy x D u) (huN : finiteCount x N u)
    (h : Graph x.K.operator u v) : finiteCount x (N + 1) v := by
  let b : ℝ := ((N + 1 : ℕ) : ℝ)
  let Q := x.F.number.P (Ioi b)
  have hQ : Q.adjoint = Q := (x.F.number.symm _ measurableSet_Ioi).adjoint_eq
  have hzero : Q v = 0 := by
    apply ext_inner_left ℂ
    refine congrFun (Continuous.ext_on (dense_collisionCore x)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_)
    rintro w ⟨M, E, hwE, hwN⟩
    have hQwE : boundedEnergy x (max D E) (Q w) := by
      apply (boundedEnergy_iff _ _).2
      intro n
      filter_upwards [x.F.count _ measurableSet_Ioi n w, (boundedEnergy_iff E w).mp hwE n]
        with k hk hw hhigh
      rw [hk, hw ((le_max_right D E).trans_lt hhigh), ite_self]
    have hQwN : finiteCount x (max N M) (Q w) := by
      apply (finiteCount_iff _ _).2
      intro n hn
      filter_upwards [x.F.count _ measurableSet_Ioi n w, (finiteCount_iff M w).mp hwN n (by omega)]
        with k hk hw
      rw [hk, hw, Pi.zero_apply, ite_self]
    have hQwlow (n : ℕ) (hn : n ≤ N + 1) : x.F.wave n (Q w) =ᵐ[volume] 0 := by
      have hb : ¬ (n : ℝ) ∈ Ioi b := by simpa only [b, Set.mem_Ioi, not_lt, Nat.cast_le] using hn
      change ∀ᵐ k ∂volume, x.F.wave n (Q w) k = (0 : Spins n → ℂ)
      simpa only [Q, hb, ite_false] using x.F.count (Ioi b) measurableSet_Ioi n w
    have huE' := (boundedEnergy_iff (max D E) u).mpr fun n =>
      ((boundedEnergy_iff D u).mp huE n).mono fun _ hk hgt => hk ((le_max_left D E).trans_lt hgt)
    have huN' := (finiteCount_iff (max N M) u).mpr fun n hn => (finiteCount_iff N u).mp huN n (by omega)
    calc
      ⟪w, Q v⟫_ℂ = ⟪Q w, v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right, hQ]
      _ = liftElement p (prescribedBlock A c false) (max N M) u (Q w) :=
        g.2.1 _ _ _ _ _ huE' hQwE huN' hQwN h
      _ = ⟪w, (0 : x.H.E)⟫_ℂ := by
        rw [liftElement_signed_upper_count_zero p A N _ huN hQwlow, inner_zero_right]
  let μ := x.F.number.law v
  let := x.F.number.finite v
  have hmass := x.F.number.mass v (Ioi b) measurableSet_Ioi
  change μ.real (Ioi b) = ‖Q v‖ ^ 2 at hmass
  rw [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hmass
  have hupper : μ (Ioi b) = 0 := by
    have ht : μ (Ioi b) ≠ ∞ := measure_ne_top _ _
    exact (ENNReal.toReal_eq_toReal_iff' ht ENNReal.zero_ne_top).mp
      (by simpa only [Measure.real, ENNReal.toReal_zero] using hmass)
  have htotal : μ (Iic b) = μ univ :=
    measure_of_measure_compl_eq_zero (by rwa [compl_Iic])
  have hdist := (Recognition.fromSpectral x.F.number).toEvents.nested
    (measurableSet_Iic (a := b)) MeasurableSet.univ (subset_univ _) v
  change dist (x.F.number.P (Iic b) v) (x.F.number.P univ v) =
    Real.sqrt (‖x.F.number.P univ v‖ ^ 2 - ‖x.F.number.P (Iic b) v‖ ^ 2) at hdist
  rw [← x.F.number.mass v _ MeasurableSet.univ, ← x.F.number.mass v _ measurableSet_Iic,
    show (x.F.number.law v).real (Iic b) = (x.F.number.law v).real univ from
      congrArg ENNReal.toReal htotal, sub_self, Real.sqrt_zero, x.F.number.unit, one_apply_eq_self] at hdist
  exact dist_eq_zero.mp hdist

/-- The actual signed lift has analytic vectors on its finite-energy,
finite-count core once the stated norm bound on upper-count pieces is supplied. -/
theorem exists_signed_count_analytic_orbit (g : GeneratorLaw p A false) {D : ℝ} {N : ℕ}
    {u : x.H.E} (huE : boundedEnergy x D u) (huN : finiteCount x N u) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n v w, boundedEnergy x D v → finiteCount x n v → Graph x.K.operator v w →
      ‖w‖ ≤ C * ((n : ℝ) + 1) * ‖v‖) :
    ∃ v : ℕ → x.H.E, v 0 = u ∧ (∀ k, boundedEnergy x D (v k) ∧ finiteCount x (N + k) (v k)) ∧
      (∀ k, Graph x.K.operator (v k) (v (k + 1))) ∧
      (∀ k, ‖v k‖ ≤ C ^ k * (((N + k).factorial : ℝ) / N.factorial) * ‖u‖) ∧
      ∀ s : ℂ, ‖s‖ * C < 1 → Summable (fun k => ‖(s ^ k / (k.factorial : ℂ)) • v k‖) := by
  apply exists_count_analytic_orbit x.K.operator (fun n v => boundedEnergy x D v ∧ finiteCount x n v)
    N ⟨huE, huN⟩ hC
  rintro n v ⟨hvE, hvN⟩
  have hd := g.1 ⟨n, D, hvE, hvN⟩
  let w := x.K.operator ⟨v, hd⟩
  have hg : Graph x.K.operator v w := ⟨hd, rfl⟩
  exact ⟨w, hg, ⟨signed_graph_energy g hvE hg, signed_graph_finiteCount_succ g hvE hvN hg⟩,
    hbound n v w hvE hvN hg⟩

/-- A linear bound on the occupied subspaces at each energy gives a dense
family of analytic vectors for the actual signed pair-and-mark generator. -/
theorem dense_signed_analytic_vectors (g : GeneratorLaw p A false)
    (hbound : ∀ D : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n v w, boundedEnergy x D v → finiteCount x n v →
      Graph x.K.operator v w → ‖w‖ ≤ C * ((n : ℝ) + 1) * ‖v‖) :
    Dense {u : x.H.E | ∃ r > (0 : ℝ), ∃ v : ℕ → x.H.E, v 0 = u ∧
      (∀ k, Graph x.K.operator (v k) (v (k + 1))) ∧
      ∀ s : ℂ, ‖s‖ < r → Summable (fun k => ‖(s ^ k / (k.factorial : ℂ)) • v k‖)} := by
  apply (dense_collisionCore x).mono
  rintro u ⟨N, D, huE, huN⟩
  obtain ⟨C, hC, hstep⟩ := hbound D
  obtain ⟨v, hv, _, hgraph, _, hs⟩ := exists_signed_count_analytic_orbit g huE huN hC hstep
  refine ⟨1 / (C + 1), by positivity, v, hv, hgraph, fun s hr => hs s ?_⟩
  have hC1 : 0 < C + 1 := by positivity
  have h' := (lt_div_iff₀ hC1).mp hr
  nlinarith only [h', norm_nonneg s]

end SignedLift

end QG.Scalar.Scattering
