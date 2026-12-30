import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
import QG.Scalar.Scattering.Delay.DelayStrongExponential

/-! Strong transfer from finite count cutoffs to unitary groups. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.FiniteCount
open ScalarModel

open private weight_tail_tendsto from QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
open private tendsto_apply_uniformly_bounded
  from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private delayStrongExp from QG.Scalar.Scattering.Delay.DelayStrongExponential

variable {H : Hilbert}

local instance upperFiniteCountNormedAlgebra : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private theorem cutoff_group_dist (A : Action H) {n : ℕ} {v : H.E}
    (hv : v ∈ A.core n) {N k : ℕ} (hN : n+k ≤ N) {s : ℝ} (hs : |s| ≤ A.radius) :
    dist (A.evolve N s v) (A.unitaryGroup s v) ≤ 2 * (∑' j, Action.powerMajorant n v (j+k)) := by
  apply le_of_tendsto (tendsto_const_nhds.dist (A.unitaryGroup_tendsto s v))
  exact (eventually_ge_atTop (n+k)).mono fun M hM => A.local_core_bound hv hN hM hs

def conjugate (W : Unitary H H) (B : Op H) : Op H :=
  unitaryOp W.symm * B * unitaryOp W

/-- The strong limits of conjugated cutoffs retain the count propagation and
consistency when the count subspaces are closed and the conjugations preserve them. -/
def Action.of_conjugate_cutoff_limits {l : Filter ℝ} [l.NeBot] (A : Action H)
    (W : ℝ → Unitary H H) (B : ℕ → Op H)
    (hclosed : ∀ n, IsClosed (A.core n : Set H.E))
    (hW : ∀ t n v, v ∈ A.core n → W t v ∈ A.core n)
    (hW' : ∀ t n v, v ∈ A.core n → (W t).symm v ∈ A.core n)
    (hB : ∀ N v, Tendsto (fun t => conjugate (W t) (A.compression N) v) l (𝓝 (B N v))) :
    Action H where
  core := A.core
  mono := A.mono
  dense := A.dense
  compression := B
  selfAdjoint := by
    intro N
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    have h₁ := (hB N u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
    have h₂ := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (hB N v)
    apply tendsto_nhds_unique h₁
    apply h₂.congr
    intro t
    change ⟪u, (W t).symm (A.compression N (W t v))⟫_ℂ =
      ⟪(W t).symm (A.compression N (W t u)), v⟫_ℂ
    rw [← (W t).inner_map_map, ← (W t).inner_map_map ((W t).symm (A.compression N (W t u))),
      (W t).apply_symm_apply, (W t).apply_symm_apply]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.selfAdjoint N)) _ _).symm
  C := A.C
  C_pos := A.C_pos
  norm_le := by
    intro N
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [A.C_pos]) _
    intro v
    apply le_of_tendsto (hB N v).norm
    apply Eventually.of_forall
    intro t
    change ‖(W t).symm (A.compression N (W t v))‖ ≤ _
    simpa only [LinearIsometryEquiv.norm_map] using
      (A.compression N).le_of_opNorm_le (A.norm_le N) (W t v)
  propagate := by
    intro N n v hN hv
    apply (hclosed _).mem_of_tendsto (hB N v)
    exact Eventually.of_forall fun t => hW' _ _ _ (A.propagate hN (hW _ _ _ hv))
  consistent := by
    intro N n v hN hv
    apply tendsto_nhds_unique (hB N v)
    exact (hB (n+1) v).congr fun t =>
      congrArg (W t).symm (A.consistent hN (hW _ _ _ hv)).symm

private theorem conjugate_exp (W : Unitary H H) (B : Op H) :
    conjugate W (NormedSpace.exp B) = NormedSpace.exp (conjugate W B) := by
  have h : SemiconjBy (unitaryOp W.symm) B (conjugate W B) := by
    ext v
    change W.symm (B v) = W.symm (B (W (W.symm v)))
    rw [W.apply_symm_apply]
  ext v
  have e := DFunLike.congr_fun h.exp_right.eq (W v)
  change W.symm (NormedSpace.exp B (W v)) = NormedSpace.exp (conjugate W B) (W.symm (W v)) at e
  rw [W.symm_apply_apply] at e
  exact e

private theorem conjugate_evolve_lim {l : Filter ℝ}
    (A B : Action H) (W : ℝ → Unitary H H)
    (hcomp : ∀ N v, Tendsto (fun t => conjugate (W t) (A.compression N) v) l (𝓝 (B.compression N v)))
    (N : ℕ) (s : ℝ) (v : H.E) :
    Tendsto (fun t => (W t).symm (A.evolve N s (W t v))) l (𝓝 (B.evolve N s v)) := by
  let X := s • (Complex.I • A.compression N)
  let Y := s • (Complex.I • B.compression N)
  have hn t : ‖conjugate (W t) X‖ ≤ ‖X‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) _
    intro v
    change ‖(W t).symm (X (W t v))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using X.le_opNorm (W t v)
  have hX w : Tendsto (fun t => conjugate (W t) X w) l (𝓝 (Y w)) := by
    apply (((hcomp N w).const_smul Complex.I).const_smul s).congr
    intro t
    change s • (Complex.I • (W t).symm (A.compression N (W t w))) =
      (W t).symm (s • (Complex.I • A.compression N (W t w)))
    simp only [← Complex.coe_smul, map_smul]
  have h := delayStrongExp hn hX v
  rw [show (fun t => NormedSpace.exp (conjugate (W t) X) v) =
    (fun t => conjugate (W t) (NormedSpace.exp X) v) from funext fun t =>
      DFunLike.congr_fun (conjugate_exp (W t) X).symm v] at h
  exact h

private theorem conjugate_group_local_lim {l : Filter ℝ}
    (A B : Action H) (W : ℝ → Unitary H H) (hcore : ∀ n v, v ∈ A.core n ↔ v ∈ B.core n)
    (hW : ∀ t n v, v ∈ A.core n → W t v ∈ A.core n)
    (hcomp : ∀ N v, Tendsto (fun t => conjugate (W t) (A.compression N) v) l (𝓝 (B.compression N v)))
    (s : ℝ) (hA : |s| ≤ A.radius) (hB : |s| ≤ B.radius) (v : H.E) :
    Tendsto (fun t => (W t).symm (A.unitaryGroup s (W t v))) l (𝓝 (B.unitaryGroup s v)) := by
  have hc (w : H.E) (n : ℕ) (hw : w ∈ A.core n) :
      Tendsto (fun t => (W t).symm (A.unitaryGroup s (W t w))) l (𝓝 (B.unitaryGroup s w)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hlim := (weight_tail_tendsto n w).const_mul 2
    rw [mul_zero] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
    have hcutB := cutoff_group_dist B ((hcore n w).mp hw) (N := n+k) (k := k) le_rfl hB
    filter_upwards [Metric.tendsto_nhds.mp
      (conjugate_evolve_lim A B W hcomp (n+k) s w) (ε/3) (by positivity)] with t ht
    have hcutA := cutoff_group_dist A (hW t n w hw) (N := n+k) (k := k) le_rfl hA
    have he (j : ℕ) : Action.powerMajorant n (W t w) (j+k) = Action.powerMajorant n w (j+k) := by
      simp only [Action.powerMajorant, LinearIsometryEquiv.norm_map]
    simp only [he] at hcutA
    have hA' : dist ((W t).symm (A.unitaryGroup s (W t w)))
        ((W t).symm (A.evolve (n+k) s (W t w))) <
        ε/3 := by
      rw [(W t).symm.dist_map, dist_comm]
      exact hcutA.trans_lt hk
    have hB' := hcutB.trans_lt hk
    exact (dist_triangle4 ((W t).symm (A.unitaryGroup s (W t w)))
      ((W t).symm (A.evolve (n+k) s (W t w))) (B.evolve (n+k) s w)
      (B.unitaryGroup s w)).trans_lt (by linarith)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w, hw, hd⟩ := A.dense.exists_dist_lt v (show 0 < ε/3 by positivity)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
  filter_upwards [Metric.tendsto_nhds.mp (hc w n hn) (ε/3) (by positivity)] with t ht
  apply (dist_triangle4 ((W t).symm (A.unitaryGroup s (W t v)))
    ((W t).symm (A.unitaryGroup s (W t w))) (B.unitaryGroup s w) (B.unitaryGroup s v)).trans_lt
  rw [(W t).symm.dist_map, (A.unitaryGroup s).dist_map, (W t).dist_map, (B.unitaryGroup s).dist_map,
    dist_comm w v]
  linarith

/-- Free conjugation preserves the finite-count approximation error on each fixed
finite-count input. A strong limit of the cutoffs yields the group limit at any fixed time. -/
theorem Action.conjugate_group_tendsto {l : Filter ℝ}
    (A B : Action H) (W : ℝ → Unitary H H) (hcore : ∀ n v, v ∈ A.core n ↔ v ∈ B.core n)
    (hW : ∀ t n v, v ∈ A.core n → W t v ∈ A.core n)
    (hcomp : ∀ N v, Tendsto (fun t => conjugate (W t) (A.compression N) v) l (𝓝 (B.compression N v)))
    (s : ℝ) (v : H.E) :
    Tendsto (fun t => (W t).symm (A.unitaryGroup s (W t v))) l (𝓝 (B.unitaryGroup s v)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / min A.radius B.radius + 1)
  have hr : 0 < min A.radius B.radius := lt_min A.radius_pos B.radius_pos
  have hn' : 0 < (n : ℝ) := (by positivity : 0 < |s| / min A.radius B.radius + 1).trans hn
  let r := s / (n : ℝ)
  have hb : |r| ≤ min A.radius B.radius := by
    rw [show r = s / (n : ℝ) from rfl, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    have h := (div_lt_iff₀ hr).mp ((lt_add_one _).trans hn)
    linarith
  have hstep := conjugate_group_local_lim A B W hcore hW hcomp r
    (hb.trans (min_le_left _ _)) (hb.trans (min_le_right _ _))
  have hind (k : ℕ) :
      Tendsto (fun t => (W t).symm (A.unitaryGroup ((k : ℝ) * r) (W t v))) l
        (𝓝 (B.unitaryGroup ((k : ℝ) * r) v)) := by
    induction k with
    | zero => simpa [A.unitaryGroup_zero, B.unitaryGroup_zero] using tendsto_const_nhds (x := v)
    | succ k ih =>
      let J (t : ℝ) := unitaryOp (((W t).trans (A.unitaryGroup r)).trans (W t).symm)
      have hj (t : ℝ) (z : H.E) : ‖J t z‖ ≤ 1 * ‖z‖ := by
        change ‖(W t).symm (A.unitaryGroup r (W t z))‖ ≤ _
        simp only [LinearIsometryEquiv.norm_map, one_mul, le_refl]
      have he := tendsto_apply_uniformly_bounded hj ih (hstep (B.unitaryGroup ((k : ℝ) * r) v))
      rw [B.unitaryGroup_add] at he
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * r)]
      apply he.congr
      intro t
      change (W t).symm (A.unitaryGroup r (W t ((W t).symm
        (A.unitaryGroup ((k : ℝ) * r) (W t v))))) = _
      rw [(W t).apply_symm_apply, A.unitaryGroup_add]
  have hs : (n : ℝ) * r = s := by dsimp [r]; field_simp
  simpa only [hs] using hind n

end QG.Scalar.Scattering.FiniteCount
