import QG.Scalar.Fields.Reconstruction.CausalDelay

/-! Backward trace from a local vanishing implication to exact Green support. -/

noncomputable section

open Set

namespace QG.Scalar.Fields
open ScalarModel

/-- A directed affine segment in a closed subslab with a sharp cone error and
uniform bounds for the time perturbation. -/
def approxCausalAffineEdge (g : Metric4) (a b ρ κ C err : ℝ) (q p : Four) : Prop :=
  q.1 ∈ Icc a b ∧ p.1 ∈ Icc a b ∧ q.1 < p.1 ∧
    ∀ t ∈ Icc q.1 p.1,
      let x := q.2 + ((t-q.1)/(p.1-q.1)) • (p.2-q.2)
      let u := (p.1-q.1)⁻¹ • (p.2-q.2)
      metricPair (g (t,x)) (1,u) (1,u) ≤ err ∧
      metricPair (g (t,x)) (1,u) (1,0) + metricPair (g (t,x)) (1,0) (1,u) ≤ -κ ∧
      metricPair (g (t,x)) (1,0) (1,0) ≤ 0 ∧
      ∀ d ∈ Icc 0 ρ, ∀ e ∈ Icc 0 1,
        metricPair (g (t+d,x)) (1+e,u) (1+e,u) ≤
          metricPair (g (t,x)) (1+e,u) (1+e,u) + C * d

private theorem exists_nodes_of_reflTransGen {α : Type*} {R : α → α → Prop} {q p : α}
    (h : Relation.ReflTransGen R q p) :
    ∃ n : ℕ, ∃ X : ℕ → α, X 0 = q ∧ X n = p ∧ ∀ j < n, R (X j) (X (j+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => q, rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | @tail r p _ hE ih =>
    obtain ⟨n, X, h0, hn, hX⟩ := ih
    let Y (j : ℕ) := if j ≤ n then X j else p
    refine ⟨n+1, Y, by simpa [Y] using h0, by simp [Y], ?_⟩
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp hj
    by_cases he : j = n
    · subst j
      simpa [Y, hn] using hE
    · have hlt : j < n := lt_of_le_of_ne hj' he
      simpa only [Y, ite_eq_left hj', ite_eq_left (Nat.succ_le_of_lt hlt)] using hX j hlt

/-- Iterate the contraposition of local cone vanishing. At a nonzero point
either a source has been reached or the next nonzero slice is at least one
step earlier. The latter alternative can only occur finitely often. -/
theorem exists_source_affine_trace {g : Metric4} {K live : Set Four}
    {a b ρ κ C err step : ℝ} (hstep : 0 < step)
    (horacle : ∀ p : Four, p.1 ∈ Icc a b → p ∈ live →
      p ∈ K ∨ ∃ q, approxCausalAffineEdge g a b ρ κ C err q p ∧
        (q ∈ K ∨ (q ∈ live ∧ q.1 ≤ p.1 - step)))
    {p : Four} (hp : p.1 ∈ Icc a b) (hE : p ∈ live) :
    ∃ q ∈ K, q.1 ∈ Icc a b ∧ Relation.ReflTransGen (approxCausalAffineEdge g a b ρ κ C err) q p := by
  let R := approxCausalAffineEdge g a b ρ κ C err
  have htrace (n : ℕ) : ∀ p : Four, p.1 ∈ Icc a b → p ∈ live → p.1 ≤ a + n * step →
      ∃ q ∈ K, q.1 ∈ Icc a b ∧ Relation.ReflTransGen R q p := by
    induction n with
    | zero =>
      intro p hp hEp hle
      rcases horacle p hp hEp with hpK | ⟨q, hqp, hqK | ⟨_, hdrop⟩⟩
      · exact ⟨p, hpK, hp, Relation.ReflTransGen.refl⟩
      · exact ⟨q, hqK, hqp.1, Relation.ReflTransGen.single hqp⟩
      · have hqa := hqp.1.1
        norm_num at hle
        linarith
    | succ n ih =>
      intro p hp hEp hle
      rcases horacle p hp hEp with hpK | ⟨q, hqp, hqK | ⟨hEq, hdrop⟩⟩
      · exact ⟨p, hpK, hp, Relation.ReflTransGen.refl⟩
      · exact ⟨q, hqK, hqp.1, Relation.ReflTransGen.single hqp⟩
      · have hqle : q.1 ≤ a + n * step := by
          push_cast at hle
          linarith only [hle, hdrop]
        obtain ⟨r, hrK, hr, hrq⟩ := ih q hqp.1 hEq hqle
        exact ⟨r, hrK, hr, hrq.tail hqp⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((p.1-a)/step)
  have hp' : p.1 ≤ a + n * step := by
    have h := (div_lt_iff₀ hstep).mp hn
    linarith
  exact htrace n p hp hE hp'

/-- A local vanishing oracle plus positive observation room gives the exact
retarded support implication in the original piecewise-smooth relation. -/
theorem reaches_of_affine_vanishing_oracle {g : Metric4} {K live : Set Four} {J : Set ℝ}
    {a b ρ κ C : ℝ} {y : Space3} {p : Four}
    (hab : a ≤ b) (hρ : 0 < ρ) (hκ : 0 < κ) (hC : 0 ≤ C) (hJ : Icc a (b+ρ) ⊆ J)
    (hroom : ∀ d ∈ Icc 0 ρ, Reaches g J (b+d,y) p)
    (hE : (b,y) ∈ live)
    (horacle : ∀ err > (0 : ℝ), ∃ step > (0 : ℝ),
      ∀ z : Four, z.1 ∈ Icc a b → z ∈ live →
        z ∈ K ∨ ∃ q, approxCausalAffineEdge g a b ρ κ C err q z ∧
          (q ∈ K ∨ (q ∈ live ∧ q.1 ≤ z.1 - step))) :
    ∃ q ∈ K, Reaches g J q p := by
  apply reaches_of_delayed_affine_polygons hρ hκ hC hJ hroom
  intro err herr
  obtain ⟨step, hstep, ho⟩ := horacle err herr
  obtain ⟨q, hqK, hq, hchain⟩ := exists_source_affine_trace hstep ho (right_mem_Icc.mpr hab) hE
  obtain ⟨n, X, h0, hn, he⟩ := exists_nodes_of_reflTransGen hchain
  have hmono (j : ℕ) (hj : j ≤ n) : q.1 ≤ (X j).1 := by
    induction j with
    | zero => rw [h0]
    | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (he j hj).2.2.1.le
  refine ⟨q.1, hq, n, fun j => (X j).1, fun j => (X j).2,
    congrArg Prod.fst h0, congrArg Prod.fst hn, congrArg Prod.snd hn, ?_, ?_, ?_⟩
  · simpa only [h0] using hqK
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hj
    · simpa only [hn] using right_mem_Icc.mpr hq.2
    · exact ⟨hmono j hj.le, (he j hj).1.2⟩
  · intro j hj
    exact (he j hj).2.2

end QG.Scalar.Fields
