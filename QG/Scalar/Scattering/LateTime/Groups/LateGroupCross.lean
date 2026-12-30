import QG.Scalar.Scattering.LateTime.Groups.LateVelocityPair
import QG.Scalar.Scattering.LateTime.Groups.LateRelativeSphere
import QG.Scalar.Scattering.LateTime.Waves.LateTreeJoin
import QG.Scalar.Scattering.LateTime.Groups.LateGroupDaughters

/-! The first contraction between different original slots is small
pointwise, uniformly over the output momentum and all spectators. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private lateTreeJoin_spin_sum from QG.Scalar.Scattering.LateTime.Waves.LateTreeJoin

private theorem late_opposite_shifts :
    ∃ C ≥ (0 : ℝ), ∀ {t η D : ℝ}, η ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| * η^6 → 0 ≤ D →
      ∀ (q : Space3 × Space3) (f : Space3 → ℂ),
        (∀ p, ‖f p‖ ≤ D) → (∀ p r, ‖f p - f r‖ ≤ D*‖p-r‖) →
        (∀ p, 1 < ‖p‖ → f p = 0) → (∀ p, f p ≠ 0 → ‖q.1+p‖ ≤ 1) →
        ‖∫ p, cis (-t*(‖q.1+p‖ + ‖q.2+p‖)) * f p‖ ≤ C*D*η := by
  obtain ⟨A,hA,hBad⟩ := late_velocity_pair
  let V := (volume : Measure Space3).real (Metric.closedBall 0 2)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨2*(3*V + A),by positivity,?_⟩
  intro t η D hη ht hD q f hb hl hs hq
  have hp := hη.1
  by_cases hz : ∀ p, f p = 0
  · simp only [hz,mul_zero,integral_zero,norm_zero]
    positivity
  obtain ⟨p,hn⟩ := not_forall.mp hz
  have hq₁ : ‖q.1‖ ≤ 2 := by
    have h₁ := hq p hn
    have h₂ : ‖p‖ ≤ 1 := le_of_not_gt fun h => hn (hs _ h)
    simpa only [add_sub_cancel_right] using
      (norm_sub_le (q.1+p) p).trans (by linarith only [h₁,h₂] : ‖q.1+p‖ + ‖p‖ ≤ 2)
  have hf : LipschitzWith ⟨D,hD⟩ f :=
    LipschitzWith.of_dist_le_mul fun p r => by rw [dist_eq_norm,dist_eq_norm]; exact hl p r
  have ht' : 1 ≤ |-t| * η^6 := by rwa [abs_neg]
  have ht₀ : 0 < |-t| := pos_of_mul_pos_left (zero_lt_one.trans_le ht') (by positivity)
  have hd : 1 / (|-t| * η^2) ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < |-t| * η^2)).mpr
    exact ht'.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le hη.2 (by decide : 3 ≤ 6)) ht₀.le).trans_eq (by ring))
  have hu (p v : Space3) (hv : ‖v‖ ≤ 1 / (|-t| * η^2)) : ‖f (p+v)-f p‖ ≤ D*η :=
    (hl _ _).trans (mul_le_mul_of_nonneg_left (by rw [add_sub_cancel_left]; exact hv.trans hd) hD)
  have hr := late_relative_bound hf.continuous.measurable hη ht'
    (show |(1 : ℝ)| = 1 by norm_num) hD hb hs hu q
  calc
    _ ≤ 2*D*(3*V*η + (volume : Measure Space3).real (lateVelocityBad η 1 q)) := by
      simpa only [one_mul] using hr
    _ ≤ 2*D*(3*V*η + A*η) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hBad η hη q hq₁) _) (by positivity)
    _ = _ := by ring

theorem late_group_mode_box {m n : ℕ} {u : Sector m} {δ D : ℝ}
    (ρ : Fin m → Fin n) (h : LateTreeBox u δ D) (t : ℝ) :
    LateTreeBox (lateGroupMode ρ u t) δ D := by
  refine ⟨fun k i => ?_,fun k i hne => h.support k i (right_ne_zero_of_mul hne)⟩
  rw [lateGroupMode,norm_mul,lateGroupPhase_norm,one_mul]
  exact h.size _ _

/-- A late join across two groups has the full gain η in the
Cartesian box. Every later cubic can use the box bound alone. -/
theorem late_group_cross :
    ∃ C ≥ (0 : ℝ), ∀ {n m : ℕ} {K : FastTreeKernel} {δ B D a b η t : ℝ},
    δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ B → 0 ≤ D → LateTreeRow K δ B →
    b ≤ 1 → η ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| * η^6 →
    ∀ {ρ : Fin (m+2) → Fin n} {u : Sector (m+2)}, ρ 0 ≠ ρ 1 →
      LateGroupBand ρ u a b → LateTreeProfile u δ D →
      LateTreeBox (fastTreeJoin K (lateGroupMode ρ u t)) (δ^2/16) (C*B*D*η) := by
  obtain ⟨P,hP,hJoin⟩ := late_tree_join
  obtain ⟨A,hA,hbound⟩ := late_opposite_shifts
  let N : ℝ := Fintype.card Component
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N^2*A*P,by positivity,?_⟩
  intro n m K δ B D a b η t hδ hB hD hK hb hη ht ρ u hρ hband hprof
  have hu := hprof.toLateTreeBox
  have hrow := ((hJoin hδ hB hD hK hu).2.2 hprof).2
  refine ⟨?_,(hJoin hδ hB hD hK (late_group_mode_box ρ hu t)).1.support⟩
  intro k i
  obtain ⟨q,r,he⟩ := late_group_daughters ρ hρ k
  refine (lateTreeJoin_spin_sum (A := A*(P*B*D)*η) ?_).trans_eq (by dsimp only [N]; ring)
  intro x y
  let F := lateJoinEntry K u i x y k
  have hinc (p : Space3) (hp : F p ≠ 0) : ‖q.1+p‖ ≤ 1 := by
    rw [← (he p).1]
    exact (hband _ _ (right_ne_zero_of_mul hp) _).2.trans hb
  obtain ⟨hsize,hlip,hsupp⟩ := hrow i x y k
  have hi := hbound hη ht (show 0 ≤ P*B*D by positivity) q F hsize hlip hsupp hinc
  change ‖∫ p, lateJoinEntry K (lateGroupMode ρ u t) i x y k p‖ ≤ _
  have hf (p : Space3) : lateJoinEntry K (lateGroupMode ρ u t) i x y k p =
      cis (-t*r) * (cis (-t*(‖q.1+p‖+‖q.2+p‖)) * F p) := by
    simp only [F,lateJoinEntry,lateGroupMode,(he p).2 t]
    ring
  simp_rw [hf]
  rw [integral_const_mul,norm_mul,show ‖cis (-t*r)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul]
  exact hi

end QG.Scalar.Scattering
