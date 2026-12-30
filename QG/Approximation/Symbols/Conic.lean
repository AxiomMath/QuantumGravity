import QG.Approximation.Symbols.Bend

/-! Uniform homogeneity outside a common ball, in both directions.
The parameters range over arbitrary compact subsets of the code space. -/

noncomputable section
open Set Filter NormedSpace
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def SmoothFamily (f : Code → Space3 → F) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry f)

namespace SmoothFamily
variable {f : Code → Space3 → F} (h : SmoothFamily f)
include h

theorem slice (t : Code) : ContDiff ℝ ∞ (f t) := by
  have hs := (show ContDiff ℝ ∞ (Function.uncurry f) from h).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun k : Space3 => (t,k)))
  exact hs

theorem diff : SmoothFamily (fun t => fderiv ℝ (f t)) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry (fun x : Code × Space3 => f x.1)) := by
    have ha : ContDiff ℝ ∞ (fun x : (Code × Space3) × Space3 => (x.1.1,x.2)) :=
      contDiff_fst.fst.prodMk contDiff_snd
    exact (show ContDiff ℝ ∞ (Function.uncurry f) from h).comp ha
  exact hs.fderiv contDiff_snd (by simp)

theorem iterated (n : ℕ) : SmoothFamily (fun t => iteratedFDeriv ℝ n (f t)) := by
  induction n with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ Space3 F).symm.contDiff.comp
      (show ContDiff ℝ ∞ (Function.uncurry f) from h)
  | succ n ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    have hd := ih.diff
    unfold SmoothFamily at hd ⊢
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space3) F).symm.contDiff.comp hd

theorem continuous : Continuous (Function.uncurry f) :=
  (show ContDiff ℝ ∞ (Function.uncurry f) from h).continuous

end SmoothFamily

def HomogeneousAtInfinity (d : ℕ) (f : Code → Space3 → F) : Prop :=
  ∀ K : Set Code, IsCompact K → ∃ R : ℝ, 1 ≤ R ∧
    ∀ t ∈ K, ∀ x, R < ‖x‖ → ∀ a : ℝ, 1 ≤ a → f t (a • x) = a^d • f t x

namespace Direction
variable (D : Direction)

theorem bend_homogeneous : HomogeneousAtInfinity 1 D.bend := by
  intro K hK
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_sphere (0:Space3) 1)).exists_bound_of_continuousOn
    D.angular_smooth.continuous.continuousOn
  let R := max 2 (2 * Real.exp M)
  have hR : 2 ≤ R := le_max_left _ _
  have tail (t : Code) (ht : t ∈ K) (x : Space3) (hx : R < ‖x‖) :
      D.bend t x = Real.exp (D.angular t (normalize x)) • x := by
    have hx' := hR.trans_lt hx
    have hn := norm_normalize (norm_pos_iff.mp (by linarith : 0 < ‖x‖))
    have hb := hM (t, normalize x) ⟨ht, by simp [hn]⟩
    change ‖D.angular t (normalize x)‖ ≤ M at hb
    rw [Real.norm_eq_abs] at hb
    have ha : -D.angular t (normalize x) ≤ M := (neg_le_abs _).trans hb
    have hu : 2 ≤ ‖x‖ * Real.exp (D.angular t (normalize x)) := by
      rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) (by norm_num)).trans
        ((le_max_right _ _).trans hx.le)
    rw [bend, Radial.move_far hx'.le hu, mul_comm ‖x‖, ← smul_smul, norm_smul_normalize]
  refine ⟨R, by linarith, fun t ht x hx a ha => ?_⟩
  have ha' := zero_lt_one.trans_le ha
  have he : R < ‖a • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha'.le]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) ha)
  rw [tail _ ht _ he, tail _ ht _ hx, normalize_smul_of_pos ha', pow_one, smul_comm]

theorem forward_homogeneous : HomogeneousAtInfinity 1 D.forward := by
  intro K hK
  obtain ⟨R,hR,h⟩ := D.bend_homogeneous K hK
  exact ⟨R,hR,fun t ht x hx a ha => by
    rw [forward, h _ ht _ hx a ha, forward, smul_comm]⟩

theorem backward_homogeneous : HomogeneousAtInfinity 1 D.backward := by
  intro K hK
  obtain ⟨R,hR,h⟩ := D.bend_homogeneous _ (hK.image continuous_neg)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨max 1 (R * Real.exp C), le_max_left _ _, fun t ht x hx a ha => ?_⟩
  have hc : R < ‖Real.exp (-t.1) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
    have hu := hC t ht
    rw [Real.norm_eq_abs] at hu
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans hu))
      (by linarith : 0 ≤ R)).trans_lt ((le_max_right _ _).trans_lt hx)
  rw [backward, smul_comm (Real.exp _), h _ (mem_image_of_mem _ ht) _ hc a ha]
  rfl

theorem forward_ray (t : Code) (x : Space3) : ∃ a : ℝ, 0 < a ∧ D.forward t x = a • x := by
  rcases le_or_gt ‖x‖ 1 with h|h
  · exact ⟨_, Real.exp_pos t.1, by rw [forward, bend_small D _ h]⟩
  have hn : 0 < ‖x‖ := zero_lt_one.trans h
  have hm : 0 < Radial.move ‖x‖ (D.angular t (normalize x)) :=
    zero_lt_one.trans (Radial.move_gt h _)
  refine ⟨Real.exp t.1 * (Radial.move ‖x‖ (D.angular t (normalize x)) * ‖x‖⁻¹),
    by positivity, ?_⟩
  rw [forward, bend, ← smul_smul, ← smul_smul]
  rfl

theorem backward_ray (t : Code) (x : Space3) : ∃ a : ℝ, 0 < a ∧ D.backward t x = a • x := by
  obtain ⟨a,ha,he⟩ := D.forward_ray t (D.backward t x)
  rw [forward_backward] at he
  exact ⟨a⁻¹, inv_pos.mpr ha, by conv_rhs => rw [he, inv_smul_smul₀ ha.ne']⟩

end Direction
end QG.Approximation
