import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergy
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

/-! Active mass restrictions forced by a single tiny leg. The estimate
on an ordinary row uses just one internal two-leg transfer, independently
of the total number of legs on the row. -/

noncomputable section
open Filter
namespace QG.Scalar.Scattering
open ScalarModel

open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private incoming_square_abs_le outgoing_square_abs_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergy

variable {r s : ℕ} {c : Constants} {u : ℝ}

private theorem tiny_product (hu : 1 ≤ u) {p : Shell r} (hp : (total p).1 ≤ c.mass * u)
    {i : Fin r} (hi : ‖p i‖ / c.mass ≤ (1+u)^(-64 : ℤ)) (j : Fin r) :
    4 * (‖p i‖ * ‖p j‖) ≤ 4 * c.mass^2 * (1+u)^(-63 : ℤ) := by
  have hm := planck_pos c
  have hb : 0 < 1+u := by linarith
  have h₁ := (div_le_iff₀ hm).mp hi
  have h₂ := (shell_leg_norm_le_total p j).trans (hp.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hm.le))
  calc
    _ ≤ 4 * (((1+u)^(-64 : ℤ) * c.mass) * (c.mass * (1+u))) := by gcongr
    _ = 4 * c.mass^2 * ((1+u)^(-64 : ℤ) * (1+u)) := by ring
    _ = _ := by rw [← zpow_add_one₀ hb.ne']; norm_num

private theorem tiny_pair (hu : 1 ≤ u) {p : Shell 2} (hp : (total p).1 ≤ c.mass * u)
    {i : Fin 2} (hi : ‖p i‖ / c.mass ≤ (1+u)^(-64 : ℤ)) :
    invariantMass (total p) ≤ 2 * c.mass * (1+u)^(-30 : ℤ) := by
  have hm := planck_pos c
  have hb : 1 ≤ 1+u := by linarith
  have hb' : 0 < 1+u := zero_lt_one.trans_le hb
  have he : invariantMass (total p) ^ 2 ≤ 4 * (‖p 0‖ * ‖p 1‖) := by
    rw [total,Fin.sum_univ_two]
    exact null_pair_mass_sq_le_energy _ _
  apply le_of_sq_le_sq _ (by positivity)
  refine he.trans (le_trans ?_ (b := 4 * c.mass^2 * (1+u)^(-63 : ℤ)) ?_)
  · fin_cases i
    · exact tiny_product hu hp hi 1
    · rw [mul_comm ‖p 0‖]
      exact tiny_product hu hp hi 0
  · rw [mul_pow, mul_pow, ← zpow_natCast ((1+u)^(-30 : ℤ)) 2, ← zpow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hb (by norm_num)) (by positivity)

/-- The physical quartic needs only the small-invariant-mass rows when
at least one active leg has been counted. -/
theorem upperFrozen_pair_mass (hu : 1 ≤ u) (p q : Shell 2)
    (hP : total p = total q) (hp : (total p).1 ≤ c.mass * u)
    (h : (∃ i, ‖p i‖ / c.mass ≤ (1+u)^(-64 : ℤ)) ∨
         (∃ i, ‖q i‖ / c.mass ≤ (1+u)^(-64 : ℤ))) :
    invariantMass (total p) ≤ 2 * c.mass * (1+u)^(-30 : ℤ) := by
  rcases h with ⟨i,hi⟩|⟨i,hi⟩
  · exact tiny_pair hu hp hi
  · rw [hP] at hp ⊢
    exact tiny_pair hu hp hi

private theorem tiny_transfer {m : ℝ} (h : 0 < m) (hu : 1 ≤ u)
    (hc : 4 / (c.vertex * c.mass) ≤ u)
    (hL : 0 < 1 + Real.log (1 / (c.vertex*m)))
    (h₂ : m^2 / (1 + Real.log (1 / (c.vertex*m))) ≤ 4 * c.mass^2 * (1+u)^(-63 : ℤ)) :
    m ≤ c.mass * (1+u)^(-20 : ℤ) := by
  have hm := planck_pos c
  have hv := vertex_pos c
  have hb : 1 ≤ 1+u := by linarith
  have hb' : 0 < 1+u := zero_lt_one.trans_le hb
  have h₃ := (div_le_iff₀ (mul_pos hv hm)).mp hc
  have h₄ : 4 ≤ (1+u)^3 * (c.vertex * c.mass) := h₃.trans
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ hb (by decide : (3 : ℕ) ≠ 0))) (by positivity))
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / (c.vertex*m) by positivity)
  have hL' : 1 + Real.log (1 / (c.vertex*m)) ≤ 1 / (c.vertex*m) := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ hv
  calc
    _ = m^2 / (1 / (c.vertex*m)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg m) hL hL'
    _ ≤ _ := h₂
    _ ≤ ((1+u)^3 * (c.vertex * c.mass)) * c.mass^2 * (1+u)^(-63 : ℤ) := by gcongr
    _ = _ := by
      have he : (1+u)^3 * (1+u)^(-63 : ℤ) = ((1+u)^(-20 : ℤ))^3 := by
        rw [← zpow_natCast (1+u) 3, ← zpow_add₀ hb'.ne', ← zpow_natCast ((1+u)^(-20 : ℤ)) 3, ← zpow_mul]
        norm_num
      rw [mul_pow c.mass, ← he]
      ring

/-- Uniformly over every ordinary arity, a nonzero transfer with a counted
active leg lies under the invariant-mass cap used for the frozen rows. -/
theorem upperFrozen_ordinary_mass (hu : 1 ≤ u) (hc : 4 / (c.vertex * c.mass) ≤ u)
    (A : CollisionData) (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (hP : total p = total q) (hp : (total p).1 ≤ c.mass * u)
    (hW : ordinaryWindow A c p q ≠ 0)
    (h : (∃ i, ‖p i‖ / c.mass ≤ (1+u)^(-64 : ℤ)) ∨
         (∃ i, ‖q i‖ / c.mass ≤ (1+u)^(-64 : ℤ))) :
    invariantMass (total p) ≤ c.mass * (1+u)^(-20 : ℤ) := by
  have hm := ordinaryWindow_mass_pos A c hr hs p q hW
  rcases h with ⟨i,hi⟩|⟨i,hi⟩
  · let j : Fin r := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hij : i ≠ j := by
      intro h
      have he := congrArg Fin.val h
      unfold j at he
      split at he <;> simp only at he <;> omega
    have ht : {(Sum.inl i : PairIndex r s), Sum.inl j} ∈ internal (PairIndex r s) := by
      simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.card_pair (fun h => hij (Sum.inl.inj h)), PairIndex, Fintype.card_sum, Fintype.card_fin]
      omega
    have hL := ordinaryWindow_transfer_pos A c p q hW _ ht
    exact tiny_transfer hm hu hc hL.1 (hL.2.2.le.trans
      ((incoming_square_abs_le p q hij).trans (tiny_product hu hp hi j)))
  · let j : Fin s := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hij : i ≠ j := by
      intro h
      have he := congrArg Fin.val h
      unfold j at he
      split at he <;> simp only at he <;> omega
    have ht : {(Sum.inr i : PairIndex r s), Sum.inr j} ∈ internal (PairIndex r s) := by
      simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.card_pair (fun h => hij (Sum.inr.inj h)), PairIndex, Fintype.card_sum, Fintype.card_fin]
      omega
    have hL := ordinaryWindow_transfer_pos A c p q hW _ ht
    rw [hP] at hp
    exact tiny_transfer hm hu hc hL.1 (hL.2.2.le.trans
      ((outgoing_square_abs_le p q hij).trans (tiny_product hu hp hi j)))

end QG.Scalar.Scattering
