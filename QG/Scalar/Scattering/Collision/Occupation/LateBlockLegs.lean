import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogEnvelope

/-! Unit-energy lower bounds on the length of every leg in a nonzero active band. -/

noncomputable section
open Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

open private mixed_pair_internal from QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private hardProducts_of_markedRho_last from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogEnvelope

private theorem late_block_product_legs {m x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx₁ : x ≤ 1) (hy₁ : y ≤ 1) (hprod : m^2 / 2 ≤ 4 * (x * y)) :
    m^2 / 8 ≤ x ∧ m^2 / 8 ≤ y := by
  constructor
  · have h := mul_le_mul_of_nonneg_left hy₁ hx
    linarith only [hprod, h]
  · have h := mul_le_mul_of_nonneg_right hx₁ hy
    linarith only [hprod, h]

private theorem late_block_hard_price {κ m : ℝ} (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (hκ : κ ≤ 1/8) : κ * m^8 ≤ m^2 / 8 := by
  calc
    _ ≤ (1/8 : ℝ) * m^8 := mul_le_mul_of_nonneg_right hκ (pow_nonneg hm _)
    _ ≤ (1/8 : ℝ) * m^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hm hm₁ (by decide : 2 ≤ 8)) (by norm_num)
    _ = _ := by ring

private theorem late_block_pair_legs (p : Shell 2) (hE : (total p).1 ≤ 1) :
    ∀ i, invariantMass (total p)^2 / 8 ≤ ‖p i‖ := by
  have hprod : invariantMass (total p)^2 ≤ 4 * (‖p 0‖ * ‖p 1‖) := by
    rw [total, Fin.sum_univ_two]
    exact null_pair_mass_sq_le_energy _ _
  obtain ⟨h₀, h₁⟩ := late_block_product_legs (m := invariantMass (total p)) (norm_nonneg (p 0)) (norm_nonneg (p 1))
    ((shell_leg_norm_le_total p 0).trans hE) ((shell_leg_norm_le_total p 1).trans hE)
    (by linarith only [hprod, sq_nonneg (invariantMass (total p))])
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem late_block_mixed_square_abs_le {r s : ℕ} (p : Shell r) (q : Shell s)
    (i : Fin r) (j : Fin s) :
    |squareMass (signedLegs p q) {(Sum.inl i : PairIndex r s), Sum.inr j}| ≤
      4 * (‖p i‖ * ‖q j‖) := by
  rw [squareMass, Finset.sum_pair Sum.inl_ne_inr]
  let u := p i
  let v := q j
  change |minkowski (nullVec u - nullVec v) (nullVec u - nullVec v)| ≤ _
  have hsq : minkowski (nullVec u - nullVec v) (nullVec u - nullVec v) =
      -(2 * minkowski (nullVec u) (nullVec v)) := by
    simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  rw [hsq, abs_neg, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (minkowski_null_nonpos u v)), minkowski, nullVec, nullVec]
  change -(2 * (-‖u‖ * ‖v‖ + ⟪u, v⟫_ℝ)) ≤ 4 * (‖u‖ * ‖v‖)
  linarith only [neg_le_of_abs_le (abs_real_inner_le_norm u v)]

private theorem late_block_ordinary_legs (A : CollisionData) (c : Constants) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (hE : (total p).1 ≤ 1) (hE' : (total q).1 ≤ 1)
    (hw : ordinaryWindow A c p q ≠ 0) :
    let m := invariantMass (total p)
    (∀ i, (c.vertex / 4) * m^3 ≤ ‖p i‖) ∧ ∀ j, (c.vertex / 4) * m^3 ≤ ‖q j‖ := by
  intro m
  let L := 1 + Real.log (1 / (c.vertex * m))
  have hm : 0 < m := ordinaryWindow_mass_pos A c hr hs p q hw
  have hz : 0 < c.vertex * m := mul_pos (vertex_pos c) hm
  have hlog : L ≤ 1 / (c.vertex * m) := by
    dsimp only [L]
    linarith only [Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)]
  have hpair (i : Fin r) (j : Fin s) : c.vertex * m^3 ≤ 4 * (‖p i‖ * ‖q j‖) := by
    have hT := ordinaryWindow_transfer_pos A c p q hw _ (mixed_pair_internal hr hs i j)
    calc
      _ = m^2 / (1 / (c.vertex * m)) := by rw [one_div, div_inv_eq_mul]; ring
      _ ≤ m^2 / L := div_le_div_of_nonneg_left (sq_nonneg _) hT.1 hlog
      _ ≤ _ := hT.2.2.le.trans (late_block_mixed_square_abs_le p q i j)
  constructor
  · intro i
    let j : Fin s := ⟨0, by omega⟩
    have hj := (shell_leg_norm_le_total q j).trans hE'
    linarith only [hpair i j, mul_le_mul_of_nonneg_left hj (norm_nonneg (p i))]
  · intro j
    let i : Fin r := ⟨0, by omega⟩
    have hi := (shell_leg_norm_le_total p i).trans hE
    linarith only [hpair i j, mul_le_mul_of_nonneg_right hi (norm_nonneg (q j))]

private theorem late_block_soft_dot_le (P : Four) (hP : P ∈ futureCone) (hE : P.1 ≤ 1)
    (k : Space3) : -minkowski P (nullVec k) ≤ 2 * ‖k‖ := by
  have hv : ‖P.2‖ < P.1 := hP
  have ha := mul_le_mul_of_nonneg_right hE (norm_nonneg k)
  have hb := mul_le_mul_of_nonneg_right (hv.le.trans hE) (norm_nonneg k)
  simp only [minkowski, nullVec]
  linarith only [ha, hb, neg_le_of_abs_le (abs_real_inner_le_norm P.2 k)]

private theorem late_block_mark_legs {p : Shell 2} {q : Shell 3} {κ u : ℝ}
    (hκ : κ ≤ 1/8) (hκu : κ ≤ u^6 / 2) (hcon : total p = total q)
    (hP : total p ∈ futureCone) (hE : (total p).1 ≤ 1) (a : Fin 3)
    (hlo : (u * invariantMass (total p))^6 ≤ markedRho p q a)
    (hhi : markedRho p q a ≤ 1/16) :
    let m := invariantMass (total p)
    (∀ i, κ * m^8 ≤ ‖p i‖) ∧ ∀ j, κ * m^8 ≤ ‖q j‖ := by
  intro m
  have hm : 0 < m := invariantMass_pos_of_future _ hP
  have hhard := late_block_hard_price hm.le ((mass_le_lab_energy _ hP).trans hE) hκ
  have hdot : (u * m)^6 * m^2 ≤ -minkowski (total p) (nullVec (q a)) :=
    (le_div_iff₀ (sq_pos_of_pos hm)).mp hlo
  have hsoft : κ * m^8 ≤ ‖q a‖ := by
    have h₁ := hdot.trans (late_block_soft_dot_le _ hP hE (q a))
    have h₂ : (u * m)^6 * m^2 = u^6 * m^8 := by ring
    rw [h₂] at h₁
    have h₃ := mul_le_mul_of_nonneg_right hκu (pow_nonneg hm.le 8)
    linarith only [h₁, h₃]
  let σ := markedOutputPermutation a
  let q' := q ∘ σ
  have hcon' : total p = total q' := by simpa only [q', total_perm] using hcon
  have hhi' : markedRho p q' 2 ≤ 1/16 := by
    simpa only [markedRho, q', Function.comp_apply, σ, markedOutputPermutation_two] using hhi
  have hE' : (total q').1 ≤ 1 := hcon' ▸ hE
  obtain ⟨_, hR⟩ := hardProducts_of_markedRho_last hP hcon' hhi'
  change 7/8 * m^2 ≤ 4 * (‖q' 0‖ * ‖q' 1‖) at hR
  obtain ⟨h₀, h₁⟩ := late_block_product_legs (m := m) (norm_nonneg (q' 0)) (norm_nonneg (q' 1))
    ((shell_leg_norm_le_total q' 0).trans hE') ((shell_leg_norm_le_total q' 1).trans hE')
    (by linarith only [hR, sq_nonneg m])
  have hq' (j : Fin 3) : κ * m^8 ≤ ‖q' j‖ := by
    fin_cases j
    · exact hhard.trans h₀
    · exact hhard.trans h₁
    · change κ * m^8 ≤ ‖q' (2 : Fin 3)‖
      simpa only [q', Function.comp_apply, σ, markedOutputPermutation_two] using hsoft
  refine ⟨fun i => hhard.trans (late_block_pair_legs p hE i), fun j => ?_⟩
  simpa only [q', Function.comp_apply, Equiv.apply_symm_apply] using hq' (σ.symm j)

private theorem late_block_original_rho (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (u v : Axis)
    (hm : 0 < invariantMass (total p)) (hw : originalMark A c p q a u v ≠ 0) :
    ((c.mass)⁻¹ * invariantMass (total p))^6 ≤ markedRho p q a ∧ markedRho p q a ≤ 1/16 := by
  let t := invariantMass (total p) / c.mass
  let ρ := markedRho p q a
  have ht : 0 < t := div_pos hm (planck_pos c)
  have hn : originalWindow A c p q a ≠ 0 := fun hz => hw (originalMark_zero A c p q a u v hz)
  change A.ceiling t * A.χ (originalDistance p q a * (1 + |Real.log t|)) * A.ratio t ρ ≠ 0 at hn
  have ht' : t < 1/2 := lt_of_not_ge fun h =>
    (left_ne_zero_of_mul (left_ne_zero_of_mul hn)) (A.windows.2.2.1 t h)
  have hcut := (A.windows.2.2.2 t ⟨ht, ht'⟩).1 (subset_tsupport _ (right_ne_zero_of_mul hn))
  constructor
  · simpa only [t, div_eq_mul_inv, mul_comm (invariantMass (total p))] using hcut.1
  · exact hcut.2.trans ((pow_le_pow_left₀ ht.le ht'.le 4).trans_eq (by norm_num))

private theorem late_block_weighted_legs (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2)
    {κ : ℝ} (hκ : κ ≤ 1/8) (hκoriginal : κ ≤ (c.mass)⁻¹ ^ (6 : ℕ) / 2)
    (hκadded : κ ≤ c.vertex^6 / 2)
    (o : Bool) (weight : Fin 3 → ℝ) (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3)
    (hcon : total p = total q) (hP : total p ∈ futureCone) (hE : (total p).1 ≤ 1)
    (hn : ∑ a, (weight a : ℂ) * markEntry A c o p q i j a ≠ 0) :
    let m := invariantMass (total p)
    (∀ l, κ * m^8 ≤ ‖p l‖) ∧ ∀ l, κ * m^8 ≤ ‖q l‖ := by
  intro m
  have hm : 0 < m := invariantMass_pos_of_future _ hP
  have hsome : ∃ a, (weight a : ℂ) * markEntry A c o p q i j a ≠ 0 := by
    by_contra! hall
    exact hn (Finset.sum_eq_zero fun a _ => hall a)
  obtain ⟨a, ha⟩ := hsome
  have hentry := right_ne_zero_of_mul ha
  cases hslot : j a with
  | inr z => simp [markEntry, hslot] at hentry
  | inl z =>
    obtain ⟨u, v⟩ := z
    by_cases hspin : allScalar i ∧ (∀ b, b ≠ a → j b = sc)
    · simp only [markEntry, hslot, ite_eq_left hspin] at hentry
      cases o with
      | false => exact (hentry rfl).elim
      | true =>
        have horig : originalMark A c p q a u v ≠ 0 := by
          intro hz
          exact hentry (by simp [hz])
        obtain ⟨hlo, hhi⟩ := late_block_original_rho A c p q a u v hm horig
        exact late_block_mark_legs hκ hκoriginal hcon hP hE a hlo hhi
    · simp only [markEntry, hslot, ite_eq_right hspin] at hentry
      cases o with
      | true => exact (hentry rfl).elim
      | false =>
        have hw : markedWindow A c p q a ≠ 0 := by
          intro hz
          exact hentry (by simp [hz])
        have hc := markedWindow_cuts A c p q a hm hw
        have hz : markedZ c p ≤ 1/2 := hc.ceiling.le.trans hR
        have hhi : markedRho p q a ≤ 1/16 := hc.softUpper.le.trans
          ((pow_le_pow_left₀ (mul_pos (vertex_pos c) hm).le hz 4).trans_eq (by norm_num))
        exact late_block_mark_legs hκ hκadded hcon hP hE a hc.softLower.le hhi

set_option maxHeartbeats 700000 in
/-- At unit lab energy every leg of a nonzero active-band entry has length
at least a common positive constant times the eighth power of invariant mass. -/
theorem late_block_legs (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ (d : Canonical.ActiveBands.Data) (b r s : ℕ), 2 ≤ r → 2 ≤ s →
      ∀ (p : Shell r) (q : Shell s), total p = total q → total p ∈ futureCone →
        (total p).1 ≤ 1 → ∀ i j, ActiveBands.block d A c b r s p q i j ≠ 0 →
          let M := invariantMass (total p)
          (∀ a, κ * M^8 ≤ ‖p a‖) ∧ ∀ a, κ * M^8 ≤ ‖q a‖ := by
  let κ := min (1/8 : ℝ) (min (c.vertex / 4) (min ((c.mass)⁻¹ ^ (6 : ℕ) / 2) (c.vertex^6 / 2)))
  have hκ : κ ≤ 1/8 := min_le_left _ _
  have hκord : κ ≤ c.vertex / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hκoriginal : κ ≤ (c.mass)⁻¹ ^ (6 : ℕ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκadded : κ ≤ c.vertex^6 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκpos : 0 < κ := by
    dsimp only [κ]
    exact lt_min (by norm_num)
      (lt_min (by positivity [vertex_pos c])
        (lt_min (by positivity [planck_pos c]) (by positivity [vertex_pos c])))
  refine ⟨κ, ⟨hκpos, hκ.trans (by norm_num)⟩, ?_⟩
  intro d b r s hr hs p q hcon hP hE i j hn M
  have hE' : (total q).1 ≤ 1 := hcon ▸ hE
  have hm : 0 < M := invariantMass_pos_of_future _ hP
  have hm₁ : M ≤ 1 := (mass_le_lab_energy _ hP).trans hE
  cases b with
  | zero =>
    have hw : ordinaryWindow A c p q ≠ 0 := by
      intro hz
      apply hn
      simp [ActiveBands.block, ordinary, ordinaryBlock, hz]
    obtain ⟨hp, hq⟩ := late_block_ordinary_legs A c hr hs p q hE hE' hw
    have hprice : κ * M^8 ≤ (c.vertex / 4) * M^3 := calc
      _ ≤ (c.vertex / 4) * M^8 := mul_le_mul_of_nonneg_right hκord (pow_nonneg hm.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hm.le hm₁ (by decide : 3 ≤ 8)) (by positivity [vertex_pos c])
    exact ⟨fun a => hprice.trans (hp a), fun a => hprice.trans (hq a)⟩
  | succ b =>
    let o := decide (b % 2 = 0)
    rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
    all_goals try omega
    all_goals try (exfalso; apply hn; rw [ActiveBands.block]; split <;> rfl)
    · have hprice := late_block_hard_price hm.le hm₁ hκ
      refine ⟨fun a => hprice.trans (late_block_pair_legs p hE a), fun a => ?_⟩
      exact hprice.trans (by simpa only [← hcon] using late_block_pair_legs q hE' a)
    · have hmark : weightedMark A c o (d.angular (b/2)) p q i j ≠ 0 := by
        by_cases hb : b % 2 = 0
        · have ho : o = true := by simp [o, hb]
          rw [ho]
          simpa only [ActiveBands.block, ite_eq_left hb, originalLaw] using hn
        · have ho : o = false := by simp [o, hb]
          rw [ho]
          simpa only [ActiveBands.block, ite_eq_right hb, otherLaw] using hn
      exact late_block_weighted_legs A c hR hκ hκoriginal hκadded o
        (fun a => d.angular (b/2) (markDistance o p q a)) p q i j hcon hP hE hmark
    · have hmark : weightedMark A c o (d.angular (b/2)) q p j i ≠ 0 := by
        intro hz
        apply hn
        by_cases hb : b % 2 = 0
        · simp only [o, hb, decide_true] at hz
          simp only [ActiveBands.block, ite_eq_left hb, originalLaw, hz, map_zero]
        · simp only [o, hb, decide_false] at hz
          simp only [ActiveBands.block, ite_eq_right hb, otherLaw, hz, map_zero]
      obtain ⟨hq, hp⟩ := late_block_weighted_legs A c hR hκ hκoriginal hκadded o
        (fun a => d.angular (b/2) (markDistance o q p a)) q p j i hcon.symm (hcon ▸ hP) hE' hmark
      rw [← hcon] at hq hp
      exact ⟨hp, hq⟩

end QG.Scalar.Scattering
