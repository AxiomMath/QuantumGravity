import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import QG.Scalar.Scattering.Radial.OccupationLogMassInverse
import QG.Scalar.Scattering.Reserves.ReserveLargeShapes
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg

/-! The upper-cell frozen energy and soft-leg count on invariant shells. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles

/-- Freeze the time component of the total at the cell endpoint in Planck units.
The leg and total are in invariant momentum coordinates. -/
def frozenLegEnergy (c : Constants) (u : ℝ) (P : Four) (k : Space3) : ℝ :=
  ‖k‖ / c.mass + (u - P.1 / c.mass) * ((invariantMass P)⁻¹ * ‖(rest P (nullVec k)).2‖)

/-- Count the legs below the frozen upper-cell energy threshold. -/
def upperFrozenCount (c : Constants) (u : ℝ) {n : ℕ} (p : Shell n) : ℕ :=
  (Finset.univ.filter fun i => frozenLegEnergy c u (total p) (p i) ≤ (1+u)^(-64 : ℤ)).card

private theorem upperFrozenCount_eq_sum (c : Constants) (u : ℝ) {n : ℕ} (p : Shell n) :
    upperFrozenCount c u p =
      ∑ i, if frozenLegEnergy c u (total p) (p i) ≤ (1+u)^(-64 : ℤ) then (1 : ℕ) else 0 :=
  (Finset.sum_boole (R := ℕ)
    (fun i => frozenLegEnergy c u (total p) (p i) ≤ (1+u)^(-64 : ℤ)) Finset.univ).symm

theorem measurable_frozenLegEnergy (c : Constants) :
    Measurable (fun z : ℝ × Four × Space3 => frozenLegEnergy c z.1 z.2.1 z.2.2) := by
  unfold frozenLegEnergy rest boostTo nullVec invariantMass minkowski
  fun_prop

theorem measurable_upperFrozenCount (c : Constants) (n : ℕ) :
    Measurable (fun z : ℝ × Shell n => upperFrozenCount c z.1 z.2) := by
  have htotal : Measurable (total (n := n)) := by
    unfold total nullVec
    fun_prop
  have hcut : Measurable (fun u : ℝ => (1+u)^(-64 : ℤ)) := by fun_prop
  simp_rw [upperFrozenCount_eq_sum]
  apply Finset.measurable_sum
  intro i _
  have he := (measurable_frozenLegEnergy c).comp (measurable_fst.prodMk
    ((htotal.comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  exact Measurable.ite (measurableSet_le he (hcut.comp measurable_fst))
    measurable_const measurable_const

theorem upperFrozenCount_perm (c : Constants) (u : ℝ) {n : ℕ}
    (p : Shell n) (σ : Equiv.Perm (Fin n)) :
    upperFrozenCount c u (p ∘ σ) = upperFrozenCount c u p := by
  simp only [upperFrozenCount_eq_sum, total_perm, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i =>
    if frozenLegEnergy c u (total p) (p i) ≤ (1+u)^(-64 : ℤ) then (1 : ℕ) else 0)

private theorem norm_restShape_eq {n : ℕ} (p : Shell n) (i : Fin n) :
    ‖restShape p i‖ = (invariantMass (total p))⁻¹ * ‖(rest (total p) (nullVec (p i))).2‖ := by
  have hm : 0 ≤ invariantMass (total p) := Real.sqrt_nonneg _
  rw [restShape, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm)]

private theorem norm_restShape_sum {n : ℕ} (p : Shell n) (hP : total p ∈ futureCone) :
    ∑ i, ‖restShape p i‖ = 1 := by
  simpa only [total, Prod.fst_sum, nullVec] using congrArg Prod.fst (total_restShape p hP)

private theorem invariantMass_eq_zero_of_time_le_norm (P : Four)
    (h₀ : 0 ≤ P.1) (hP : P.1 ≤ ‖P.2‖) : invariantMass P = 0 := by
  have hsquare := mul_self_le_mul_self h₀ hP
  apply Real.sqrt_eq_zero_of_nonpos
  rw [minkowski, real_inner_self_eq_norm_sq, neg_nonpos]
  simpa only [neg_mul, sub_eq_add_neg, pow_two, add_comm] using (sub_nonneg.mpr hsquare)

private theorem norm_restShape_le_one {n : ℕ} (p : Shell n) (i : Fin n) :
    ‖restShape p i‖ ≤ 1 := by
  by_cases hP : total p ∈ futureCone
  · rw [← norm_restShape_sum p hP]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (restShape p j)) (Finset.mem_univ i)
  · have ht : 0 ≤ (total p).1 := by
      simp only [total, Prod.fst_sum, nullVec]
      exact Finset.sum_nonneg fun j _ => norm_nonneg (p j)
    have hm := invariantMass_eq_zero_of_time_le_norm (total p) ht (le_of_not_gt hP)
    rw [norm_restShape_eq, hm, inv_zero, zero_mul]
    exact zero_le_one

theorem frozenLegEnergy_ge_actual (c : Constants) {u : ℝ} {P : Four} (k : Space3)
    (hu : P.1 / c.mass ≤ u) :
    ‖k‖ / c.mass ≤ frozenLegEnergy c u P k := by
  unfold frozenLegEnergy
  apply le_add_of_nonneg_right
  exact mul_nonneg (sub_nonneg.mpr hu)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))

/-- The frozen leg can gain at most the distance to the upper endpoint.
The bound also holds on a null total, where the inverse mass is zero. -/
theorem frozenLegEnergy_le_actual_add (c : Constants) {u : ℝ} {n : ℕ}
    (p : Shell n) (i : Fin n) (hu : (total p).1 / c.mass ≤ u) :
    frozenLegEnergy c u (total p) (p i) ≤ ‖p i‖ / c.mass + (u - (total p).1 / c.mass) := by
  unfold frozenLegEnergy
  rw [← norm_restShape_eq]
  have h := mul_le_mul_of_nonneg_left (norm_restShape_le_one p i) (sub_nonneg.mpr hu)
  simpa only [mul_one] using add_le_add_right h (‖p i‖ / c.mass)

theorem sum_frozenLegEnergy (c : Constants) (u : ℝ) {n : ℕ}
    (p : Shell n) (hP : total p ∈ futureCone) :
    ∑ i, frozenLegEnergy c u (total p) (p i) = u := by
  have hE : ∑ i, ‖p i‖ / c.mass = (total p).1 / c.mass := by
    rw [← Finset.sum_div]
    simp only [total, Prod.fst_sum, nullVec]
  simp only [frozenLegEnergy, ← norm_restShape_eq, Finset.sum_add_distrib,
    ← Finset.mul_sum, hE, norm_restShape_sum p hP, mul_one]
  ring

theorem upperFrozenCount_complement_le (c : Constants) {u : ℝ} {n : ℕ}
    (p : Shell n) (hP : total p ∈ futureCone) (hu : (total p).1 / c.mass ≤ u) :
    ((n - upperFrozenCount c u p : ℕ) : ℝ) ≤ u * (1+u)^64 := by
  let K (i : Fin n) := frozenLegEnergy c u (total p) (p i)
  let b : ℝ := (1+u)^(-64 : ℤ)
  let S := Finset.univ.filter fun i => ¬ K i ≤ b
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hE : 0 ≤ (total p).1 / c.mass := by
    apply div_nonneg _ hc.le
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  have hu0 := hE.trans hu
  have hK (i : Fin n) : 0 ≤ K i :=
    (div_nonneg (norm_nonneg _) hc.le).trans (frozenLegEnergy_ge_actual c _ hu)
  have hcount : upperFrozenCount c u p + S.card = n := by
    simpa only [upperFrozenCount, S, K, b, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => K i ≤ b))
  have hS : S.card = n - upperFrozenCount c u p := by omega
  have hprice : (S.card : ℝ) * b ≤ u := calc
    _ = ∑ i ∈ S, b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, K i :=
      Finset.sum_le_sum fun i hi => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i, K i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hK i)
    _ = u := sum_frozenLegEnergy c u p hP
  have hp : 0 < (1+u)^64 := pow_pos (by linarith) _
  rw [hS, show b = ((1+u)^64)⁻¹ by simp [b, zpow_neg]] at hprice
  exact (div_le_iff₀ hp).mp (by simpa only [div_eq_mul_inv] using hprice)

/-- Along a fixed spatial total and fixed unit-rest shape the two time-dependent
terms combine to give a formula independent of the log mass. -/
theorem frozenLegEnergy_shellAt_momentumAt (c : Constants) (u : ℝ) (ϑ : Cutoff)
    {n : ℕ} (q : Shell n) (hq : total q = (1,0)) (P : Space3) (y : ℝ) (i : Fin n) :
    frozenLegEnergy c u (total (shellAt q (massAt ϑ y) (momentumAt ϑ P y)))
      (shellAt q (massAt ϑ y) (momentumAt ϑ P y) i) =
      u * ‖q i‖ + ⟪P,q i⟫_ℝ / c.mass := by
  let m := massAt ϑ y
  let Q := momentumAt ϑ P y
  let p := shellAt q m Q
  have hm : 0 < m := mul_pos ϑ.massUnit_pos (Real.exp_pos y)
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hQ : total p = Q := total_shellAt_momentumAt ϑ q hq P y
  have hM : invariantMass Q = m := invariantMass_momentumAt ϑ P y
  have hrest : restShape p = q := by
    change restShape (shellAt q m Q) = q
    rw [← hM]
    exact restShape_shellAt q hq Q (momentumAt_future ϑ P y)
  have hv := congrArg Prod.fst (nullVec_shellAt q hm.le Q (momentumAt_future ϑ P y) i)
  change ‖p i‖ = (Q.1 * (m * ‖q i‖) + ⟪P,m • q i⟫_ℝ) / invariantMass Q at hv
  rw [real_inner_smul_right, hM] at hv
  change frozenLegEnergy c u (total p) (p i) = _
  rw [frozenLegEnergy, ← norm_restShape_eq, hrest, hQ, hv]
  field_simp [hm.ne', hc.ne']
  ring

theorem upperFrozenCount_shellAt_momentumAt (c : Constants) (u : ℝ) (ϑ : Cutoff)
    {n : ℕ} (q : Shell n) (hq : total q = (1,0)) (P : Space3) (y z : ℝ) :
    upperFrozenCount c u (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) =
      upperFrozenCount c u (shellAt q (massAt ϑ z) (momentumAt ϑ P z)) := by
  simp only [upperFrozenCount_eq_sum, frozenLegEnergy_shellAt_momentumAt c u ϑ q hq]

/-- Every reserved large-count shell in a sufficiently narrow upper cell
has exactly its prescribed number of frozen soft legs. -/
theorem upperFrozenCount_reserveGeometry (c : Constants) {M : UpperMesh}
    (C : Blocks M) (j m : ℕ) (p : Shell (m+4)) (hgeo : reserveGeometry c C j m p)
    (hhigh : 16 ≤ M.edge j)
    (hwidth : M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4) :
    upperFrozenCount c (M.edge (j+1)) p = m := by
  let u := M.edge (j+1)
  let b : ℝ := (1+u)^(-64 : ℤ)
  let E := (total p).1 / c.mass
  let h (i : Fin (m+4)) := ‖p i‖ / c.mass
  let S := Finset.univ.filter fun i => h i < (C.d j)^(-4 : ℤ)
  change E ∈ Ico (M.edge j) u ∧ S.card = m ∧ (∑ i ∈ S, h i) < E/100 ∧
    (∀ i ∈ S, h i < b/4) ∧ ∀ i ∉ S, h i ∈ Ioo (E/8) (3*E/8) at hgeo
  obtain ⟨hE, hcard, _, htiny, hhard⟩ := hgeo
  have hb : 0 < b := by
    have : 0 < (1+u : ℝ) := by linarith [hE.1, hE.2]
    exact zpow_pos this _
  have hb1 : b ≤ 1 := by
    have hbase : 1 ≤ (1+u : ℝ) := by linarith [hE.1, hE.2]
    have hp : 1 ≤ (1+u : ℝ)^64 := one_le_pow₀ hbase
    simpa [b, zpow_neg, ← one_div] using (one_div_le_one_div_of_le zero_lt_one hp)
  have hewidth : u - E ≤ b / 4 := (sub_le_sub_left hE.1 u).trans hwidth
  have he (i : Fin (m+4)) :
      frozenLegEnergy c u (total p) (p i) ≤ b ↔ i ∈ S := by
    constructor
    · intro hbnd
      by_contra hi
      have ha := frozenLegEnergy_ge_actual c (p i) hE.2.le
      have hlarge := (hhard i hi).1
      change h i ≤ frozenLegEnergy c u (total p) (p i) at ha
      linarith [hE.1]
    · intro hi
      have ha := frozenLegEnergy_le_actual_add c p i hE.2.le
      change frozenLegEnergy c u (total p) (p i) ≤ h i + (u-E) at ha
      linarith [htiny i hi]
  have hS : (Finset.univ.filter fun i =>
      frozenLegEnergy c u (total p) (p i) ≤ b) = S := by
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using he i
  change (Finset.univ.filter fun i => frozenLegEnergy c u (total p) (p i) ≤ b).card = m
  rw [hS, hcard]

theorem upperFrozenCount_reserveLargeShapes (c : Constants) {M : UpperMesh}
    (C : Blocks M) (ϑ : Cutoff) {j m : ℕ} {P : Space3} {q : Shell (m+4)} {y : ℝ}
    (hq : q ∈ reserveLargeShapes (c := c) C ϑ j m P)
    (hy : y ∈ Icc ((largeProfile c M ϑ j m).left P) ((largeProfile c M ϑ j m).right P))
    (hhigh : 16 ≤ M.edge j)
    (hwidth : M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4) :
    upperFrozenCount c (M.edge (j+1)) (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) = m :=
  upperFrozenCount_reserveGeometry c C j m _ (reserveLargeShapes_geometry C hq hy) hhigh hwidth

/-- On a concatenation, both summands use the total of the entire shell. -/
theorem upperFrozenCount_append (c : Constants) (u : ℝ) {r n : ℕ}
    (p : Shell r) (k : Shell n) :
    let P := total p + total k
    upperFrozenCount c u (Fin.append p k) =
      (Finset.univ.filter fun i => frozenLegEnergy c u P (p i) ≤ (1+u)^(-64 : ℤ)).card +
      (Finset.univ.filter fun i => frozenLegEnergy c u P (k i) ≤ (1+u)^(-64 : ℤ)).card := by
  simp only [upperFrozenCount_eq_sum, total_append, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [Finset.sum_boole, Finset.sum_boole]
  rfl

/-- Conservation makes the spectator count cancel exactly in the signed change. -/
theorem upperFrozenCount_spectator_sub (c : Constants) (u : ℝ) {r s n : ℕ}
    (p : Shell r) (q : Shell s) (k : Shell n) (hP : total p = total q) :
    let P := total p + total k
    (upperFrozenCount c u (Fin.append p k) : ℤ) - upperFrozenCount c u (Fin.append q k) =
      ((Finset.univ.filter fun i => frozenLegEnergy c u P (p i) ≤ (1+u)^(-64 : ℤ)).card : ℤ) -
        (Finset.univ.filter fun i => frozenLegEnergy c u P (q i) ≤ (1+u)^(-64 : ℤ)).card := by
  dsimp only
  rw [upperFrozenCount_append, upperFrozenCount_append, ← hP]
  push_cast
  abel

theorem upperFrozenCount_spectator_abs_le (c : Constants) (u : ℝ) {r s n : ℕ}
    (p : Shell r) (q : Shell s) (k : Shell n) (hP : total p = total q) :
    |(upperFrozenCount c u (Fin.append p k) : ℤ) - upperFrozenCount c u (Fin.append q k)| ≤
      (r : ℤ) + s := by
  rw [upperFrozenCount_spectator_sub c u p q k hP]
  apply abs_le.mpr
  have ha := Finset.card_filter_le (Finset.univ : Finset (Fin r))
    (fun i => frozenLegEnergy c u (total p + total k) (p i) ≤ (1+u)^(-64 : ℤ))
  have hb := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun i => frozenLegEnergy c u (total p + total k) (q i) ≤ (1+u)^(-64 : ℤ))
  simp only [Finset.card_univ, Fintype.card_fin] at ha hb
  omega

/-- A change requires an active leg below the threshold in actual energy. -/
theorem exists_active_soft_of_upperFrozenCount_ne (c : Constants) {u : ℝ} {r s n : ℕ}
    (p : Shell r) (q : Shell s) (k : Shell n) (hP : total p = total q)
    (hu : (total (Fin.append p k)).1 / c.mass ≤ u)
    (hne : upperFrozenCount c u (Fin.append p k) ≠ upperFrozenCount c u (Fin.append q k)) :
    (∃ i, ‖p i‖ / c.mass ≤ (1+u)^(-64 : ℤ)) ∨
      (∃ i, ‖q i‖ / c.mass ≤ (1+u)^(-64 : ℤ)) := by
  rw [total_append] at hu
  by_contra! hnone
  obtain ⟨hp,hq⟩ := hnone
  let P := total p + total k
  have ha : (Finset.univ.filter fun i =>
      frozenLegEnergy c u P (p i) ≤ (1+u)^(-64 : ℤ)).card = 0 :=
    Finset.card_filter_eq_zero_iff.mpr fun i _ hi =>
      (not_le.mpr (hp i)) ((frozenLegEnergy_ge_actual c (p i) hu).trans hi)
  have hb : (Finset.univ.filter fun i =>
      frozenLegEnergy c u P (q i) ≤ (1+u)^(-64 : ℤ)).card = 0 :=
    Finset.card_filter_eq_zero_iff.mpr fun i _ hi =>
      (not_le.mpr (hq i)) ((frozenLegEnergy_ge_actual c (q i) hu).trans hi)
  have h := upperFrozenCount_spectator_sub c u p q k hP
  change _ = ((Finset.univ.filter fun i =>
    frozenLegEnergy c u P (p i) ≤ (1+u)^(-64 : ℤ)).card : ℤ) -
      (Finset.univ.filter fun i => frozenLegEnergy c u P (q i) ≤ (1+u)^(-64 : ℤ)).card at h
  rw [ha, hb] at h
  omega

end QG.Scalar.Scattering
