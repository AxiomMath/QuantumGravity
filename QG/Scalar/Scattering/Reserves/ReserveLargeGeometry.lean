import QG.Scalar.Scattering.Reserves.CellProfile
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

/-! Lab energies of transverse unit rest shapes. -/

noncomputable section
open Set
open scoped InnerProductSpace Classical BigOperators

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

/-- A reserve floor at least one supplies the hard-leg threshold
separation in every active block. -/
theorem reserve_threshold_floor {M : UpperMesh} (C : Blocks M) (hres : 1 ≤ C.Eres)
    (j : ℕ) (hj : C.active j) : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8 := by
  have hd : 4 * C.Eres ≤ C.d j := by
    refine C.firstUpper.trans ?_
    exact zpow_le_zpow_right₀ (by norm_num)
      (by simp : C.firstPower + ((0 : ℕ) : ℤ) ≤ C.firstPower + (C.block j : ℤ))
  have h4 : 4 ≤ C.d j := (by linarith : 4 ≤ 4 * C.Eres).trans hd
  have hpow : (4 : ℝ)^4 ≤ (C.d j)^4 := pow_le_pow_left₀ (by norm_num) h4 4
  have hfinal : (1 : ℝ)/8 ≤ M.edge j / 8 :=
    div_le_div_of_nonneg_right (hres.trans hj) (by norm_num)
  refine le_trans ?_ hfinal
  rw [show (-4 : ℤ) = -(4 : ℕ) by decide, zpow_neg, zpow_natCast]
  rw [one_div]
  exact (inv_le_inv₀ (by positivity) (by norm_num)).2
    (show 8 ≤ (C.d j)^4 from (by norm_num : 8 ≤ (4 : ℝ)^4).trans hpow)

/-- A leg perpendicular to the total spatial momentum acquires the same
ratio of laboratory to rest energy as the reconstructed total. -/
theorem reserve_transverse_leg_energy (c : Constants) (ϑ : Cutoff)
    {n : ℕ} (q : Shell n) (P : Space3) (y : ℝ) (i : Fin n)
    (hi : ⟪P, q i⟫_ℝ = 0) :
    ‖shellAt q (massAt ϑ y) (momentumAt ϑ P y) i‖ / c.mass =
      physicalEnergy c ϑ P y * ‖q i‖ := by
  let Q := momentumAt ϑ P y
  let m := massAt ϑ y
  have hm : 0 < m := mul_pos ϑ.massUnit_pos (Real.exp_pos y)
  have hQ : ‖Q.2‖ < Q.1 := momentumAt_future ϑ P y
  have hmass : invariantMass Q = m := invariantMass_momentumAt ϑ P y
  have h := congrArg Prod.fst (nullVec_shellAt q hm.le Q hQ (i := i))
  change ‖shellAt q m Q i‖ = (boostTo Q (m • nullVec (q i))).1 at h
  rw [h]
  change ((Q.1 * (m * ‖q i‖) + ⟪Q.2, m • q i⟫_ℝ) / invariantMass Q) / c.mass =
    (Q.1 / c.mass) * ‖q i‖
  rw [real_inner_smul_right, show ⟪Q.2, q i⟫_ℝ = 0 from hi, mul_zero, add_zero, hmass]
  field_simp

/-- Sufficient conditions on transverse rest lengths that give the canonical
large-count geometry uniformly throughout a chosen radial interval. -/
theorem reserve_transverse_geometry (c : Constants) {M : UpperMesh} (C : Blocks M)
    (ϑ : Cutoff) (j m : ℕ) (q : Shell (m+4)) (P : Space3) (y : ℝ)
    (ht : total q = (1, 0)) (hP : ∀ i, ⟪P, q i⟫_ℝ = 0)
    (hE : physicalEnergy c ϑ P y ∈ M.cell j)
    (I : Finset (Fin (m+4))) (hI : I.card = m)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (hsmall : ∀ i ∈ I,
      M.edge (j+1) * ‖q i‖ < min ((C.d j)^(-4 : ℤ)) (((1+M.edge (j+1))^(-64 : ℤ))/4))
    (hmass : (∑ i ∈ I, ‖q i‖) < 1/100)
    (hbig : ∀ i ∉ I, ‖q i‖ ∈ Ioo (1/8 : ℝ) (3/8)) :
    reserveGeometry c C j m (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) := by
  let E := physicalEnergy c ϑ P y
  let k := shellAt q (massAt ϑ y) (momentumAt ϑ P y)
  have hpos : 0 < E := (M.first ▸ M.low).trans_le
    ((M.ordered.monotone (Nat.zero_le j)).trans hE.1)
  have hleg (i : Fin (m+4)) : ‖k i‖ / c.mass = E * ‖q i‖ :=
    reserve_transverse_leg_energy c ϑ q P y i (hP i)
  have hlab : (total k).1 / c.mass = E := by
    change (total (shellAt q (massAt ϑ y) (momentumAt ϑ P y))).1 / c.mass = _
    rw [total_shellAt_momentumAt ϑ q ht]
    rfl
  have htiny (i : Fin (m+4)) (hi : i ∈ I) :
      ‖k i‖ / c.mass < min ((C.d j)^(-4 : ℤ)) (((1+M.edge (j+1))^(-64 : ℤ))/4) := by
    rw [hleg]
    exact (mul_le_mul_of_nonneg_right hE.2.le (norm_nonneg _)).trans_lt (hsmall i hi)
  have hhard (i : Fin (m+4)) (hi : i ∉ I) :
       ‖k i‖ / c.mass ∈ Ioo (E/8) (3*E/8) := by
    have h := hbig i hi
    rw [hleg]
    constructor
    · convert mul_lt_mul_of_pos_left h.1 hpos using 1; ring
    · convert mul_lt_mul_of_pos_left h.2 hpos using 1; ring
  have hf : Finset.univ.filter (fun i : Fin (m+4) => ‖k i‖ / c.mass < (C.d j)^(-4 : ℤ)) = I := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_contra hn
      exact hi.not_ge (hfloor.trans ((div_le_div_of_nonneg_right hE.1 (by norm_num)).trans (hhard i hn).1.le))
    · exact fun hi => (htiny i hi).trans_le (min_le_left _ _)
  unfold reserveGeometry
  change (total k).1 / c.mass ∈ M.cell j ∧ _
  rw [hlab, hf]
  refine ⟨hE, hI, ?_, fun i hi => (htiny i hi).trans_le (min_le_right _ _), hhard⟩
  change (∑ i ∈ I, ‖k i‖ / c.mass) < E/100
  have hsum : (∑ i ∈ I, ‖k i‖ / c.mass) = E * ∑ i ∈ I, ‖q i‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hleg i
  rw [hsum]
  convert mul_lt_mul_of_pos_left hmass hpos using 1
  ring

end QG.Scalar.Scattering
