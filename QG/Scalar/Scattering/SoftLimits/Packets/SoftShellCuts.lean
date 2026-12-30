import QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame
import QG.Scalar.Scattering.SoftLimits.Packets.Scales
import QG.Scalar.Scattering.SoftLimits.Packets.Windows

/-! At the observed soft fraction the ordinary block vanishes by
a two-leg square. The hard-energy factors on all four other legs
are exactly one, including at the original logarithmic angular cuts. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Boson
open private future_of_positive_mass restEnergy_eq nullPairMass
  from QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame

private theorem softShell_incoming {p : Shell 2} (hm : 0 < invariantMass (total p)) (i : Fin 2) :
    (rest (total p) (nullVec (p i))).1 = invariantMass (total p) / 2 := by
  have he : invariantMass (total p) ^ 2 = -2 * minkowski (nullVec (p 0)) (nullVec (p 1)) := by
    have h := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
    change invariantMass (total p) ^ 2 = -minkowski (total p) (total p) at h
    refine h.trans ?_
    rw [total, Fin.sum_univ_two, nullPairMass, neg_mul]
  have hh : -minkowski (total p) (nullVec (p i)) = invariantMass (total p)^2 / 2 := by
    rw [he,total,minkowski_sum_left,Fin.sum_univ_two]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, minkowski_null_self,
      minkowski_comm (nullVec (p 1)) (nullVec (p 0))] <;> ring
  rw [restEnergy_eq _ (future_of_positive_mass p hm), hh]
  field_simp

/-- The marked kernel here uses only its angular cutoffs once the
three explicit radial plateau factors have been applied. -/
theorem softShell_cuts (A : CollisionData) (c : Constants) :
    ∃ M > (0:ℝ), ∀ (p : Shell 2) (q : Shell 3), total p = total q →
      invariantMass (total p) ∈ Ioc 0 M → markedRho p q 2 ≤ markedZ c p ^ 4 →
      let m := invariantMass (total p)
      let hard := fun v => A.χ (12 * (rest (total p) (nullVec v)).1 / m - 2)
      ordinaryWindow A c p q = 0 ∧ (∀ i, hard (p i) = 1) ∧ ∀ j, j ≠ 2 → hard (q j) = 1 := by
  obtain ⟨M,hM,hsmall,_⟩ := exists_smallMass c 1 zero_lt_one
  refine ⟨min M ((1/2)/c.vertex),lt_min hM (div_pos (by norm_num) (vertex_pos c)),?_⟩
  intro p q hcon hm hρ m hard
  let u : FiveShell := ⟨(p,q),hcon,hm.1⟩
  have hp : 0 < m := hm.1
  have hz : 0 < c.vertex * m := mul_pos (vertex_pos c) hp
  have hz' : c.vertex * m ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (vertex_pos c)).mp (hm.2.trans (min_le_right _ _))
  have hsmall' := hsmall m ⟨hp,hm.2.trans (min_le_left _ _)⟩
  have hr : rho u 2 ≤ envelope c m := hρ.trans (le_max_right _ _)
  have hgate (v : Space3) (h : m/3 ≤ (rest (total p) (nullVec v)).1) : hard v = 1 := by
    apply A.step.2.2
    rw [ge_iff_le, le_sub_iff_add_le, le_div_iff₀ hp]
    linarith only [h]
  refine ⟨?_, fun i => hgate _ ?_,fun j hj => hgate _ ?_⟩
  · by_contra h
    have hs : u ∈ tsupport (fun v : FiveShell => ordinaryWindow A c v.val.1 v.val.2) :=
      subset_closure h
    have hlog := Real.log_nonneg ((one_le_div hz).mpr (show c.vertex*m ≤ 1 by linarith))
    apply hsmall'.2.2.2.not_ge
    apply (ordinary_bound A c 2 0 (by decide) u hs).trans
    rw [mul_comm (2 * envelope c m)]
    exact mul_le_mul_of_nonneg_left
      ((virtuality_le u 2 0 (by decide)).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
      (by change 0 ≤ 1 + Real.log (1 / (c.vertex * m)); linarith)
  · rw [softShell_incoming hm.1]
    change m / 3 ≤ m / 2
    linarith
  · have hs : rho u 2 ≤ (1/2:ℝ)^4 := hρ.trans (pow_le_pow_left₀ hz.le hz' 4)
    have hh : (1:ℝ)/3 ≤ rho u j := by linarith only [two_fractions u j 2 hj,hs]
    rw [restEnergy_eq _ (future_of_positive_mass p hm.1)]
    change m / 3 ≤ m * rho u j
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh hp.le

end QG.Scalar.Scattering
