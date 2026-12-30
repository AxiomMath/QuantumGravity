import QG.Scalar.Scattering.LateTime.Groups.LateGroupMargin
import QG.Scalar.Scattering.LateTime.Groups.LateGroupTaylor
import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalLine

/-! An output at distance at most one in log mass has a physical
margin controlled by the input alone. The cap includes spectators. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private late_shell_leg_norm from QG.Scalar.Scattering.LateTime.Groups.LateShellJet
open private late_group_energy_growth from QG.Scalar.Scattering.LateTime.Groups.LateGroupTaylor

variable {c : Constants} {m n : ℕ} {E δ ε : ℝ}

theorem LateLabRegion.weaken {p : Shell m} {μ F : ℝ} (h : LateLabRegion δ E p)
    (hδ : μ ≤ δ) (he : E ≤ F) : LateLabRegion μ F p :=
  ⟨h.energy.trans he,hδ.trans h.mass,fun i => hδ.trans (h.leg i)⟩

def lateGroupAt (c : Constants) (ϑ : Cutoff) (z : Shell n) (v : Space3)
    (q : Shell m) (y : ℝ) : Shell n × Shell m :=
  (z,c.hbar⁻¹ • shellAt q (massAt ϑ y) (momentumAt ϑ v y))

def lateGroupPoint (c : Constants) (a : ℝ) (k : Shell n × Shell m) : Shell n × Shell m :=
  (k.1,lateGroupMove c a k.2)

theorem late_group_at_total (c : Constants) (ϑ : Cutoff) (z : Shell n) (v : Space3)
    {q : Shell m} (hq : total q = (1,0)) (y : ℝ) :
    total (c.hbar • (lateGroupAt c ϑ z v q y).2) = momentumAt ϑ v y := by
  simp only [lateGroupAt,smul_inv_smul₀ c.quantum.ne',total_shellAt_momentumAt ϑ q hq]

theorem late_group_point_at (c : Constants) (ϑ : Cutoff) (z : Shell n) (v : Space3)
    {q : Shell m} (hq : total q = (1,0)) (y u : ℝ) :
    lateGroupPoint c (Real.exp u) (lateGroupAt c ϑ z v q y) =
      lateGroupAt c ϑ z v q (y+u) :=
  Prod.ext rfl (late_group_move_line c ϑ v hq y u)

theorem late_group_coords (c : Constants) (ϑ : Cutoff) (k : Shell n × Shell m)
    (h : total (c.hbar • k.2) ∈ futureCone) :
    ∃ (v : Space3) (q : Shell m) (y : ℝ), total q = (1,0) ∧
      k = lateGroupAt c ϑ k.1 v q y := by
  let p := c.hbar • k.2
  let P := total p
  let y := logCoordinate ϑ P
  refine ⟨P.2, restShape p, y, total_restShape p h, Prod.ext rfl ?_⟩
  have he : momentumAt ϑ P.2 y = P := momentumAt_logCoordinate ϑ P h
  have hm : massAt ϑ y = invariantMass P :=
    (invariantMass_momentumAt ϑ P.2 y).symm.trans (congrArg invariantMass he)
  change k.2 = c.hbar⁻¹ • shellAt (restShape p) (massAt ϑ y) (momentumAt ϑ P.2 y)
  rw [he,hm,shellAt_restShape p h]
  exact (inv_smul_smul₀ c.quantum.ne' _).symm

theorem late_group_density_future {p : Shell m} (h : lateGroupDensity c p ≠ 0) :
    total (c.hbar • p) ∈ futureCone := by
  apply ordinary_total_future_of_mass_pos
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun he => h ?_
  have hm : invariantMass (total (c.hbar • p)) = 0 := he.symm
  simp [lateGroupDensity,halfDensity,hm]

private theorem late_group_line_floor (ϑ : Cutoff) (v : Space3) (q : Shell m)
    {x y : ℝ} (hxy : y ≤ x+1) (hδ : δ ∈ Ioc (0:ℝ) (min (1/4) (Real.exp (-1))))
    (hx : (momentumAt ϑ v x).1 ≤ 1) (hy : (momentumAt ϑ v y).1 ≤ 1)
    (hm : δ ≤ massAt ϑ y)
    (hl : ∀ i, δ ≤ ‖shellAt q (massAt ϑ y) (momentumAt ϑ v y) i‖) :
    δ^6 ≤ massAt ϑ x ∧
      ∀ i, δ^6 ≤ ‖shellAt q (massAt ϑ x) (momentumAt ϑ v x) i‖ := by
  have hd := hδ.1
  have h₄ := hδ.2.trans (min_le_left _ _)
  have hb : δ^2 ≤ massAt ϑ x := by
    have he : Real.exp (-1)*massAt ϑ y ≤ massAt ϑ x := by
      rw [massAt,massAt,mul_left_comm,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ϑ.massUnit_pos.le
    rw [pow_two]
    exact (mul_le_mul (hδ.2.trans (min_le_right _ _)) hm hd.le (Real.exp_pos _).le).trans he
  refine ⟨(pow_le_pow_of_le_one hd.le (by linarith only [h₄]) (by decide : 2 ≤ 6)).trans hb,?_⟩
  intro i
  have hi : δ/2 ≤ ‖q i‖ := by
    have h := hl i
    rw [late_shell_leg_norm] at h
    have hv := (momentumAt_future ϑ v y).le.trans hy
    linarith only [h,real_inner_le_norm v (q i),mul_le_of_le_one_left (norm_nonneg (q i)) hv,
      mul_le_of_le_one_left (norm_nonneg (q i)) hy]
  refine le_trans ?_ (late_shell_floor ϑ v x hx q i)
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (massAt_pos ϑ x).le]
  calc
    _ = δ^5*δ := pow_succ _ _
    _ ≤ δ^5*(1/4) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = δ^2/2*(δ^2*(δ/2)) := by ring
    _ ≤ _ := by
      have := massAt_pos ϑ x
      gcongr

theorem late_group_reach (ϑ : Cutoff) {z : Shell n} {v : Space3} {q : Shell m}
    (hq : total q = (1,0)) {x u : ℝ} (hu : |u| ≤ 1)
    (hδ : δ ∈ Ioc (0:ℝ) (min (1/4) (Real.exp (-1)))) (hE : Real.exp 1 * E ≤ 1)
    (hr : LateLabRegion δ E (c.hbar • (lateGroupAt c ϑ z v q (x+u)).2))
    (he : (freeTotal c.hbar (lateGroupLine c ϑ z v q (x+u))).1 ≤ E) :
    LateLabRegion (δ^6) 1 (c.hbar • (lateGroupAt c ϑ z v q x).2) ∧
    (freeTotal c.hbar (lateGroupLine c ϑ z v q x)).1 ≤ Real.exp 1 * E := by
  let P := momentumAt ϑ v
  have h₁ : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have ha : (P (x+u)).1 ≤ E := by
    simpa only [late_group_at_total c ϑ z v hq] using hr.energy
  have h₀ : 0 ≤ E := ((norm_nonneg v).trans (momentumAt_future ϑ v _).le).trans ha
  have hE' : E ≤ 1 := (le_mul_of_one_le_left h₀ h₁).trans hE
  have hb : (P x).1 ≤ Real.exp 1 * (P (x+u)).1 :=
    late_group_energy_growth ϑ v (by linarith only [(abs_le.mp hu).1])
  have hx := hb.trans ((mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans hE)
  have hm := hr.mass
  rw [late_group_at_total c ϑ z v hq,invariantMass_momentumAt] at hm
  have hl := hr.leg
  simp only [lateGroupAt,smul_inv_smul₀ c.quantum.ne'] at hl
  obtain ⟨hmu,hleg⟩ := late_group_line_floor ϑ v q
    (show x+u ≤ x+1 from add_le_add_right (abs_le.mp hu).2 _) hδ hx (ha.trans hE') hm hl
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rwa [late_group_at_total c ϑ z v hq]
  · rwa [late_group_at_total c ϑ z v hq,invariantMass_momentumAt]
  · simpa only [lateGroupAt,smul_inv_smul₀ c.quantum.ne'] using hleg
  change (freeTotal _ (lateGroupLabel (lateGroupAt c ϑ z v q (x+u)))).1 ≤ E at he
  change (freeTotal _ (lateGroupLabel (lateGroupAt c ϑ z v q x))).1 ≤ _
  rw [late_group_label_energy,late_group_at_total c ϑ z v hq] at he ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [mul_add]
  exact add_le_add hb (le_mul_of_one_le_left (by
    simp only [lateGroupAt,total,Prod.fst_sum,nullVec]
    positivity) h₁)

end QG.Scalar.Scattering
