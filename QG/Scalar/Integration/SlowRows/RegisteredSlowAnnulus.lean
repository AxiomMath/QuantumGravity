import QG.Scalar.Fields.Occupation.OccupiedMixedCoefficient
import QG.Scalar.Fields.Occupation.OccupiedCreationGate
import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice

/-! The sharp mixed plane in the same physical annulus as the slow occupation. All three
signs are taken before evaluating the cutoff. `sp:I:obs:correction` and
`sp:I:obs:slow-comm`. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich
open Canonical.RadialDelay (legEnergy)
open private weightTerm radialTerm radius scale rho_mem from QG.Boson.Dyadic
open private shellWeight_legLower from QG.Scalar.Fields.Occupation.OccupiedCreationShell
open private annularSlot_le_radius from QG.Scalar.Fields.Occupation.OccupiedCreationGate
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem slow_shell_bounds (cut : ShearCut) (j : ℕ)
    (hj : cut.first ≤ j) (k : Shell 3) (hk : weightTerm cut k (j - cut.first) ≠ 0) :
    ∀ i, r j * ‖k i‖ ≤ 2 ∧ 1 < r j * Real.sqrt (Real.log (2 + r j)) * ‖k i‖ := by
  have hs : scale cut (j - cut.first) = r j := by
    rw [scale, Nat.sub_add_cancel hj]
    rfl
  have hρ : cut.rho (scale cut (j - cut.first) * radius k) ≠ 0 := by
    intro h
    apply hk
    rw [weightTerm, radialTerm, h, zero_mul]
  rw [hs] at hρ
  intro i
  have h := shellWeight_legLower cut k (j - cut.first) hk i
  rw [hs] at h
  exact ⟨(mul_le_mul_of_nonneg_left (annularSlot_le_radius k i) (radialDyad_pos j).le).trans
    (rho_mem cut hρ).2.le, h⟩

private theorem slow_log_bound {R : ℝ} (hR : 2 ≤ R) :
    Real.log (2 + R) ≤ 2 * Real.log R := by
  have h : 0 < R := by linarith
  calc
    _ ≤ Real.log (R * R) := Real.log_le_log (by positivity) (by nlinarith)
    _ = _ := by rw [Real.log_mul h.ne' h.ne', two_mul]

private theorem slow_leg_energy (c : Constants) {lo hi R : ℝ}
    (hlo : lo ≤ c.hbar / (2 * c.mass)) (hhi : 2 * c.hbar / c.mass ≤ hi)
    (hR : 2 ≤ R) {x : Space3} (hu : R * ‖x‖ ≤ 2)
    (hl : 1 < R * Real.sqrt (Real.log (2 + R)) * ‖x‖) :
    legEnergy c x ∈ Icc (lo / (R * Real.sqrt (Real.log R))) (hi / R) := by
  have h := c.quantum
  have hm := mass_pos c
  have hr : 0 < R := by linarith
  have hlr := Real.log_pos (show 1 < R by linarith)
  have hs : Real.sqrt (Real.log (2 + R)) ≤ 2 * Real.sqrt (Real.log R) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hlr.le]
    linarith [slow_log_bound hR]
  have hb : 1 ≤ R * (2 * Real.sqrt (Real.log R)) * ‖x‖ :=
    hl.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hr.le) (norm_nonneg _))
  unfold legEnergy
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < R * Real.sqrt (Real.log R))).mpr
    apply hlo.trans
    calc
      _ ≤ c.hbar / (2 * c.mass) * (R * (2 * Real.sqrt (Real.log R)) * ‖x‖) :=
        le_mul_of_one_le_right (by positivity) hb
      _ = _ := by ring
  · apply (le_div_iff₀ hr).mpr
    calc
      _ = R * ‖x‖ * (c.hbar / c.mass) := by ring
      _ ≤ 2 * (c.hbar / c.mass) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ hi := by rwa [← mul_div_assoc]

/-- A common annulus can be enlarged further when choosing all the
cubical modes of the pure creation part. -/
theorem slow_mixed_support (c : Constants) (cut : ShearCut) {lo hi : ℝ}
    (hlo : lo ≤ c.hbar / (2 * c.mass)) (hhi : 2 * c.hbar / c.mass ≤ hi)
    {j : ℕ} (hr : 2 ≤ r j) (a : Spins 3) :
    let ann := legEnergy c ⁻¹' Icc (lo / (r j * Real.sqrt (Real.log (r j)))) (hi / r j)
    ∀ q : Space3 × Space3, cubicLabMixed c cut j (cubicMixedPlane q) a ≠ 0 →
      q.1 ∈ ann ∧ q.2 ∈ ann ∧ q.1 + q.2 ∈ ann := by
  intro ann q h
  let k := cubicMixedSigned (cubicMixedPlane q)
  have hj : cut.first ≤ j := by
    by_contra hn
    exact h (by simp [cubicLabMixed, cubicProjectSpins, cubicLabMixedRaw, cubicLabWhiteShell, hn])
  have hw : weightTerm cut k (j - cut.first) ≠ 0 := by
    intro hz
    unfold k at hz
    exact h (by simp [cubicLabMixed, cubicProjectSpins, cubicLabMixedRaw, cubicLabWhiteShell, hj, hz])
  have hmem (i : Fin 3) : k i ∈ ann :=
    let hki := slow_shell_bounds cut j hj k hw i
    slow_leg_energy c hlo hhi hr hki.1 hki.2
  have hneg (x : Space3) : -x ∈ ann ↔ x ∈ ann := by
    simp only [ann, mem_preimage, legEnergy, norm_neg]
  exact ⟨(hneg _).mp (hmem 0), (hneg _).mp (hmem 1), hmem 2⟩

end QG.Scalar.Integration.RegisteredSplitting
