import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedPass
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

/-! Sum the inserted dyads, retaining the clear columns and the ordinary graph error. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private rareReturn_graph_tsum from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

set_option autoImplicit false

/-- The closed generator sums the original columns. The capped comparison
spends half of the incident dyadic power and the error returns to the
ordinary graph by interpolation. -/
theorem sum_inserted {c : Constants} {R : ShiftRows c} {G : PartialOp completedHilbert}
    (hG : G.IsClosed) (V X : Unitary completedHilbert completedHilbert)
    {C B M Q P D : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    {v d z : ℕ → completedHilbert.E} {u : completedHilbert.E}
    (hv : HasSum v u) (hp : DyadicBudget (46/15) v P)
    (hg : ∀ j, Graph G (V (v j)) (d j))
    (hz : ∀ j, R.Clear (D*r j) (z j) ∧ ClippedCaps c D (r j) (z j))
    (hn : ∀ j, ‖z j‖ ≤ C*Q*r j^(23/15 : ℝ)*‖v j‖)
    (he : ∀ j, ‖X (d j)-z j‖ ≤ B*r j^(-(12 : ℝ))*(Q*‖v j‖))
    (ht : ∀ j, (base c).F.energy.graphBound (46/15) (X (d j)-z j)
      (M*r j^(10 : ℝ)*(Q*‖v j‖))) :
    ∃ y, Graph G (V u) y ∧ R.Passed (23/15) D (X y) ((C+2*Real.sqrt (B*M))*(Q*P)) := by
  let K := C*Q
  have hK : 0 ≤ K := mul_nonneg hC hQ
  have hr (j : ℕ) : 0 < r j := zero_lt_one.trans_le (r_one_le j)
  have hRows (j : ℕ) : r j^(23/15 : ℝ)*‖z j‖ ≤ K*(r j^(46/15 : ℝ)*‖v j‖) := calc
    _ ≤ r j^(23/15 : ℝ)*(K*r j^(23/15 : ℝ)*‖v j‖) :=
      mul_le_mul_of_nonneg_left (hn j) (Real.rpow_nonneg (hr j).le _)
    _ = K*(r j^(23/15 : ℝ)*r j^(23/15 : ℝ)) * ‖v j‖ := by ring
    _ = _ := by rw [← Real.rpow_add (hr j), show (23/15 : ℝ)+23/15 = 46/15 by norm_num, mul_assoc]
  have hBudget : DyadicBudget (23/15) z (K*P) := by
    intro I
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp I) (sq_nonneg K))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (hr j).le _) (norm_nonneg _))
        (hRows j) 2
  have hZnorm (j : ℕ) : ‖z j‖ ≤ K*P*(1/2 : ℝ)^j := by
    have hj := hBudget {j}
    rw [Finset.sum_singleton] at hj
    have hpj := (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg (hr j).le _) (norm_nonneg _))
      (mul_nonneg hK hP)).mp hj
    have hLower : r j ≤ r j^(23/15 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (r_one_le j) (by norm_num : (1 : ℝ) ≤ 23/15)
    have hInv : (r j)⁻¹ = (1/2 : ℝ)^j := by rw [r, div_pow, one_pow, one_div]
    rw [← hInv, ← div_eq_mul_inv]
    exact (le_div_iff₀ (hr j)).2
      (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hLower (norm_nonneg _)).trans hpj)
  have hZsum : Summable z := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left (K*P))
    hZnorm
  let e (j : ℕ) := X (d j) - z j
  have hvN (j : ℕ) : ‖v j‖ ≤ P := hp.bound (by norm_num) hP j
  have hNorm (j : ℕ) : ‖e j‖ ≤ B*r j^(-(10 : ℝ)-2)*(Q*P) := by
    rw [show -(10 : ℝ)-2 = -12 by norm_num]
    exact (he j).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hvN j) hQ)
      (mul_nonneg hB (Real.rpow_nonneg (hr j).le _)))
  have hTop (j : ℕ) : (base c).F.energy.graphBound (2*(23/15)) (e j) (M*r j^(10 : ℝ)*(Q*P)) := by
    obtain ⟨b, hb, hbN⟩ := ht j
    rw [show (2 : ℝ)*(23/15) = 46/15 by norm_num]
    exact ⟨b, hb, hbN.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hvN j) hQ)
      (mul_nonneg hM (Real.rpow_nonneg (hr j).le _)))⟩
  obtain ⟨a, ha, hA⟩ := response_power_errors (base c).F.energy
    (elementaryBoundary c).free.positive (by norm_num) hB hM (mul_nonneg hQ hP) e hNorm hTop
  change completedHilbert.E at a
  let y := X.symm (a + ∑' j, z j)
  have hXsum : HasSum (fun j => X (d j)) (a + ∑' j, z j) :=
    (ha.add hZsum.hasSum).congr_fun fun j => (sub_add_cancel (X (d j)) (z j)).symm
  have hDsum : HasSum d y :=
    (hXsum.map X.symm X.symm.continuous).congr_fun fun j => (X.symm_apply_apply (d j)).symm
  have hVsum := hv.map V V.continuous
  have hGraph : Graph G (V u) y := by
    rw [← hVsum.tsum_eq, ← hDsum.tsum_eq]
    exact rareReturn_graph_tsum hG hVsum.summable hDsum.summable hg
  have hPrice₀ : 0 ≤ 2*Real.sqrt (B*M) := by positivity
  have hClearPrice : K*P ≤ (C+2*Real.sqrt (B*M))*(Q*P) := by
    rw [mul_assoc C Q P]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hPrice₀) (mul_nonneg hQ hP)
  have hErrPrice : 2*Real.sqrt (B*M)*(Q*P) ≤ (C+2*Real.sqrt (B*M))*(Q*P) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (mul_nonneg hQ hP)
  obtain ⟨b, hb, hbN⟩ := hA
  exact ⟨y, hGraph, a, ∑' j, z j, X.apply_symm_apply _, ⟨b, hb, hbN.trans hErrPrice⟩,
    z, hZsum.hasSum, hz, fun I => (hBudget I).trans (pow_le_pow_left₀ (mul_nonneg hK hP) hClearPrice 2)⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
