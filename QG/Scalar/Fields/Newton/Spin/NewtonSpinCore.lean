import QG.Boson.GraphCore
import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Newton.Spin.NewtonCountWindow
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

/-! Extension from bounded exponential columns and removal of the count windows on the physical cut. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral

set_option autoImplicit false

private theorem joint_annular_le {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    S.annularSpan h ≤ movingEnergyCore (S.jointEnergy h 1) :=
  fun _ hv => (Submodule.mem_iInf _).mpr fun m =>
    (S.joint_power_core hh zero_le_one (Nat.cast_nonneg m)).1 hv

/-- The bounded exponential columns belong to every shifted integer joint-energy domain. -/
theorem newton_spin_bounded_mem {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (z : Label) (hz : BoundedLabel h z) :
    S.expVec (amplitude h z) ∈ movingEnergyCore (S.jointEnergy h 1) :=
  joint_annular_le S hh (Submodule.subset_span ⟨z, hz, rfl⟩)

/-- A linear map bounded at one shifted joint-energy order vanishes on
the common domain if it vanishes on the bounded exponential columns. -/
theorem newton_spin_core {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    let J := S.jointEnergy h 1
    ∀ (T : movingEnergyCore J →ₗ[ℂ] H.E) (n : ℕ) (C : ℝ),
      (∀ v, ‖T v‖ ≤ C * ‖movingCorePower J n v‖) →
      (∀ (z : Label), BoundedLabel h z →
        ∀ v : movingEnergyCore J, v.val = S.expVec (amplitude h z) → T v = 0) →
      ∀ v, T v = 0 := by
  intro J T n C hBound hZero v
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  have hAnn : S.annularSpan h ≤ T.ker.map (movingEnergyCore J).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    let w : movingEnergyCore J := ⟨_, newton_spin_bounded_mem S hh z hz⟩
    exact ⟨w, LinearMap.mem_ker.mpr (hZero z hz w rfl), rfl⟩
  apply norm_eq_zero.mp
  by_contra hv
  have hv₀ : 0 < ‖T v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  let ε := ‖T v‖ / (D + 1)
  have hε : 0 < ε := div_pos hv₀ (by linarith)
  let va : (J.power n).domain := ⟨v.val, (movingCorePower_graph J n v).choose⟩
  obtain ⟨a, ha, hApprox⟩ := (S.joint_power_core hh zero_le_one (Nat.cast_nonneg n)).2 va ε hε
  obtain ⟨w, hw, hwa⟩ := Submodule.mem_map.mp (hAnn ha)
  have hwa' : w.val = (a : H.E) := hwa
  have haEq : (J.power n) a = movingCorePower J n w :=
    graphUnique ⟨a.property, rfl⟩ (hwa' ▸ movingCorePower_graph J n w)
  have hvEq : (J.power n) va = movingCorePower J n v := rfl
  rw [hvEq, haEq] at hApprox
  have hdist : ‖movingCorePower J n v - movingCorePower J n w‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hApprox)
  have hLe : ‖T v‖ ≤ D * ε := by
    have h := hBound (v - w)
    rw [map_sub, LinearMap.mem_ker.mp hw, sub_zero, map_sub] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdist.le hD))
  have hLt : D * ε < ‖T v‖ := by
    dsimp only [ε]
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < D + 1)]
    nlinarith
  exact (not_lt_of_ge hLe) hLt

/-- The physical energy cut absorbs the count windows on the two sides
of a dilated operator, and absorbs a single window on a dilated column. -/
theorem newton_spin_remove_windows {c : Constants} (x : Realized c) (j : ℕ) (a : ℝ)
    {r : ℝ} (hr : 0 < r) (T : Op x.H) :
    let W := newtonCountWindow x.F (trialPhysicalAnnulus_measurable c j 1) j a r 0
    let P := x.F.energy.P (Iic (c.mass * (4*a*r)))
    (P * carry (x.F.scaling r) (W * T * W) * P = P * carry (x.F.scaling r) T * P) ∧
      ∀ u, P (x.F.scaling r (W u)) = P (x.F.scaling r u) := by
  intro W P
  let S := x.F.scaling r
  let Q := x.F.energy.P (Iic (c.mass * (4*a*r^2)))
  have hW : W = trialAnnularCountWindow x.F (trialPhysicalAnnulus_measurable c j 1)
      (trialAnnularEnergyWindow j a) r := by
    simp only [W, newtonCountWindow, Nat.cast_zero, zero_div, add_zero]
  have hWQ : W * Q = Q := by
    rw [hW]
    exact trialStageAnnularEnergyWindow_energyCut x j (a := a) hr
  have hQW : Q * W = Q := by
    rw [hW]
    exact trialStageAnnularEnergyCut_energyWindow x j (a := a) hr
  have hScale (u : x.H.E) : Q (S.symm u) = S.symm (P u) := by
    dsimp only [Q, S, P]
    rw [show c.mass * (4*a*r^2) = r * (c.mass * (4*a*r)) by ring]
    exact trialFockScaling_energy x hr _ u
  have hReverse (u : x.H.E) : P (S u) = S (Q u) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply] using
      (congrArg (fun v => S v) (hScale (S u))).symm
  have hLeft (u : x.H.E) : P (S (W u)) = P (S u) := by
    rw [hReverse, hReverse]
    exact congrArg (fun v => S v) (DFunLike.congr_fun hQW u)
  refine ⟨?_, hLeft⟩
  ext u : 1
  simp only [mul_apply_eq_comp, carryApply]
  change P (S (W (T (W (S.symm (P u)))))) = P (S (T (S.symm (P u))))
  rw [hLeft, ← hScale u]
  have hFix : W (Q (S.symm u)) = Q (S.symm u) := DFunLike.congr_fun hWQ _
  rw [hFix]

end QG.Scalar.Fields
