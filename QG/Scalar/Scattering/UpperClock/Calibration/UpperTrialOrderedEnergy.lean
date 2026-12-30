import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

/-! The words in `sp:II:actual-trial`, use three cubic inputs in Planck coordinates and
return one physical energy. The conversion of the biased saturation precedes the nonlinear
slack test. -/

noncomputable section

open Set Filter
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.CellRegion Canonical.CellFrame Fields

theorem trialOrdered_energy_factor (c : Constants) :
    c.mass * (c.mass⁻¹ ^ 3) = c.mass⁻¹ ^ 2 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  field_simp

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (q r h a : ℝ)

/-- All three inputs have physical cubic units. This is applied after
biasing the saturated mass and before forming the signed two-copy sum. -/
def trialOrderedEnergyCopy (p : ℝ[X]) (bias gamma beta : ℝ) (M E₀ Eν : Op x.H) : Op x.H :=
  c.mass • trialOrderedPhysicalCopy x F j q r h a p bias gamma beta
    (c.mass⁻¹ ^ 3 • M) (c.mass⁻¹ ^ 3 • E₀) (c.mass⁻¹ ^ 3 • Eν)

/-- Equivalent physical form, including the modified gate. No commutation
of the measured operators with the Wick inputs is used. -/
theorem trialOrderedEnergyCopy_eq (p : ℝ[X]) (bias gamma beta : ℝ) (M E₀ Eν : Op x.H) :
    trialOrderedEnergyCopy x F j q r h a p bias gamma beta M E₀ Eν =
      c.mass⁻¹ ^ 2 • movingOrderedWait_softCopy bias gamma beta M
        (trialOrderedPhysicalGate x F j q r h a p (c.mass⁻¹ ^ 3 • M))
        (trialOrderedRead x F j q r h (trialOrderedSubtractionSymbol a) 1) E₀ Eν := by
  let W := trialOrderedPhysicalGate x F j q r h a p (c.mass⁻¹ ^ 3 • M)
  let A := trialOrderedRead x F j q r h (trialOrderedSubtractionSymbol a) 1
  have hlinear (u : ℝ) :
      movingOrderedWait_softCopy bias gamma beta (u • M) W A (u • E₀) (u • Eν) =
        u • movingOrderedWait_softCopy bias gamma beta M W A E₀ Eν := by
    simp only [movingOrderedWait_softCopy, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc,
      smul_comm gamma u, smul_comm bias u, smul_comm beta u]
    rw [← smul_sub u (bias • M), ← smul_sub u (bias • M - beta • E₀),
      mul_smul_comm, smul_mul_assoc]
  exact (congrArg (c.mass • ·) (hlinear (c.mass⁻¹ ^ 3))).trans
    ((smul_smul _ _ _).trans (by rw [trialOrdered_energy_factor]))

private theorem decays_scaled (t : ℝ) {T : Op x.H} (hT : decaysOnFree x T) :
    decaysOnFree x (t • T) := by
  intro out v
  simpa only [smul_apply, smul_zero] using
    tendsto_const_nhds.smul (hT out v) (c := t)

/-- The slack interval is measured in cubic Planck units. The norm on
the right is priced in raw physical units before division by m². -/
theorem trialOrderedEnergyCopy_spec (ha : 0 < a) (hr : 0 < r)
    (p : ℝ[X]) (bias gamma beta : ℝ) {M E₀ Eν : Op x.H}
    (hM : IsSelfAdjoint M) (hE₀ : IsSelfAdjoint E₀) (hEν : IsSelfAdjoint Eν)
    (hMfree : decaysOnFree x M) (hE₀free : decaysOnFree x E₀) (hEνfree : decaysOnFree x Eν)
    {B D : ℝ} (hD : ‖M‖ ≤ D) (hB : c.mass⁻¹ ^ 3 * D + trialOrderedLengthBound h a ≤ B)
    (hp : ∀ t ∈ Icc (-B) B, p.eval t ∈ Icc (0 : ℝ) 1) :
    let T := trialOrderedEnergyCopy x F j q r h a p bias gamma beta M E₀ Eν
    IsSelfAdjoint T ∧
      ‖T‖ ≤ c.mass⁻¹ ^ 2 * ((1+|bias| + |gamma|) * D + |beta| * ‖E₀‖ + ‖Eν‖) ∧
      decaysOnFree x T := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let u := c.mass⁻¹ ^ 3
  have hu : 0 ≤ u := by unfold u; positivity
  have hM' : ‖u • M‖ ≤ u * D := by
    rw [norm_smul, Real.norm_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hD hu
  have h := trialOrderedPhysicalCopy_spec x F j q r h a ha hr p bias gamma beta
    ((IsSelfAdjoint.all u).smul hM) ((IsSelfAdjoint.all u).smul hE₀)
    ((IsSelfAdjoint.all u).smul hEν) (decays_scaled x u hMfree)
    (decays_scaled x u hE₀free) (decays_scaled x u hEνfree)
    ((add_le_add hM' le_rfl).trans hB) hp
  refine ⟨(IsSelfAdjoint.all c.mass).smul h.1, ?_, decays_scaled x c.mass h.2.2⟩
  dsimp only [trialOrderedEnergyCopy]
  rw [norm_smul, Real.norm_of_nonneg hm.le, ← trialOrdered_energy_factor, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  refine h.2.1.trans ?_
  rw [norm_smul u E₀, norm_smul u Eν, Real.norm_of_nonneg hu]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM' (by positivity))
    le_rfl) le_rfl).trans_eq ?_
  unfold u
  ring

theorem trialOrderedEnergyCopy_charge (ha : 0 < a) (hr : 0 < r)
    (p : ℝ[X]) (bias gamma beta : ℝ) {M E₀ Eν : Op x.H} (hM : IsSelfAdjoint M)
    {V : Set Space3} (hV : MeasurableSet V)
    (hM' : Commute M (x.F.charge.P (Prod.snd ⁻¹' V)))
    (hE₀ : Commute E₀ (x.F.charge.P (Prod.snd ⁻¹' V)))
    (hEν : Commute Eν (x.F.charge.P (Prod.snd ⁻¹' V))) :
    Commute (trialOrderedEnergyCopy x F j q r h a p bias gamma beta M E₀ Eν)
      (x.F.charge.P (Prod.snd ⁻¹' V)) :=
  (trialOrderedPhysicalCopy_charge x F j q r h a ha hr p bias gamma beta
    ((IsSelfAdjoint.all (c.mass⁻¹ ^ 3)).smul hM) hV (hM'.smul_left _)
    (hE₀.smul_left _) (hEν.smul_left _)).smul_left c.mass

theorem trialOrderedEnergyCopy_transfer (ha : 0 < a) (hr : 0 < r)
    (p : ℝ[X]) (bias gamma beta : ℝ) {M E₀ Eν : Op x.H} {m e : ℝ}
    (hm : 0 ≤ m) (hM : TrialTransferUp x.F.energy M m)
    (hE₀ : TrialTransferUp x.F.energy E₀ e) (hEν : TrialTransferUp x.F.energy Eν e) :
    TrialTransferUp x.F.energy (trialOrderedEnergyCopy x F j q r h a p bias gamma beta M E₀ Eν)
      (2*((p.natDegree : ℝ)*m) + max m e) :=
  (trialOrderedPhysicalCopy_transfer x F j q r h a ha hr p bias gamma beta hm
    (hM.smulReal _) (hE₀.smulReal _) (hEν.smulReal _)).smulReal c.mass

end QG.Scalar.Scattering
