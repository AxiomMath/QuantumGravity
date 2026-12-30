import QG.Scalar.BlackHoles.Records.OpticalTransport.PositivePulse

/-! Exact positive controls on the complete occupied product columns. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

/-- A gate on the entire occupied product realizes the required applied
comparison on every coherent sum, with an arbitrary nonnegative tolerance. -/
theorem positivePulse_jointColumn_applied (U : Unitary E.kit.H E.kit.H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ)
    {target : JointColumn H P → E.kit.H.E}
    (hU : ∀ u, U u.vector = target u) :
    JointColumn.applied H P (positivePulse U hab φ hφ) target δ := by
  intro q _ N u α
  dsimp only
  rw [positivePulse_applied]
  change ‖U (∑ j, α j • (u j).vector) - ∑ j, α j • target (u j)‖ ≤ _
  simp only [map_sum, map_smul, hU, sub_self, norm_zero]
  positivity

/-- For an exact gate with identity on the complement, the reference
logarithm and the installed control are literally the same branch. -/
def positivePulse_logTracks (U : Unitary E.kit.H E.kit.H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ)
    {target : JointColumn H P → E.kit.H.E}
    (hU : ∀ u, U u.vector = target u)
    (hperp : ∀ v, (∀ u : JointColumn H P, ⟪u.vector, v⟫_ℂ = 0) → U v = v) :
    LogTracks H P (positivePulse U hab φ hφ) target δ where
  log := positiveUnitaryLog U
  branch := positiveUnitaryLog_branch U
  exponential := by
    intro u
    rw [positiveUnitaryLog_applied]
    exact hU u
  outside := fun v hv => positiveUnitaryLog_fixed U v (hperp v hv)
  fixed := fun u hu => positiveUnitaryLog_fixed U u.vector ((hU u).trans hu)
  applied := by
    intro q _ N u α
    change ‖logValue (positiveUnitaryLog U) _ - logValue (positiveUnitaryLog U) _‖ ≤ _
    rw [sub_self, norm_zero]
    exact mul_nonneg hδ (norm_nonneg _)

/-- Choosing a gate for each sampled word preserves all envelope data. -/
theorem positivePulse_sameEnvelope (U V : Unitary E.kit.H E.kit.H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) :
    sameEnvelope (positivePulse U hab φ hφ) (positivePulse V hab φ hφ) :=
  ⟨rfl, rfl, rfl⟩

end QG.Scalar.Records
