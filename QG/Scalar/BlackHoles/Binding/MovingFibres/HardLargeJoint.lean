import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeCarrier
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpFixedRows
import QG.Scalar.Integration.Emission.HardPriceForm
import QG.Scalar.Fields.Occupation.FockSector

/-! The high branch of the literal joint ordinary spectral event. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView QG.Canonical.BodyPlacement
open QG.Scalar.Integration QG.Boson QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Binding.HardLarge

variable {c : Constants} {x : Realized c} {b : Radius}

/-- A fixed positive width excludes the exact joint event for all smaller
widths on the ordered high emission tuple, and for every permutation. -/
theorem eventually_inserted_high_not_mem (p : Body.Calibration b) {ε K B : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    ∃ δ₀ > (0 : ℝ), δ₀ < 1 ∧ ∀ᶠ m : ℝ in atTop, ∀ δ ≤ δ₀,
      ∀ {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
        {A : Chart s μ shape} {odd : Bool} {a : Row} {n : ℕ} {k : Shell n}
        {σ : Spins n} {e M τ C : ℝ},
        a ∈ A.domain odd → a.energy ≤ B * r s.1 →
        threshold s < M → C ≤ K * r s.1 ^ (1 / 10 : ℝ) → τ ≤ 1 / 2048 →
        EmissionRest.High c p s e M τ C k σ →
        ∀ π : Equiv.Perm (Fin (16 + scalarCount odd + n)),
          insertMomenta c odd (A.momenta a) k ∘ π ∉
            hardShellEvent c p m ε δ (16 + scalarCount odd + n) := by
  obtain ⟨δ₀, hδ₀, hδ₀', h⟩ := eventually_inserted_high_joint_empty (c := c) p hε hK hB
  refine ⟨δ₀, hδ₀, hδ₀', ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), h] with m hm hcut
  intro δ hδ s μ shape A odd a n k σ e M τ C ha hA hs hC hτ hHigh π he
  let w := insertMomenta c odd (A.momenta a) k
  have hBand : Body.bandSum c (w ∘ π) (Ioi (m ^ (1 / 4 : ℝ))) =
      Body.bandSum c w (Ioi (m ^ (1 / 4 : ℝ))) := by
    unfold Body.bandSum
    exact Equiv.sum_comp π (fun i =>
      if frequency c (w i) ∈ Ioi (m ^ (1 / 4 : ℝ)) then frequency c (w i) else 0)
  have hEnergy : Body.energy c (w ∘ π) = Body.energy c w :=
    Equiv.sum_comp π (fun i => frequency c (w i))
  have hwin : |Body.bandSum c (w ∘ π) (Ioi (m ^ (1 / 4 : ℝ))) - m| ≤ m * δ := he.1
  rw [hBand] at hwin
  have hNo := hcut ha hA hs hC hτ hHigh (hwin.trans (mul_le_mul_of_nonneg_left hδ hm))
  have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hKinetic : (1 + ε) * (Body.kappa p true) ^ (-8 / 3 : ℝ) * m ^ (5 / 3 : ℝ) <
      Body.energy c (w ∘ π) := by
    rw [← fixed_energy_over_mass c, lt_div_iff₀ hc]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he.2
  exact (not_lt_of_ge hNo) (hKinetic.trans_le hEnergy.le)

/-- An almost-everywhere shell exclusion annihilates the actual canonical
joint projection. -/
theorem supported_hardJoint_zero (p : Body.Calibration b) {m ε δ : ℝ} {v : x.H.E}
    (hv : Supported x v (fun n k _ => k ∉ hardShellEvent c p m ε δ n)) :
    hardJointProjection x p m ε δ v = 0 := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro n
  filter_upwards [hardJointProjection_wave x p m ε δ n v, hv n,
    QG.Scalar.Fields.wave_zero S n] with k hp hV h0
  change x.F.wave n (hardJointProjection x p m ε δ v) k = x.F.wave n 0 k
  change x.F.wave n 0 k = 0 at h0
  rw [hp, h0]
  by_cases h : k ∈ hardShellEvent c p m ε δ n
  · rw [ite_eq_left h]
    funext σ
    exact not_not.mp (fun hne => hV σ hne h)
  · exact ite_eq_right h

end QG.Scalar.Binding.HardLarge
