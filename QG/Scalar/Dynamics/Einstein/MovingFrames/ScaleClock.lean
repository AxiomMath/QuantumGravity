import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockColumn

/-! Signed comparison with the free particle clock in `sp:II:dy:medium`. The centre at the
reversed entrance is the free flight of the forward centre, at the same physical stage. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral Canonical Scattering QG.Scalar.Dynamics.Radiation
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private softEnergy_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}
    {s : ResponseScale} {p : ℕ → Amp} {M : ℕ → ℝ} {stage : ℝ → ℕ} {ε δ : ℝ}

theorem ResponseSoftPoint.mono (h : ResponseSoftPoint c stage ε M s p) (hεδ : ε ≤ δ) :
    ResponseSoftPoint c stage δ M s p :=
  Filter.Eventually.mono h fun _ a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.trans hεδ⟩

theorem ResponseSoftPoint.flight (h : ResponseSoftPoint c stage ε M s p) (T : ℝ) :
    ResponseSoftPoint c stage ε M s (fun n => freeFlight T (p n)) := by
  filter_upwards [h] with n hn
  have hX (m : ℕ) : xNorm m (freeFlight T (p n)) = xNorm m (p n) := by
    simp only [xNorm,xWeight,softEnergy_weight_flight,normAmp_flight]
  have ha : toAmp c (freeFlight T (p n)) = freeFlight T (toAmp c (p n)) :=
    softEnergy_weight_flight T _ _
  exact ⟨fun m => freeFlight_X T (hn.1 m),fun m => (hX m).trans_le (hn.2.1 m),
    ha.symm ▸ freeFlight_valid T hn.2.2.1,by rw [hX]; exact hn.2.2.2⟩

def ResponseSoftClockAt (f : Factors x) (S : Sectors x.H) (stage : ℝ → ℕ) (ε : ℝ) : Prop :=
  ∀ (s : ResponseScale) (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
    ∀ (p : ℕ → Amp), ResponseSoftPoint c stage ε M s p → ∀ T : ℝ,
      ScaleTransport x.F.energy s (fun n => responseParticleStep f S (s.L n) T (p n))
        (fun _ => responseFree x T)

def ResponseSoftClock (f : Factors x) (S : Sectors x.H) (stage : ℝ → ℕ) : Prop :=
  ∃ ε > (0 : ℝ), ResponseSoftClockAt f S stage ε

/-- The two signed estimates share a positive threshold independent
of the incident annulus, input column and observation date. -/
theorem response_soft_clock (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    ResponseSoftClock f S R₀.d.windows.stage := by
  have hOne := (hOrders 1).1
  rw [Nat.cast_one] at hOne
  obtain ⟨ε,hε,hNorm⟩ :=
    response_reached_clock_loss R₀ S hF hControl hLower hUpper hOne
  obtain ⟨δ,hδ,hGraph⟩ := response_reached_clock_column R₀ S hF
    (hLower (1/2) (by norm_num) (by norm_num)) hUpper hd₀ hRadial hRadialInv hOrders
  refine ⟨min ε δ, lt_min hε hδ, fun s M hM p hp T => ?_⟩
  have price (q : ℕ → Amp) (hq : ResponseSoftPoint c R₀.d.windows.stage (min ε δ) M s q)
      (D : ℝ) : ScaleClockError x.F.energy s
        (fun n => responseParticleStep f S (s.L n) D (q n)) (fun _ => responseFree x D) := by
    intro u hu
    have hFree := hu.free x D
    have hAct := hGraph s M hM q (hq.mono (min_le_right ..)) D u hu
    have hNeg := hFree.smul (a := fun _ => (-1 : ℂ)) zero_le_one
      (.of_forall fun _ => by simp)
    have hDiff := hAct.add hNeg
    simp only [neg_one_smul, ← sub_eq_add_neg] at hDiff
    exact ⟨hFree,hDiff.clock (freeOrbit x.F c.quantum).positive
      (hNorm s M hM q (hq.mono (min_le_left ..)) D u hu)⟩
  apply ScaleTransport.of_clock (price p hp T)
  simp only [responseParticleStep_symm, responseFree_symm]
  exact price _ (hp.flight T) (-T)

end QG.Scalar.Fields
