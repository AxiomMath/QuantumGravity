import QG.Scalar.Fields.Transfers.MovingHardSpectatorShift
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairSpin

/-! Free dispersion of the original hard pair after a fixed spectator transfer. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellFrame Canonical.LogMass
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

variable {n l : ℕ}

def hardSpectatorActiveOffset (n : ℕ) (q : Shell l) : Space3 :=
  -((n+2 : ℕ) : ℝ)⁻¹ • ∑ j, q j

def hardSpectatorFrozenEnergy (q s : Shell l) (p : Shell n) : ℝ :=
  (∑ i, ‖p i + hardSpectatorActiveOffset n q‖) + ∑ j, ‖s j + q j‖

/-- The incoming physical free energy after the simultaneous hard
spectator transfer. The two unfrozen hard legs retain opposite
relative-coordinate signs and both enter with positive energy. -/
theorem hardSpectatorShift_cartesian_energy (c : Constants) (P k : Space3)
    (q s : Shell l) (p : Shell n) (d : Spins ((n+2)+l)) :
    (freeTotal c.hbar (hardSpectatorShift (n+1) q
      (Fin.append (atSpatial c P (Fin.snoc p k)) s,d)).1).1 =
    c.hbar * (hardSpectatorFrozenEnergy q s p +
      splitPairEnergy false false (hardSpectatorActiveOffset n q)
        (trialPairTotal c P p + hardSpectatorActiveOffset n q) k) := by
  simp only [freeTotal_time, ← Finset.mul_sum, hardSpectatorShift, Pi.add_apply,
    hardSpectatorDisplacement]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, atSpatial_eq_snoc]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h : c.hbar⁻¹ • P - (∑ i : Fin (n+1), (Fin.snoc p k) i) +
      hardSpectatorActiveOffset n q = trialPairTotal c P p + hardSpectatorActiveOffset n q - k := by
    rw [trialPairTotal, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    abel
  change c.hbar * (((∑ i, ‖p i + hardSpectatorActiveOffset n q‖) +
    ‖k + hardSpectatorActiveOffset n q‖ +
    ‖c.hbar⁻¹ • P - (∑ i : Fin (n+1), (Fin.snoc p k) i) +
      hardSpectatorActiveOffset n q‖) + ∑ j, ‖s j + q j‖) = _
  rw [h]
  simp only [hardSpectatorFrozenEnergy, splitPairEnergy, Bool.false_eq_true, ite_false, one_mul]
  ring

section MeasuredRows

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {s : S → Shell l} (hs : Measurable s) (q : Shell l)
variable {m : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private theorem hardSpectatorSecondOffset_measurable (q : Shell l) :
    Measurable (fun z : (S × Space3) × Shell n =>
      trialPairTotal c z.1.2 z.2 + hardSpectatorActiveOffset n q) :=
  ((trialPairTotal_measurable c n).comp (measurable_fst.snd.prodMk measurable_snd)).add_const _

private theorem hardSpectatorFrozenEnergy_measurable (hs : Measurable s) (q : Shell l) :
    Measurable (fun z : (S × Space3) × Shell n => hardSpectatorFrozenEnergy q (s z.1.1) z.2) :=
  (Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp measurable_snd).add_const _).norm).add
    (Finset.measurable_sum _ fun j _ =>
      (((measurable_pi_apply j).comp (hs.comp measurable_fst.fst)).add_const _).norm)

/-- The exact shifted free phase on the active hard-spin carrier for one
fixed vector of spectator transfers. -/
def hardSpectatorFreePhase (t : ℝ) : TrialActiveSpinL2 τ (n+2) →L[ℂ] TrialActiveSpinL2 τ (n+2) :=
  splitPairActiveSpinPhase c τ false false
    (measurable_const (a := hardSpectatorActiveOffset n q))
    (hardSpectatorSecondOffset_measurable (S := S) c q)
    (hardSpectatorFrozenEnergy_measurable hs q) t

/-- Fixed spectator Fourier transfers preserve both free ends of every
bounded compact-support Cartesian row on the original active measure.
The offsets are the actual opposite shifts shared by all active legs. -/
theorem hardSpectator_shiftedRow_decay (ϑ : Cutoff) (u : TrialActiveSpinL2 τ (n+2)) :
    Tendsto (fun t => spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
      (hardSpectatorFreePhase c τ hs q t u)) (cocompact ℝ) (𝓝 0) :=
  spatialTrialActiveSpinRow_splitPair_tendsto c τ hE hR hmK hC hK false false
    measurable_const (hardSpectatorSecondOffset_measurable (S := S) c q)
    (hardSpectatorFrozenEnergy_measurable hs q) ϑ
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ hn => (hn rfl).elim) u

end MeasuredRows

end QG.Scalar.Fields
