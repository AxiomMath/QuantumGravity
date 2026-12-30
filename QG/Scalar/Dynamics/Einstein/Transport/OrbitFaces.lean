import QG.Scalar.Dynamics.Einstein.Transport.OrbitUnwind
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSuccessor
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDirections
import QG.Scalar.Dynamics.Einstein.Transport.OrbitExitFit

/-! The two regular changes retain the same physical shear
as the adjoint comparison. Store the amplitudes at each end of
the signed particle flight. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}

structure OrbitStart (f : Factors X) (A : Shear c) (S : Sectors X.H)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (a q : ℕ → Amp) (R : ℕ → Tangent) : Prop where
  input : BroadEntry c L (fun _ => 1) (fun n => toAmp c (a n))
  entry : BroadEntry c L (fun _ => 1) q
  fit : OrbitFit c L (fun n => toEnergy c (q n))
    (fun n => toEnergy c (scaleKickCentre A (L n) (toAmp c (a n))))
  limit : RotationLimit R
  cut : RegularCut f A S hl a (fun n => toEnergy c (q n)) R

/-- The inverse rotation runs from p to x before the shear is removed. -/
structure OrbitReturn (f : Factors X) (A : Shear c) (S : Sectors X.H)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (p x : ℕ → Amp) (V : ℕ → Tangent) : Prop where
  input : BroadEntry c L (fun _ => 1) p
  entry : BroadEntry c L (fun _ => 1) x
  fit : OrbitFit c L (fun n => toEnergy c (x n)) (fun n => toEnergy c (p n))
  limit : RotationLimit V
  cut : RegularCut f A S hl (fun n => toEnergy c (responseUndo A (L n) (x n)))
    (fun n => toEnergy c (p n)) V

theorem OrbitStart.subseq (start : OrbitStart f A S hl a q R) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OrbitStart f A S (L := L ∘ φ) (fun n => hl (φ n)) (a ∘ φ) (q ∘ φ) (R ∘ φ) :=
  ⟨start.input.subseq hφ.tendsto_atTop,start.entry.subseq hφ.tendsto_atTop,
    start.fit.subseq hφ,start.limit.subseq hφ,start.cut.subseq hφ⟩

/-- Undoing the incident shift at a vanishing particle point recovers
the vanishing physical restart in all orders. -/
theorem OrbitStart.zero (start : OrbitStart f A S hl a q R)
    (W₀ : Windows) (hL : Tendsto L atTop atTop)
    (hq : Tendsto (fun n => xNorm 2 (toEnergy c (q n))) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (a n)) atTop (𝓝 0) := by
  let k (n : ℕ) := scaleKickCentre A (L n) (toAmp c (a n))
  have hk : BroadEntry c L (fun _ => 1) k := orbit_bounded_shear A hL hl start.input
  have hZero := (start.fit.zero_iff (orbit_entry_labels W₀ hL hk).1.smooth 2).mp hq
  have hUndo := orbit_undo_zero A hL hl hk hZero
  have ha : Tendsto (fun n => normAmp (toEnergy c (toAmp c (a n)))) atTop (𝓝 0) := by
    refine hUndo.congr fun n => ?_
    dsimp only [k]
    rw [orbit_undo_kick A (hl n) (start.input.input.valid n)]
  exact fun m => (orbit_entry_all_zero W₀ hL start.input ha m).congr fun n =>
    xNorm_eq_of_ae _ (toEnergy_toAmp c _)

theorem OrbitReturn.zero (finish : OrbitReturn f A S hl p x V)
    (W₀ : Windows) (hL : Tendsto L atTop atTop)
    (hp : Tendsto (fun n => normAmp (toEnergy c (p n))) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (toEnergy c (responseUndo A (L n) (x n)))) atTop (𝓝 0) := by
  have hp₂ := orbit_entry_all_zero W₀ hL finish.input hp 2
  have hx := (finish.fit.zero_iff (orbit_entry_labels W₀ hL finish.input).1.smooth 2).mpr hp₂
  exact orbit_entry_all_zero W₀ hL (orbit_bounded_undo A hL hl finish.entry)
    (orbit_undo_zero A hL hl finish.entry hx)

end QG.Scalar.Dynamics.Einstein
