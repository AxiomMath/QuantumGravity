import QG.Scalar.Scattering.Radial.SoftRadialImage
import QG.Scalar.Scattering.Radial.RadialTimedActiveEntry

/-! Pointwise support of the timed columns and both signed remainders.
The same argument applies at either date and for every ordered spin. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass
open private softDilation softDilation_apply softDilation_symm_apply
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

variable {a w : ℝ} {n : ℕ} {u v : Sector n}

/-- A nonzero value on the mass shell comes from one radial step
of some nonzero value of the original column. -/
def SoftRadialFrom (w : ℝ) (u v : Sector n) : Prop :=
  ∀ p, massShell p → ∀ i, v p i ≠ 0 → ∃ q j, u q j ≠ 0 ∧ SoftRadialReach w p q

theorem SoftRadialFrom.refl (hw : 0 ≤ w) (u : Sector n) : SoftRadialFrom w u u :=
  fun p hp i hi => ⟨p,i,hi,SoftRadialReach.refl hp hw⟩

theorem SoftRadialFrom.lab (hw : 0 ≤ w) (t : ℝ) (u : Sector n) :
    SoftRadialFrom w u (labTimedSector t u) :=
  fun p hp i hi => ⟨p,i,right_ne_zero_of_mul hi,SoftRadialReach.refl hp hw⟩

theorem SoftRadialFrom.timed (ϑ : Cutoff) (hw : 0 < w) (t : ℝ) (u : Sector n) :
    SoftRadialFrom w u (transform ϑ (some w) (labTimedSector t u)) := by
  intro p _ i hi
  obtain ⟨q,j,hj,_,h⟩ := softRadialSource ϑ hw hi
  exact ⟨q,j,right_ne_zero_of_mul hj,h⟩

theorem SoftRadialFrom.residual (ϑ : Cutoff) (hw : 0 < w) (t : ℝ) (z : ℂ) (u : Sector n) :
    SoftRadialFrom w u (timedActiveRadialResidual ϑ (some w) t z u) := by
  intro p hp i hi
  by_cases h : labTimedSector t u p i = 0
  · apply SoftRadialFrom.timed ϑ hw t u p hp i
    simpa only [timedActiveRadialResidual, Pi.sub_apply, Pi.smul_apply, h, smul_zero, sub_zero]
      using hi
  exact SoftRadialFrom.lab hw.le t u p hp i h

theorem SoftRadialFrom.pair {u v : Sector 2} {P : Set (Shell 2)} (ha : 0 < a)
    (h : SoftRadialFrom w (rescalePacket a u) v) (hu : ∀ p ∉ P, ∀ i, u p i = 0)
    {p : Shell 2} (hp : massShell p) {i : Spins 2} (hi : v p i ≠ 0) :
    ∃ x ∈ P, ∃ s, |s| ≤ w ∧ p = a • softRadialPair s x := by
  obtain ⟨q,j,hj,hq⟩ := h _ hp _ hi
  have hx : a⁻¹ • q ∈ P := by
    by_contra hx
    exact hj (by rw [rescalePacket,hu _ hx j,mul_zero])
  have hq' : SoftRadialReach w p (a • (a⁻¹ • q)) := by rwa [smul_inv_smul₀ ha.ne']
  exact ⟨_,hx,hq'.pair ha⟩

theorem SoftRadialFrom.triple {u v : Sector 3} {Q : Set (Shell 3)} (ha : 0 < a)
    (h : SoftRadialFrom w (softPacket a u) v) (hu : ∀ q ∉ Q, ∀ j, u q j = 0)
    {q : Shell 3} (hq : massShell q) {j : Spins 3} (hj : v q j ≠ 0) :
    ∃ k ∈ Q, ∃ s, |s| ≤ w ∧ let z := softRadialImage a s k
      q = ![a • z 0,a • z 1,a^6 • z 2] := by
  obtain ⟨b,i,hi,hb⟩ := h _ hq _ hj
  let k := (softDilation ha).symm b
  have hk : k ∈ Q := by
    by_contra hk
    apply hi
    rw [softPacket,← softDilation_symm_apply ha b,hu _ hk i,mul_zero]
  have hb' : SoftRadialReach w q ![a • k 0,a • k 1,a^6 • k 2] := by
    rwa [← softDilation_apply ha,show softDilation ha k = b from (softDilation ha).apply_symm_apply _]
  exact ⟨_,hk,hb'.triple ha⟩

end QG.Scalar.Scattering
