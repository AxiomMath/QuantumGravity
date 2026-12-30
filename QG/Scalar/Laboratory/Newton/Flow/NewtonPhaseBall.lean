import QG.Scalar.Fields.Newton.Spin.NewtonScaleBall
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowSupport
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelZero

/-! A fixed phase ball for the rescaled finite Hamiltonians. The
weak Hessian price holds there even off the physical mass collar. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm xNorm_le_coordinates)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

def newtonPhaseRadius (c : Constants) (a : ℝ) : ℝ :=
  Real.sqrt (c.mass*a) / 4 / (1 + Real.sqrt (Fintype.card Component))

theorem newton_phase_radius_pos (c : Constants) {a : ℝ} (ha : 0 < a) :
    0 < newtonPhaseRadius c a := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  unfold newtonPhaseRadius
  positivity

theorem newton_phase_ball (c : Constants) {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s)
    {z : E} (hz : ‖z‖ ≤ newtonPhaseRadius c a) (he : s * strongFree z ≤ 2*(c.mass*a)) :
    ‖newtonPhaseDilation (zero_lt_one.trans_le hs) z‖ ≤ 3 * Real.sqrt (c.mass*a) := by
  obtain ⟨y,hy,hyz⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z)] at hz he ⊢
  rw [strongFree_weakNorm,weakNorm_physical] at he
  rw [newtonPhaseDilation_apply]
  have hB : 0 < 1 + Real.sqrt (Fintype.card Component) := by positivity
  have hb := (le_div_iff₀ hB).mp hz
  have hY : xNorm 2 y ≤ Real.sqrt (c.mass*a)/4 := by
    refine (xNorm_le_coordinates hy).trans ?_
    change Real.sqrt (Fintype.card Component) * ‖trialStrongPoint hy‖ ≤ _
    linarith only [hb,norm_nonneg (trialStrongPoint hy)]
  exact (coordinates_norm_le_xNorm (dilatedEnergy_X_of_pos (zero_lt_one.trans_le hs) hy).1).trans
    (newton_scale_ball ha hy hY hs he s ⟨hs,le_rfl⟩)

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Off the collar the entire germ is zero. On the collar the energy
bound puts the dilated input inside the same Taylor ball for every scale. -/
theorem newton_row_on_ball {L : ℝ} (hL : 0 < L) {i k : ℕ} (hs : 1 ≤ L/scale i)
    {B C t : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : 3 * Real.sqrt (c.mass*a) ≤ t)
    (h : ∀ z : E, ‖newtonPhaseDilation (zero_lt_one.trans_le hs) z‖ ≤ t →
      NewtonKernelJets 0 z (newtonPhysicalRow d P hL i) B B C ∧
      NewtonKernelJets k z (newtonPhysicalRow d P hL i) B B B) :
    ∀ z : E, ‖z‖ ≤ newtonPhaseRadius c a →
      NewtonKernelJets 0 z (newtonPhysicalRow d P hL i) B B C ∧
      NewtonKernelJets k z (newtonPhysicalRow d P hL i) B B B := by
  intro z hz
  by_cases he : L/scale i * strongFree z ≤ 2*(c.mass*a)
  · exact h z ((newton_phase_ball c A.a_pos hs hz he).trans ht)
  have hm : 0 < c.mass*a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  have hOff := newton_row_off d P hL i (z := z)
    (fun hIn => he (hIn.2.trans (by linarith only [hm])))
  have hZero := (h 0 (by rw [map_zero,norm_zero]; exact le_trans (by positivity) ht)).2
  have h₀ := newton_kernel_zero_of_eventuallyEq (k := k) ⟨_,_,_,_,hZero⟩ hOff
  exact ⟨(h₀.lower (Nat.zero_le k)).mono hB hB hC,h₀.mono hB hB hB⟩

end QG.Scalar.Laboratory
