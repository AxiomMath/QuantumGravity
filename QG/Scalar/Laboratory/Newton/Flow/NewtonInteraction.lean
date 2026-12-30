import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientTranslation
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelChord
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowJets

/-! Uniform estimates on the interaction part of the Hamiltonian. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The uncut free term is kept separate. The two prices for the
interaction serve coercivity and higher propagation respectively. -/
structure NewtonInteraction (f : E → ℝ) (r D : ℝ) (k : ℕ) : Prop where
  pair : NewtonKernelPair f
  translate : ∀ b z, f (newtonTranslate b z) = f z
  jets : ∀ z : E, ‖z‖ ≤ r → NewtonKernelJets 0 z f D D 1 ∧ NewtonKernelJets k z f D D D

namespace NewtonInteraction

variable {f : E → ℝ} {r D : ℝ} {k : ℕ} (h : NewtonInteraction f r D k)
include h

theorem lower {m : ℕ} (hm : m ≤ k) : NewtonInteraction f r D m :=
  ⟨h.pair,h.translate,fun z hz => ⟨(h.jets z hz).1,(h.jets z hz).2.lower hm⟩⟩

theorem gradient (z : E) :
    HasFDerivAt (fun y => strongFree y + f y)
      (trialWeakPhasePair (z + newtonGradient f z)) z := by
  rw [map_add]
  exact (strongFree_hasFDerivAt z).fun_add (h.pair z)

/-- The entire chord lies in the phase ball. A common bound on the
reference speed gives one stability constant at all dates. -/
theorem chord (hk : 1 ≤ k) {p q b : E} (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r)
    {V : ℝ} (hb : ‖b‖ ≤ V) :
    NewtonEnergyChord (fun z => strongFree z + f z) p q b (D * V) := by
  have line (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖q + s • (p - q)‖ ≤ r := by
    have hx := convex_closedBall (0:E) r
      (show q ∈ Metric.closedBall (0:E) r by simpa using hq)
      (show p ∈ Metric.closedBall (0:E) r by simpa using hp)
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rw [show q + s • (p - q) = (1-s) • q + s • p by module]
    simpa using hx
  have hc : NewtonEnergyChord (fun z => strongFree z + f z) p q b (D * ‖b‖) := by
    apply newton_kernel_chord
    intro s hs
    obtain ⟨h₀,h₁⟩ := h.jets _ (line s hs)
    exact ⟨D,D,D,D,h₀,h₁.lower hk⟩
  intro s hs
  obtain ⟨hF,hH,hJ,hVar⟩ := hc s hs
  exact ⟨hF,hH,hJ,hVar.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (h.jets q hq).2.nonneg) (sq_nonneg _))⟩

end NewtonInteraction

end QG.Scalar.Laboratory
