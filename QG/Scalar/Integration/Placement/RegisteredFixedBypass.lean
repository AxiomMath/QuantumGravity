import QG.Scalar.Integration.Placement.RegisteredFixedDilated
import QG.Scalar.Integration.Placement.RegisteredFixedExtraction
import QG.Scalar.Integration.Calibration.RegisteredCalibrationVacancies

/-! Volume V · Moments. Take the inverse binding head on the incident vector itself. The
three preceding factors need only fix the assigned strip. The estimate uses a single floor
on the elementary Fock space. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredHead

open ScalarModel ScalarModel.BH Boson Fields Witness QG.Approximation Recognition QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Binding (radiusCalibration)
open Scattering Scattering.ParticleCalibration Canonical.RadialDelay
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws axes m}
    {o : OperatingData completedHilbert} {C τ : ℝ} {j : ℕ}
    {R : RegisteredMovingReserve F p o j C τ}

abbrev fieldPrefix (F : FactorFamily (elementaryBoundary c)) : Unitary completedHilbert completedHilbert :=
  (F.placement.map.trans F.regular.map).trans F.particle.map

theorem direct (D : R.BindingData) (h : OnStrips (base c) j (fieldPrefix F)) (v : completedHilbert.E) :
    D.marker.fixed (F.binding.map.symm ((fieldPrefix F).symm v)) =
      D.marker.fixed (F.binding.map.symm v) := by
  have hs : OnStrips (finalCut F p o) j (fieldPrefix F) := h
  have hb : F.binding.map = QG.Scalar.Binding.BindingChainAssembly.unitary D.chains := D.installed
  change R.inputs.fixed (F.binding.map.symm ((fieldPrefix F).symm v)) =
    R.inputs.fixed (F.binding.map.symm v)
  rw [hb]
  exact extract D.chains hs v

/-- Take K and j before choosing a binding, opening, fit, or scale L.
The price is on the original scaled input at the stated exponent. -/
theorem protected_floor (c : Constants) :
    ∃ K > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ} {F : FactorFamily (elementaryBoundary c)}
      {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert} {C τ : ℝ}
      {R : RegisteredMovingReserve F p o j C τ} (D : R.BindingData),
      OnStrips (base c) j (fieldPrefix F) → Chronological D K := by
  obtain ⟨K, hK, hf⟩ := eventually_floor c
  refine ⟨K, hK, hf.mono ?_⟩
  intro j hj axes m F p o C τ R D hs L hL v y hy u a head rest
  have hscale : (completedSectors.fock c.hbar).energy.graphBound (23/15) u ‖y‖ := by
    simpa only [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] using
      sharpReturn_scaling_power c completedSectors (zero_lt_one.trans_le hL)
        (by norm_num : (0:ℝ) ≤ 23/15) hy
  obtain ⟨z, hz, hb⟩ := hscale
  refine ⟨split D u, ?_⟩
  have hh : head = D.marker.fixed (F.binding.map.symm u) := direct D hs u
  rw [hh]
  exact (hj D hz).mono (mul_le_mul_of_nonneg_left hb hK.le)

theorem calibrated_strips {W : Windows} {a σ : ℝ} {first : ℕ} {T : Table c}
    (P : Calibration c W a σ first T) {V Z : Unitary completedHilbert completedHilbert}
    (hV : OnStrips (base c) j V) (hZ : OnStrips (base c) j Z) :
    OnStrips (base c) j ((V.trans Z).trans P.particle.map) := by
  apply (hV.trans hZ).trans
  exact fun _ _ _ _ hv => (particle_vacancy P hv).1

end QG.Scalar.Integration.RegisteredHead
