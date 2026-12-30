import QG.Scalar.Dynamics.Einstein.Response.ResponseGapPrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePrimitive
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! Duality gives a common X₀ bound on the flight difference of
the retained rotation across all scales. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm normAmp_le_of_annular_im_bound)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub pair_sub_left x_sub xNorm_zero_eq_normAmp)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {N j₀ : ℕ} {W : Canonical.RadialDelay.Windows}
    {w : SplittingWindows N c}

private theorem response_rotation_band (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {l : ℝ} (hl : 1 ≤ l) :
    ∃ I, ∀ {u : Amp}, Amplitude u → broadFreeRotation C w l u = broadJetVelocity C w I l u := by
  obtain ⟨I,hI,_⟩ := broad_jet_partition C w hl zero_amplitude
  refine ⟨I,?_⟩
  intro u hu
  obtain ⟨J,hJ,h⟩ := broad_jet_partition C w hl hu
  have he : J = I := Finset.ext fun i => (hJ i).trans (hI i).symm
  subst J
  rw [broad_jet_velocity_eq C w I hl hu]
  exact h

theorem response_rotation_bound (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (T : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {f g : Amp}, Amplitude f → Amplitude g →
      Amplitude (weightAmp (labelWeight 4) f) → Amplitude (weightAmp (labelWeight 4) g) →
      let B := broadFreeRotation C w l
      let F (u : Amp) := toEnergy c (freeFlight T (B u) - B (freeFlight T u))
      let M (u : Amp) := normAmp (weightAmp (labelWeight 4) u)
      X 0 (F f) ∧ ‖coordinates 0 (F f) - coordinates 0 (F g)‖ ≤ K * (M f + M g) * M (f-g) := by
  obtain ⟨K,hK,hPrice⟩ := response_gap_price C hw T
  refine ⟨K,hK,?_⟩
  intro l hl f g hf hg hf₄ hg₄ B F M
  obtain ⟨I,hI⟩ := response_rotation_band C w hl
  have hB {u : Amp} (hu : Amplitude u) : Amplitude (B u) ∧
      Amplitude (weightAmp (labelWeight 1) (B u)) := by
    have h := middle_support C w I hl hu
    unfold B
    rw [hI hu, broad_jet_velocity_eq C w I hl hu, weightAmp_real_smul]
    exact ⟨line_valid h.1 _,line_valid (h.2.1 1) _⟩
  have hX {u : Amp} (hu : Amplitude u) : X 0 (F u) := by
    have ha := hB hu
    have hb := hB (freeFlight_valid T hu)
    have hv := amplitude_sub (freeFlight_valid T ha.1) hb.1
    refine (QG.Scalar.Laboratory.newton_energy_label c 0 hv ?_).1
    rw [weightAmp_sub,softBall_weight_flight]
    exact amplitude_sub (freeFlight_valid T ha.2) hb.2
  have hY := x_sub (hX hf) (hX hg)
  have hM (u : Amp) : 0 ≤ M u := Real.sqrt_nonneg _
  refine ⟨hX hf,?_⟩
  rw [← coordinates_sub (hX hf) (hX hg)]
  refine (coordinates_norm_le_xNorm hY).trans ?_
  rw [xNorm_zero_eq_normAmp]
  refine normAmp_le_of_annular_im_bound (X_zero_iff.mp hY)
    (mul_nonneg (mul_nonneg hK (add_nonneg (hM _) (hM _))) (hM _)) ?_
  intro h hh
  rw [pair_sub_left (X_zero_iff.mp (hX hf)) (X_zero_iff.mp (hX hg)) hh.1,Complex.sub_im]
  unfold F B
  rw [hI hf,hI hg,hI (freeFlight_valid T hf),hI (freeFlight_valid T hg)]
  exact hPrice I hl hf hg hf₄ hg₄ hh

end QG.Scalar.Fields
