import QG.Scalar.Dynamics.Einstein.Response.ResponseColour
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCompared
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMovingComparison
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicTurn
import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Fields.Returns.Laws.Concentration

/-! `sp:II:dy:medium` and `sp:II:dy:profiles`. The two variations for one installed local
group at all signed dates and incident annuli. The vacuum fixes the phase independently of
the column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

private theorem response_vacuum (c : Constants) (s : ResponseScale) :
    ScaleColumn (base c).F.energy s 1 (fun _ => (base c).o) := by
  refine ScaleColumn.of_order (.of_forall fun _ => zero_le_one) ?_
  intro m ε hε
  filter_upwards [s.range] with n hr
  refine ⟨_,Fields.vacuum_power (base c) m,?_⟩
  rw [Fields.vacuum_norm,Pi.one_apply,mul_one]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hr.1.trans hr.2) hε.le)
    (one_le_pow₀ hr.1)

include Y in
theorem response_colour (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ)
    (ha : 0 < a) : ResponseColour Z F := by
  intro L hL z
  choose I hI using fun n => middle_keep_to Z.window.d z (L n^(W.stage (L n)))
  refine ⟨I,?_⟩
  intro x f arc t ht b hb R _ hR
  let s : ResponseScale := ⟨L,R,hL,hR⟩
  let A := (F z).flow ((-1/c.hbar)*t)
  let U := fun n v => responseLocalTurn A (L n) (x n (b n+v)) (f n (b n+v) t)
  have hG (n : ℕ) : 1 ≤ responseRoot W (L n) := response_root_one W _
  have h₀ := hb.mono fun n hn => hn.trans_lt (half_lt_self (response_width_pos (hG n)))
  have hT : ScaleTransport (base c).F.energy s (fun n => U n 0) (fun n => U n 0) := by
    simp only [U,add_zero]
    exact (arc.local_comparison Y (s := s) hF hδ ha hI ht h₀).1
  obtain ⟨V,hV,hInv,he,hp⟩ := response_cubic_turn (QG.Scalar.Measurements.Laboratory.baseField c)
    (S := completedSectors) (s := s) rfl arc.entry (arc.curve Z.scheduled hL ht) hG
    (response_root_slow W hL) hb A hT
  exact response_moving_comparison (U := U) (V := V)
    (completedSectors.energyScale c.quantum).nonnegative (Fields.vacuum_norm (base c))
    (response_vacuum c s) hT hV hInv he hp (arc.compared_steps Y (s := s) hF hδ ha hI ht hb)

end QG.Scalar.Dynamics.Einstein
