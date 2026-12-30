import QG.Scalar.Dynamics.Einstein.Rotations.MiddleBound
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLeading
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLocalResidual
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseJointPassage

/-! `sp:II:dy:profiles`. The local residual is uniform over the whole signed segment for
each incident column, with any inverse power accuracy. The phase is chosen before the
incident column. -/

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

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

variable {s : ResponseScale} {x : ℕ → Amp} {I : ℕ → Finset ℕ} {f : ℕ → ℝ → Amp}
    {z : Bool} {t : ℝ} {V : ℕ → ℝ → ℝ → Auto} {θ : ℕ → ℝ → ℝ}

include Y in
theorem MiddleArc.response_uniform
    (h : MiddleArc cube Z.window I s.L (fun n => openingRadius W 1 (s.L n)) x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ) (ha : 0 < a)
    (hI : ∀ n, MiddleKeepTo Z.window.d z (s.L n^(W.stage (s.L n))) (I n))
    (ht : t ∈ Icc (-1:ℝ) 1) (hV : ResponsePropagation (base c).F.energy t V)
    {v : ℕ → CoreE} (hv : ScaleColumn (base c).F.energy s 1 (fun n => (v n).1))
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ q : ℝ × CoreE,
      (q.1 ∈ uIcc 0 t ∧ V n 0 q.1 (v n).1 = q.2.1) →
      MiddleResidual cube Z.window (F z) (I n) (s.L n) (toEnergy c (f n q.1)) q.2
        (|(-1/c.hbar:ℝ)| * (3 * s.L n^(-p))) := by
  apply broad_uniform
  intro φ hφ q hq
  let r := fun n => (q n).1
  let u := fun n => (q n).2
  have hr (n : ℕ) : r n ∈ uIcc 0 t := (hq n).1
  have hTime : uIcc 0 t ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc ⟨by norm_num,by norm_num⟩ ht
  have hx := h.input hφ (s := r) (fun n => hTime (hr n))
  have hv' : ScaleColumn (base c).F.energy (s.reindex hφ) 1
      (fun n => (v (φ n)).1) := hv.reindex hφ
  have hu := (hV.reindex hφ).apply hv' (r := fun _ => 0) (q := r)
    (fun _ => left_mem_uIcc) hr
  have he : (fun n => V (φ n) 0 (r n) (v (φ n)).1) = (fun n => (u n).1) :=
    funext fun n => (hq n).2
  change ScaleColumn (base c).F.energy (s.reindex hφ) 1
    (fun n => V (φ n) 0 (r n) (v (φ n)).1) at hu
  rw [he] at hu
  have hR := response_local_residual Y hF hδ ha (s := s.reindex hφ) (v := u)
    (x := fun n => f (φ n) (r n)) hx hu hp
  exact hR.mono fun n hn => hn z (I (φ n)) (hI (φ n))

include Y in
theorem MiddleArc.response_rapid
    (h : MiddleArc cube Z.window I s.L (fun n => openingRadius W 1 (s.L n)) x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ) (ha : 0 < a)
    (hI : ∀ n, MiddleKeepTo Z.window.d z (s.L n^(W.stage (s.L n))) (I n))
    (ht : t ∈ Icc (-1:ℝ) 1) (hV : ResponsePropagation (base c).F.energy t V)
    (hSol : ∀ᶠ n in atTop, MiddleLeading cube Z.window (I n) (s.L n) t (F z)
      (fun r => toEnergy c (f n r)) (V n 0) (θ n)) :
    let D : ℕ → Amp → Auto := fun n y => pulseLabFrame (base c) completedSectors (s.L n)
      (s.L n • toAmp c (toEnergy c y))
    let U : ℕ → Auto := fun n => ((D n (x n)).trans ((F z).flow ((-1/c.hbar)*t))).trans (D n (f n t)).symm
    ∀ {v : ℕ → completedHilbert.E}, ScaleColumn (base c).F.energy s 1 v → ∀ p > (0:ℝ), ∀ᶠ n in atTop,
      ‖U n (v n) - broadPhased (V n 0 t) (θ n t) (v n)‖ ≤ s.L n^(-p) := by
  intro D U v hv
  refine response_rapid_joint (c := c) (s := s) (U := U)
    (V := fun n => broadPhased (V n 0 t) (θ n t)) ?_ hv
  intro u hu hCount p hp
  have hU := h.response_uniform Y (s := s) hF hδ ha hI ht hV (v := u) hu
    (show 0 < p+1 by positivity)
  filter_upwards [hSol,hU,s.large.eventually_ge_atTop (|t| * |(-1/c.hbar:ℝ)| * 3),
    s.large.eventually_gt_atTop 0] with n hS hB hK hl
  have hBound := hS.bound (v := u n) (hCount n) (fun r hr y he => hB (r,y) ⟨hr,he⟩)
  simp only [broadLabel,h.start] at hBound
  refine hBound.trans ?_
  calc
    _ = (|t| * |(-1/c.hbar:ℝ)| * 3) * s.L n^(-(p+1)) := by ring
    _ ≤ s.L n * s.L n^(-(p+1)) := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hl.le _)
    _ = s.L n^(-p) := by rw [mul_comm, ← Real.rpow_add_one hl.ne']; ring_nf

end QG.Scalar.Dynamics.Einstein
