import QG.Scalar.Dynamics.Einstein.Rotations.MiddleBound
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleTransport
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleUniform
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInner
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleMotion

/-! `sp:II:relative`. The two physical local groups transfer the fitted shear through the
small-ball opening with a relative error in the centre and the graph prices of
BroadTransfer. -/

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

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
variable {L b : ℕ → ℝ} {x : ℕ → Amp} {I : ℕ → Finset ℕ} {f : ℕ → ℝ → Amp}
    {z : Bool} {t : ℝ} {V : ℕ → ℝ → Auto} {θ : ℕ → ℝ → ℝ}

private theorem middle_orbit_price (t κ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ l : ℝ in atTop, ∀ {R D : ℝ}, 1 ≤ R → 0 ≤ D →
      |t| * (|κ| * (3*(l^(-3:ℝ)*(l*D)))) ≤ l^(-93/100+ξ:ℝ) * R^(3/2:ℝ) * D := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (|t| * |κ| * 3)] with l hl hK
  intro R D hR hD
  have hl₀ := zero_lt_one.trans_le hl
  calc
    _ = (|t| * |κ| * 3) * (l^(-3:ℝ)*l) * D := by ring
    _ ≤ l * (l^(-3:ℝ)*l) * D := by gcongr
    _ = l^(-1:ℝ) * D := by
      rw [← Real.rpow_add_one hl₀.ne', mul_comm l, ← Real.rpow_add_one hl₀.ne']
      norm_num
    _ ≤ l^(-93/100+ξ:ℝ) * D :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hD
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR (by norm_num))) hD

include Y in
/-- The local signed comparison, along the actual path, at either
endpoint or any intermediate signed time. -/
theorem MiddleArc.transfer (h : MiddleArc cube Z.window I L b x f)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ n, b n ≤ openingRadius W 1 (L n))
    (hI : ∀ n, MiddleKept Z.window.d z (L n) (I n)) (ht : t ∈ Icc (-1:ℝ) 1) :
    BroadTransfer (base c) completedSectors L
      (fun n => L n • toAmp c (toEnergy c (x n)))
      (fun n => L n • toAmp c (toEnergy c (f n t)))
      (fun _ => (F z).flow ((-1/c.hbar)*t)) := by
  obtain ⟨V,θ,hV,sol⟩ := h.leading hF z hL hr ht
  refine ⟨_,broad_comparison_joint hL (hV.exit θ) ?_⟩
  intro φ hφ R D v hIn hCount _ ξ hξ
  have hU := h.uniform Y hF hδ ha hL hb hr hI ht hV hφ (v := v) hIn
  filter_upwards [hφ.eventually sol,hU,hIn.1,(hL.comp hφ).eventually
    (middle_orbit_price t (-1/c.hbar) hξ)] with n hn uniform hR price
  have hBound := hn.bound (hCount n) (fun s hs u he => uniform (s,u) ⟨hs,he⟩)
  simp only [broadLabel,h.start] at hBound
  exact hBound.trans (price hR.1 ((norm_nonneg _).trans hR.2.2))

include Y in
theorem middle_step (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hδ : 0 < δ) (ha : 0 < a) (z : Bool) :
    MiddleStep cube Z.window W ((F z).flow (-1/c.hbar)) := by
  intro L b x hL hb hb₀ hr hx
  choose I hI using fun n => middle_kept Z.window.d z (L n)
  obtain ⟨f,h⟩ := middle_motion cube Z.scheduled I hL hb₀ hr hx
  refine ⟨I,f,h,?_⟩
  simpa only [mul_one] using h.transfer Y hF hδ ha hL hb hr hI
    (show (1 : ℝ) ∈ Icc (-1:ℝ) 1 from ⟨by norm_num,le_rfl⟩)

include Y in
/-- No moving-frame comparison hypothesis at the inner opening. -/
theorem opening_inner (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hδ : 0 < δ) (ha : 0 < a) :
    OpeningInner c Z.inner.map W := by
  rw [hF.1]
  exact middle_inner (middle_step Y hF hδ ha false) (middle_step Y hF hδ ha true)

end QG.Scalar.Dynamics.Einstein
