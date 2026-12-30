import QG.Scalar.Dynamics.Einstein.Rotations.MiddleRemainderEnergy
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSquareTail

/-! `sp:II:dy:local`. Rapid agreement of the physical local colour with the full cubic,
before the moving-frame subtraction. -/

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

variable (P : BroadPureExtension cube Z.window) {L R D : ℕ → ℝ}
    {y : ℕ → Amp} {v : ℕ → completedHilbert.E}

/-- The same energy and square cuts suffice in the two ranges of
incident radii. The price D may include the norm of the input. -/
theorem middle_remainder_of_cuts (hδ : 0 < δ) (ha : 0 < a) (C p : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ}, 0 ≤ D → ∀ {u w : completedHilbert.E},
      Graph ((base c).F.energy.power (103 : ℕ)) u w →
      (∀ T : Op completedHilbert,
        (∀ A ≥ l^(201/200:ℝ), ∀ v, (base c).F.energy.P (Iic A) v = v → ‖T v‖ ≤ A^102 * ‖v‖) →
        ‖T u - T ((base c).F.energy.P (Iic (l^(201/200:ℝ))) u)‖ ≤ l^(-(p+1))*D) →
      ‖((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P
        (Ici (C/(1+(W.stage (l^5):ℝ)))) u‖ ≤ l^(-(p+205))*D →
      ∀ b, ∃ z, Tendsto (fun k => broadRemainder Y P 0 0 b false k u) atTop (𝓝 z) ∧
        ‖z‖ ≤ l^(-p)*D := by
  let E := (base c).F.energy
  have hEnergy := middle_remainder_energy Y P hδ ha
  obtain ⟨l₀,h₀⟩ := eventually_atTop.mp hEnergy
  have hLarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 201/200)).eventually_ge_atTop l₀
  filter_upwards [eventually_ge_atTop 2,hLarge,middle_remainder_cut Y P hδ ha C]
    with l hl hB cut
  intro D hD u w hw clip sqTail b
  have hl₀ : 0 < l := by linarith
  let T := broadRemainder Y P 0 0 b false
  obtain ⟨z,hz⟩ := broad_strong_of_energy E (k := 102) (m := 103) (by decide) T
    (hEnergy.mono (fun _ h' => h' b)) hw
  refine ⟨z,hz,le_of_tendsto' hz.norm fun k => ?_⟩
  let u₀ := E.P (Iic (l^(201/200:ℝ))) u
  have hClip : ‖T k u - T k u₀‖ ≤ l^(-(p+1))*D :=
    clip (T k) (fun B h v hv => (h₀ B (hB.trans h) b v hv).1 k)
  have hCut : ‖T k u₀‖ ≤ l^(-(p+1))*D := by
    refine (cut b k u).trans ((mul_le_mul_of_nonneg_left sqTail (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← Real.rpow_natCast (l) 204, ← Real.rpow_add hl₀]
    congr 2
    push_cast
    ring
  calc
    _ ≤ ‖T k u - T k u₀‖ + ‖T k u₀‖ := norm_le_norm_sub_add _ _
    _ ≤ 2*(l^(-(p+1))*D) := by rw [two_mul]; exact add_le_add hClip hCut
    _ ≤ l*(l^(-(p+1))*D) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by
      rw [← mul_assoc,mul_comm (l), ← Real.rpow_add_one hl₀.ne',
        show -(p+1)+1 = -p by ring]

/-- Strong convergence and a uniform inverse-power price. The growth
of the undivided coherent energy is allowed up to the opening radius. -/
theorem middle_remainder (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (h : BroadInputs (base c) L R D v) {A : ℝ} (hA : 0 ≤ A)
    (hSmall : ∀ᶠ n in atTop, xNorm 1 (y n) ≤ A * openingRadius W 1 (L n))
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ b,
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∃ z, Tendsto (fun k => broadRemainder Y P 0 0 b false k u) atTop (𝓝 z) ∧
        ‖z‖ ≤ L n^(-p)*D n := by
  obtain ⟨_,_,hMoment⟩ := h.moment completedSectors rfl hL hy.centre 103
  filter_upwards [h.1,hMoment,
    hL.eventually (middle_remainder_of_cuts Y P hδ ha (2*c.hbar*(A^2+1)) p),
    h.rapid_clip completedSectors rfl hL hy.centre 102 (show 0 < p+1 by positivity),
    middle_square_tail W hA hL hy h hSmall (show 0 < p+205 by positivity)]
    with n hn hPower cut clip sqTail
  exact cut ((norm_nonneg _).trans hn.2.2) hPower.choose_spec.1 clip sqTail

end QG.Scalar.Dynamics.Einstein
