import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationExterior
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFourier
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCartesian
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCore

/-! `sp:I:qu:anchors`. The complete installed pairing has one exterior position, with the
five interior positions represented by their joint Fourier phase. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} (B : Assignment j) {ℓ : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

def orbitExteriorPair (c : Constants) (t : Index j) (f : Amp) (p : Space3)
    (a b : Component) : ℂ :=
  conj (responseCalibrationInstalledInverseFourier (orbitExterior c t f a) p) *
    responseCalibrationInstalledInverseFourier (orbitExterior c t f b) p

def orbitInteriorPhase (ℓ : ℝ) (f : Amp) (a : Spins (o+2)) (b : Spins (i+2))
    (p : Space3) : ℂ :=
  ∫ z : Shell (o+1) × Shell (i+1),
    cis ⟪(∑ t, z.2 t) - ∑ t, z.1 t,p⟫_ℝ * orbitInterior B e ℓ f a b z

def orbitPositionSpin (ℓ : ℝ) (f : Amp) (a : Spins (o+2)) (b : Spins (i+2))
    (p : Space3) : ℂ :=
  orbitExteriorPair c B.1 f p (a 0) (b 0) * orbitInteriorPhase B e ℓ f a b p

theorem orbit_calibration_spin_pairing (hℓ : 0 < ℓ) {f : Amp} (hf : Amplitude f)
    (a : Spins (o+2)) (b : Spins (i+2)) :
    let P := einsteinKernel c B hℓ e
    Integrable (orbitPositionSpin B e ℓ f a b) ∧
      ⟪newtonSpinComponent (o+2) hf a,
        spatialTrialCartesianRow c (width_pos j).le (P.measurable a b) (P.bound a b)
          (P.radius a b) 0 (newtonSpinComponent (i+2) hf b)⟫_ℂ =
        ∫ p, orbitPositionSpin B e ℓ f a b p := by
  let P := einsteinKernel c B hℓ e
  let d (z : Shell (o+1) × Shell (i+1)) := (∑ t, z.2 t) - ∑ t, z.1 t
  have hd : Measurable d :=
    (Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).comp measurable_snd).sub
      (Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).comp measurable_fst)
  have hA := orbit_exterior_mem (c := c) B.1 hf (a 0)
  have hB := orbit_exterior_mem (c := c) B.1 hf (b 0)
  obtain ⟨hi,hp,h⟩ := orbit_calibration_fourier hA.2 hB.2 hA.1 hB.1
    (orbit_interior_integrable B e hℓ hf a b) hd
  refine ⟨hp,?_⟩
  have hn := product_mem (fun _ => hf) b
  have hm := product_mem (fun _ => hf) a
  have heq (z : (Shell (o+1) × Shell (i+1)) × Space3) :=
    orbit_calibration_exterior B e hℓ f a b z.1.1 z.1.2 z.2 (z.2 - d z.1)
  exact (orbit_calibration_cartesian c (width_pos j).le (P.measurable a b)
    (P.bound a b) (P.radius a b) hn hm (hi.congr (.of_forall fun z => (heq z).symm))).trans
    ((integral_congr_ae (.of_forall heq)).trans h)

def orbitPositionTerm (ℓ : ℝ) (f : Amp) (p : Space3) : ℂ :=
  ∑ a : Spins (o+2), ∑ b : Spins (i+2), orbitPositionSpin B e ℓ f a b p

theorem orbit_calibration_pairing (hℓ : 0 < ℓ) {l r : ℝ} {f : Amp}
    (hf : Amplitude (newtonShellLabel f l r)) :
    let P := einsteinKernel c B hℓ e
    let w := orbitPositionTerm B e ℓ (newtonShellLabel f l r)
    Integrable w ∧ orbitCalibrationValue P l r f = ∫ p, 2 * (w p).re := by
  let P := einsteinKernel c B hℓ e
  let x := newtonShellLabel f l r
  let w := orbitPositionTerm B e ℓ x
  have h (a : Spins (o+2)) (b : Spins (i+2)) := orbit_calibration_spin_pairing B e hℓ hf a b
  have ha (a : Spins (o+2)) := integrable_finsetSum Finset.univ fun b _ => (h a b).1
  have hw : Integrable w := integrable_finsetSum _ fun a _ => ha a
  have he : ⟪newtonSpinProduct (o+2) hf,
      newtonSpinRow c (width_pos j).le P.measurable P.bound P.radius (newtonSpinProduct (i+2) hf)⟫_ℂ =
      ∫ p, w p := by
    refine (newton_spin_components c (width_pos j).le P.measurable P.bound P.radius hf hf).trans ?_
    unfold w orbitPositionTerm
    rw [integral_finsetSum _ fun a _ => ha a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (h a b).1]
    exact Finset.sum_congr rfl fun b _ => (h a b).2
  refine ⟨hw,?_⟩
  rw [orbitCalibrationValue, newtonShellValue, dite_eq_left hf, integral_const_mul]
  simp only [newtonPairedValue, Complex.add_re, Complex.conj_re, two_mul]
  have hRe : (∫ p, w p).re = ∫ p, (w p).re := (integral_re hw).symm
  have hr := (congrArg Complex.re he).trans hRe
  exact congrArg₂ (· + ·) hr hr

end QG.Scalar.Dynamics.Einstein
