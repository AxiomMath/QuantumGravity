import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairForm
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneMeasurable

/-! The polarized anchor integral retains each summand of the
signed trilinear plane and uses a common centre in all seven slots. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

def orbitPlanes (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (p : Space3) :
    MultilinearMap ℝ (fun _ : Fin 3 => E) ℝ :=
  ∑ s : Fin 3 → Index j, orbitPlaneForm c s hℓ p

theorem orbit_planes_apply (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (p : Space3) (v : Fin 3 → E) :
    orbitPlanes c j hℓ p v = orbitPlaneTriple c j ℓ p (fun i => frameRep (v i)) := by
  rw [orbitPlanes,sum_apply,orbitPlaneTriple]
  exact Finset.sum_congr rfl fun s _ => orbit_plane_form_apply c s hℓ p v

theorem orbit_planes_measurable (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (v : Fin 3 → E) :
    Measurable (fun p => orbitPlanes c j hℓ p v) := by
  simp_rw [orbitPlanes, sum_apply]
  exact Finset.measurable_fun_sum _ fun s _ => orbitPlaneForm_measurable c s hℓ v

def orbitMixedDensity (c : Constants) (j : ℕ) (hℓ : 0 < ℓ)
    (z : Fin 4 → E) (v : Fin 3 → E) (p : Space3) : ℝ :=
  orbitPairs j hℓ p z * orbitPlanes c j hℓ p v

theorem orbit_mixed_integral (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Fin 4 → E) (v : Fin 3 → E),
      Integrable (orbitMixedDensity c j hℓ z v) ∧
      |∫ p, orbitMixedDensity c j hℓ z v p| ≤
        C * orbitPairWeight j (z 0) (z 1) * orbitPairWeight j (z 2) (z 3) * orbitPlaneCost j v := by
  obtain ⟨C,hC,h⟩ := orbit_plane_triple_bound c
  refine ⟨2*C,by positivity,fun j ℓ hℓ z v => ?_⟩
  obtain ⟨hP,hM⟩ := orbit_pairs_bound j hℓ z
  let K := C * orbitPlaneCost j v
  have hK := mul_nonneg hC (orbit_plane_cost_nonneg j v)
  have hB (p : Space3) : |orbitMixedDensity c j hℓ z v p| ≤ |orbitPairs j hℓ p z| * K := by
    rw [orbitMixedDensity,orbit_planes_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (h j hℓ p _ (fun i => screen_valid (v i))) (abs_nonneg _)
  have hI : Integrable (orbitMixedDensity c j hℓ z v) :=
    (hP.abs.mul_const K).mono' (hP.aestronglyMeasurable.mul
      (orbit_planes_measurable c j hℓ v).aestronglyMeasurable)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hB p)
  refine ⟨hI,abs_integral_le_integral_abs.trans
    ((integral_mono hI.abs (hP.abs.mul_const K) hB).trans ?_)⟩
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hM hK).trans_eq (by ring)

theorem orbit_mixed_diagonal (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) {f : Amp}
    (hf : Amplitude (toEnergy c f)) :
    orbitMixedDensity c j hℓ (fun _ => orbitPoint hf) (fun _ => orbitPoint hf) =
      orbitAnchorDensity c j ℓ f := by
  funext p
  have h := orbit_point_rep hf
  let y := frameRep (orbitPoint hf)
  have hO (t : Index j) : orbitOuterPair t y y p = orbitCalibrationIntensity c t f p :=
    (orbit_outer_pair_congr t h h p).trans (orbit_outer_pair_diagonal c t f p)
  have hI (t : Index j) : orbitInnerPair t ℓ y y p = orbitInnerEnergy t ℓ (toEnergy c f) p :=
    (orbit_inner_pair_congr t ℓ h h p).trans (orbit_inner_pair_diag t hℓ hf p)
  have hP : orbitPlaneTriple c j ℓ p (fun _ => y) =
      ∑ s : Fin 3 → Index j, orbitPlaneValue c s ℓ (toEnergy c f) p := by
    unfold orbitPlaneTriple orbitPlaneValue
    refine Finset.sum_congr rfl fun s _ => ?_
    exact orbit_plane_form_congr_ae c s ℓ (y := fun _ => y) (z := fun _ => toEnergy c f) (fun _ => h) p
  rw [orbitMixedDensity, orbit_pairs_apply, orbit_planes_apply, orbitAnchorDensity]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.sum_congr rfl (fun t _ => hO t)) (Finset.sum_congr rfl (fun t _ => hI t))) hP

end QG.Scalar.Dynamics.Einstein
