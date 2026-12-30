import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCap
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPicard

/-! A time interval common to both colours and all weights.
Represent every solution by its original energy input at zero. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

namespace OrbitBank

variable {r : ℝ}

structure Flow (S : OrbitBank) (c : Constants) (r : ℝ) (x : Amp) (y : ℝ → Amp) : Prop where
  small : Small c r
  initial : y 0 = x
  valid : ∀ t, Amplitude (y t)
  cap : ∀ t, xNorm 2 (y t) ≤ r
  order : ∀ t k, X k (y t) ∧
    xNorm k (y t) ≤ xNorm k x * Real.exp (growth c k * r * |t|)
  inverse : ∀ t, Amplitude (weightAmp orbitInfraWeight (y t)) ∧
    normAmp (weightAmp orbitInfraWeight (y t)) ≤
      (r + normAmp (weightAmp orbitInfraWeight x)) * Real.exp (2 * inverseGrowth c * r * |t|)
  continuous : Continuous (fun t => orbitPoint (valid t))
  equation : ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt (fun u => orbitPoint (valid u))
    (S.speed c (orbitPoint (valid t))) t

theorem solve (S : OrbitBank) (hr : Small c r) {x : Amp}
    (hs : SmoothEnergy x) (hi : Amplitude (weightAmp orbitInfraWeight x))
    (hx : xNorm 2 x ≤ r/2) : ∃ y, S.Flow c r x y := by
  have ha := (amplitude_norm_of_order (hs 2)).1
  have hCap := (orbit_control_order 2 ha (half_pos hr.pos).le).mpr ⟨hs 2,hx⟩
  have hA := allowance_nonneg hr.pos.le x
  have hB := rate_nonneg c hr.pos.le
  have hMom (k : ℕ) : OrbitControl (testWeight k) (orbitPoint ha) (allowance r x k) := by
    cases k with
    | zero =>
      exact (orbit_control_point orbit_infra_measurable ha (hA 0)).mpr
        ⟨hi,le_add_of_nonneg_left hr.pos.le⟩
    | succ k => exact (orbit_control_order k ha (hA (k+1))).mpr ⟨hs k,le_rfl⟩
  obtain ⟨u,h₀,hc,hd,hR,hMass⟩ := orbit_control_picard (orbitPoint ha) (S.speed c)
    (orbitOrder 2) hr.pos (mul_nonneg (field_lipschitz c).choose_spec.1 hr.pos.le)
    hr.contraction testWeight (allowance r x) (rate c r) hA hB hCap hMom
    (S.speed_lipschitz c hr.pos.le) (S.speed_cap hr) (S.speed_growth hr x)
  let y (t : ℝ) := if t = 0 then x else frameRep (u t)
  have hv (t) : Amplitude (y t) := by
    dsimp only [y]
    split
    · exact ha
    · exact screen_valid _
  have he (t) : orbitPoint (hv t) = u t := by
    apply Subtype.ext
    change ampLp (y t) = (u t : RealFrameAmbient)
    dsimp only [y]
    split
    · subst t
      rw [h₀]
      rfl
    · exact screen_rep _
  have hPrice (t : ℝ) (k : ℕ) :
      0 ≤ allowance r x k * Real.exp (rate c r k * |t|) :=
    mul_nonneg (hA _) (Real.exp_pos _).le
  refine ⟨y,hr,by simp only [y,ite_true],hv,?_,?_,?_,?_,?_⟩
  · intro t
    exact ((orbit_control_order 2 (hv t) hr.pos.le).mp (by rw [he]; exact hR t)).2
  · intro t k
    exact (orbit_control_order k (hv t) (hPrice t (k+1))).mp (by rw [he]; exact hMass t (k+1))
  · intro t
    exact (orbit_control_point orbit_infra_measurable (hv t)
      (hPrice t 0)).mp (by rw [he]; exact hMass t 0)
  · rwa [show (fun t => orbitPoint (hv t)) = u from funext he]
  · intro t ht
    rw [show (fun s => orbitPoint (hv s)) = u from funext he,he]
    exact hd t ht

end OrbitBank

end QG.Scalar.Dynamics.Einstein
