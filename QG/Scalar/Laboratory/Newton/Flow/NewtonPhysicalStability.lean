import QG.Scalar.Laboratory.Newton.Flow.NewtonRelativeAccuracy
import QG.Scalar.Laboratory.Newton.Flow.NewtonRelativeDerivative
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! Hamiltonian comparison in physical L² on the strong energy chart. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private trialScreen trialScreen_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm weakNorm_physical weakNorm_nonneg weakPair_self weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Total coordinate map for curves whose strong-domain information is
local in time. On the strong domain this is the original physical point. -/
def newtonPoint (y : Amp) : ↥freeSpace := trialScreen (coordinates 2 y)

theorem newton_point_eq {y : Amp} (hy : X 2 y) :
    newtonPoint y = trialStrongPoint hy := trialScreen_physical hy

theorem newton_point_derivative {u : ℝ → Amp} {v : Amp} {t : ℝ}
    (h : HasDerivAt (fun s => coordinates 2 (u s)) (coordinates 2 v) t) :
    HasDerivAt (fun s => newtonPoint (u s)) (newtonPoint v) t :=
  trialScreen.hasFDerivAt.comp_hasDerivAt_of_eq t h rfl

theorem newton_point_distance {u v : Amp} (hu : X 2 u) (hv : X 2 v) :
    weakNorm (newtonPoint u - newtonPoint v) = normAmp (u - v) := by
  rw [← weakNorm_physical (x_sub hu hv), ← newton_point_eq]
  simp only [newtonPoint, coordinates_sub hu hv, map_sub]

/-- Bounds on the segment joining the reference to the finite-scale
trajectory. The first bound measures the interaction Hessian on weak
tests. Only the actual reference velocity enters the second bound. -/
def NewtonEnergyChord (F : ↥freeSpace → ℝ) (p q b : ↥freeSpace) (K : ℝ) : Prop :=
  let d := p - q
  let D := fderiv ℝ F
  let H := fderiv ℝ D
  ∀ s ∈ Icc (0 : ℝ) 1,
    let x := q + s • d
    DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ D x ∧
      (∀ v w, |H x v w - trialWeakPhasePair v w| ≤ weakNorm v * weakNorm w) ∧
      |H x d b - H q b d| ≤ K * weakNorm d ^ 2

private theorem physical_cancel {g h : Amp} (hg : X 2 g) (hh : X 2 h)
    (hv : X 2 (vectorField g)) (hw : X 2 (vectorField h)) (b : E) :
    let v := newtonPoint (vectorField g)
    let w := newtonPoint (vectorField h)
    trialWeakPhasePair (newtonPoint g) (v - b - (w - b)) =
      trialWeakPhasePair (newtonPoint h) (v - b - (w - b)) := by
  intro v w
  rw [sub_sub_sub_cancel_right, map_sub, map_sub]
  unfold v w
  rw [newton_point_eq hg, newton_point_eq hh, newton_point_eq hv, newton_point_eq hw]
  simp only [trialWeakPhasePair_physical]
  linarith only [vectorField_pair_skew g g, vectorField_pair_skew h h, vectorField_pair_skew g h]

/-- One tolerance controls both the initial displacement and the
velocity error on the reference for every shorter signed interval. The potential may vary with the
scale, but is fixed for the whole signed interval. -/
theorem newton_physical_stability_until {K τ ε : ℝ} (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {T : ℝ}, 0 ≤ T → T ≤ τ →
      ∀ (F : ↥freeSpace → ℝ) (p q : ℝ → ↥freeSpace),
      weakNorm (p 0 - q 0) ≤ η →
      (∀ t, |t| ≤ T → ∃ g h : Amp, X 2 g ∧ X 2 h ∧
        X 2 (vectorField g) ∧ X 2 (vectorField h) ∧
        HasFDerivAt F (trialWeakPhasePair (newtonPoint g)) (p t) ∧
        HasFDerivAt F (trialWeakPhasePair (newtonPoint h)) (q t) ∧
        HasDerivAt p (newtonPoint (vectorField g)) t ∧ DifferentiableAt ℝ q t ∧
        weakNorm (newtonPoint (vectorField h) - deriv q t) ≤ η ∧
        NewtonEnergyChord F (p t) (q t) (deriv q t) K) →
      ∀ t, |t| ≤ T → weakNorm (p t - q t) ≤ ε := by
  obtain ⟨η,hη,close⟩ := newton_relative_accuracy_until hK hτ hε
  refine ⟨η,hη,?_⟩
  intro T hT hTτ F p q hInitial hStep
  let f (t : ℝ) := F (p t) - F (q t) - fderiv ℝ F (q t) (p t - q t)
  refine close hT hTτ (f := f) (d := fun t => weakNorm (p t - q t)) hInitial ?_
  intro t ht
  obtain ⟨g,h,hg,hh,hv,hw,hP,hQ,hp,hq,hError,hChord⟩ := hStep t ht
  let d := p t - q t
  let b := deriv q t
  let r := newtonPoint (vectorField h) - b
  have hd := weakNorm_nonneg d
  refine ⟨hd,newton_relative_derivative F weakNorm p q t _ b r K η hp hq.hasDerivAt hK hη.le
    hd hError ?_ ?_⟩
  · intro s hs x
    obtain ⟨hF,hD,hH,hB⟩ := hChord s hs
    refine ⟨hF,hD,?_,hB,?_⟩
    · have hDiag := hH d d
      rw [weakPair_self, ← pow_two] at hDiag
      obtain ⟨hlo,hhi⟩ := abs_le.mp hDiag
      constructor <;> linarith only [hlo,hhi,sq_nonneg (weakNorm d)]
    · have hA := hH d r
      have hP' := weakPair_abs d r
      have hn := mul_nonneg hd (weakNorm_nonneg r)
      have hTriangle := abs_sub_le (fderiv ℝ (fderiv ℝ F) x d r) (trialWeakPhasePair d r) 0
      simp only [sub_zero] at hTriangle
      linarith only [hA,hP',hn,hTriangle]
  · rw [hP.fderiv,hQ.fderiv]
    exact physical_cancel hg hh hv hw b

/-- One tolerance controls both the initial displacement and the
velocity error on the reference. The potential may vary with the
scale, but is fixed for the whole signed interval. -/
theorem newton_physical_stability {K T ε : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (F : ↥freeSpace → ℝ) (p q : ℝ → ↥freeSpace),
      weakNorm (p 0 - q 0) ≤ η →
      (∀ t, |t| ≤ T → ∃ g h : Amp, X 2 g ∧ X 2 h ∧
        X 2 (vectorField g) ∧ X 2 (vectorField h) ∧
        HasFDerivAt F (trialWeakPhasePair (newtonPoint g)) (p t) ∧
        HasFDerivAt F (trialWeakPhasePair (newtonPoint h)) (q t) ∧
        HasDerivAt p (newtonPoint (vectorField g)) t ∧ DifferentiableAt ℝ q t ∧
        weakNorm (newtonPoint (vectorField h) - deriv q t) ≤ η ∧
        NewtonEnergyChord F (p t) (q t) (deriv q t) K) →
      ∀ t, |t| ≤ T → weakNorm (p t - q t) ≤ ε := by
  obtain ⟨η,hη,close⟩ := newton_physical_stability_until hK hT hε
  exact ⟨η,hη,close hT le_rfl⟩

end QG.Scalar.Laboratory
