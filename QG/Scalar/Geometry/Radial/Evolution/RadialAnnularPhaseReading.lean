import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate
import QG.Scalar.Geometry.Flow.ReadingSecond

/-! Convert one fixed-date completed phase derivative into the actual
annular readings. The phase order can be chosen independently of six. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

open private amp_toEnergy_ae pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst
open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

/-- The original nonlinear reading has the derivative of the comparison
direction whenever the order-`m` phase has that derivative. -/
theorem radial_annular_reading_of_phase_derivative {f : ℝ → Amp} {v b : Amp}
    (hb : Annular b) (hSmooth : ∀ᶠ z in 𝓝 (0 : ℝ), SmoothEnergy (f z))
    (hv : SmoothEnergy (toEnergy units v)) (m : ℕ)
    (hDeriv : HasDerivAt (fun z => coordinates m (f z))
      (coordinates m (toEnergy units v)) 0) :
    HasDerivAt (fun z => ell units b (f z)) (2 * (pairAmp v b).im) 0 := by
  induction m with
  | zero =>
    have h := (annularPhase units b).hasFDerivAt.comp_hasDerivAt 0 hDeriv
    rw [annularPhase_coordinates units hb (hv 0)] at h
    have he : ell units b (toEnergy units v) = 2 * (pairAmp v b).im := by
      rw [ell, ← pair_toAmp_left, pair_congr_left (amp_toEnergy_ae units v)]
    rw [he] at h
    apply h.congr_of_eventuallyEq
    exact hSmooth.mono fun z hz => (annularPhase_coordinates units hb (hz 0)).symm
  | succ m ih =>
    apply ih
    have h := scaleBase.hasFDerivAt.comp_hasDerivAt 0 hDeriv
    rw [← coordinates_lower (hv (m+1))] at h
    apply h.congr_of_eventuallyEq
    exact hSmooth.mono fun z hz => coordinates_lower (hz (m+1))

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Actual forward trajectories near an annular entrance provide the
smoothness premise in the annular readout transfer. -/
theorem radial_installed_forward_annular_of_phase_derivative
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b v : Amp}
    (hb : Annular b) (hv : SmoothEnergy (toEnergy units v)) (m : ℕ)
    (hDeriv : HasDerivAt (fun z => coordinates m (A.flow a d (ray (A.y a) b z)))
      (coordinates m (toEnergy units v)) 0) :
    ∀ c, Annular c → HasDerivAt
      (fun z => ell units c (A.flow a d (ray (A.y a) b z))) (2 * (pairAmp v c).im) 0 := by
  intro c hc
  apply radial_annular_reading_of_phase_derivative hc _ hv m hDeriv
  have hCompact : IsCompact ({a,d} : Set ℝ) :=
    ((Set.finite_singleton d).insert a).isCompact
  obtain ⟨I, _, _, hI, _, _, _, _, _, ε, hε, _, _, _, _, hMotion⟩ :=
    A.moves {a,d} hCompact
  obtain ⟨_, _, _, hSlab, _⟩ := hMotion a (by simp)
  have hw := annular_toEnergy_smooth hb
  have hCont : Continuous (fun z : ℝ => |z| * xNorm 6 (toEnergy units b)) :=
    continuous_abs.mul continuous_const
  filter_upwards [hCont.continuousAt.eventually_lt continuousAt_const
    (show |(0 : ℝ)| * xNorm 6 (toEnergy units b) < ε by simpa using hε)] with z hz
  have ha : admissible (A.y a) ε (ray (A.y a) b z) := by
    refine ⟨fun m => x_add ((A.lift a).2.1 m) (x_smul z (hw m)), ?_⟩
    dsimp only [ray]
    rwa [add_comm (A.y a), add_sub_cancel_right, xNorm_smul z (hw 6)]
  exact ((hSlab _ ha).2.2 d (hI (by simp))).1.1

end QG.Scalar.Geometry.Dirichlet
