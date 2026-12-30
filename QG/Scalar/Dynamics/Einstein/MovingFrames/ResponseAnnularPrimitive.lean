import QG.Scalar.Fields.Returns.Laws.ReturnSecondVariation
import QG.Scalar.Laboratory.Controls.ScoreModes
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePrimitive

/-! The annular flight difference of the free primitive converges to the
quadratic Duhamel coefficient of the canonical wait. -/

noncomputable section

open Filter MeasureTheory
open scoped Interval Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub freeSpace x_sub)
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The pulse coefficient hypothesis is stated on the completed sectors
while the canonical return wave can belong to any realized background. -/
def ResponsePulseLimit {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) : Prop :=
  ∀ T z (hz : Annular (amplitude c.hbar z)) {r : Amp},
      Canonical.ReturnWave e (closingPulse c T z hz) r →
      ∀ m,
        let δ (l : ℝ) := toEnergy c r -
          pulseCoefficient w completedSectors (newtonCubicContact C w) (lateShear c) T
            (amplitude c.hbar z) l
        (∀ᶠ l in atTop, Amplitude (toAmp c (δ l)) ∧ X m (δ l)) ∧
        Tendsto (fun l => normAmp (toAmp c (δ l)) + xNorm m (δ l)) atTop (𝓝 0)

theorem response_annular_primitive {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hCoeff : ResponsePulseLimit e C w)
    (T : ℝ) {u : Amp} (hu : Annular u) :
    Tendsto (fun l => coordinates 0 (toEnergy c (freeFlight T (broadFreePrimitive C w (lateShear c) l u) -
      broadFreePrimitive C w (lateShear c) l (freeFlight T u)))) atTop
      (𝓝 ((1/2 : ℝ) • ∫ s in 0..T, flightSpeed (T-s)
        (vacuumGradientSecond G (coordinates 2 (freeFlight s (toEnergy c u)))))) := by
  obtain ⟨z, he⟩ := annularAmplitude_exists_label c.quantum hu (score_screen hu)
  have hz : Annular (amplitude c.hbar z) := he.symm ▸ hu
  obtain ⟨r, hr⟩ := returnWave_of_closing e _ (closingPulse_closing c T z hz)
  have hReturn := closingPulse_returnWave_coefficient e hG hGeq hGid T z hz hr
  simp only [energyData, he, one_div] at hReturn ⊢
  rw [← hReturn, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨hValid, hLimit⟩ := hCoeff T z hz hr 0
  simp only [he] at hValid hLimit
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hLimit
  filter_upwards [hValid, broad_free_primitive_flight C w (lateShear c) T hu]
    with l hl hFlight
  let F := toEnergy c (freeFlight T (broadFreePrimitive C w (lateShear c) l u) -
    broadFreePrimitive C w (lateShear c) l (freeFlight T u))
  let P := pulseCoefficient w completedSectors (newtonCubicContact C w) (lateShear c) T u l
  change F =ᵐ[volume] P at hFlight
  have hrX : X 0 (toEnergy c r) := hr.2.1 0
  have hPX : X 0 P := by
    simpa only [sub_sub_cancel] using x_sub hrX hl.2
  have hX : X 0 F := amplitude_of_ae_eq hPX
    (hFlight.symm.mono fun k hk => by simp only [xWeight, weightedAmp, hk])
  change ‖coordinates 0 F - coordinates 0 (toEnergy c r)‖ ≤ _
  rw [Canonical.SmallBranch.coordinates_congr hX hPX hFlight, norm_sub_rev,
    ← coordinates_sub hrX hPX]
  exact (coordinates_norm_le_xNorm hl.2).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

end QG.Scalar.Fields
