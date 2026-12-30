import QG.Scalar.Geometry.Radial.Evolution.RadialContinuation
import QG.Scalar.Geometry.Radial.Mesh.RadialStageData
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Install the selected continuation solve on the native centred and
tapered stage inputs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol

private theorem scalarOnly_position_eq_zero {y : Amp} (hy : ScalarOnly y) (i j : Axis) :
    position y (tt i j) = 0 := by
  have hn := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hy
  funext x
  unfold position inverseReal
  have he : (∫ k, cis ⟪k,x⟫_ℝ * ((y k (tt i j) + realMate y k (tt i j)) /
      (Real.sqrt 2 * ‖k‖ : ℝ))) = ∫ _ : Space3, (0 : ℂ) := by
    apply integral_congr_ae
    filter_upwards [hy, hn] with k hk hnk
    simp [realMate, hk i j, hnk i j]
  rw [he]
  simp

private theorem stationary_scalar_conformal_positive {y : Amp} {a : Aux}
    (h : Energy.Stationary units y 0 a) (hy : ScalarOnly y) (x : Space3) :
    0 < 1 + a.1.1 x := by
  have hdiag := (h.margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
  simpa [spatialMetric, scalarOnly_position_eq_zero hy 0 0, kr] using hdiag

/-- Read the nonnegative fourth root of the conformal entry on the fixed
radial axis, with radial extension on all of physical space. -/
def radialFourthRoot (a : Aux) (ρ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (1 + a.1.1 (radialPoint ρ)))

theorem radialFourthRoot_nonneg (a : Aux) (ρ : ℝ) : 0 ≤ radialFourthRoot a ρ :=
  Real.sqrt_nonneg _

theorem stationary_radialFourthRoot {y : Amp} {a : Aux}
    (h : Energy.Stationary units y 0 a) (hy : ScalarOnly y)
    (hrot : ∀ x x' : Space3, ‖x‖ = ‖x'‖ → a.1.1 x = a.1.1 x') (x : Space3) :
    a.1.1 x = radialFourthRoot a ‖x‖ ^ 4 - 1 := by
  have hn : ‖radialPoint ‖x‖‖ = ‖x‖ := by
    unfold radialPoint
    rw [norm_smul, show ‖axis (0 : Axis)‖ = 1 by simp [axis], mul_one,
      Real.norm_of_nonneg (norm_nonneg _)]
  rw [hrot x _ hn.symm, radialFourthRoot, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (stationary_scalar_conformal_positive h hy (radialPoint ‖x‖)).le]
  ring

/-- Scalar pullback equivariance of the chosen conformal slot implies
radiality on every native radial datum. Only equivariance tested on that
datum is needed. -/
theorem stage_conformal_radial_of_scalar_equivariance {s : Schedule} {j : ℕ}
    (S : Stage s j) (z : Amp) (solve : Amp → Aux)
    (he : let u := toEnergy units (S.radialData z)
      ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x, (solve (pullScalar U u)).1.1 x = (solve u).1.1 (U x)) :
    let u := toEnergy units (S.radialData z)
    ∀ x x' : Space3, ‖x‖ = ‖x'‖ → (solve u).1.1 x = (solve u).1.1 x' := by
  intro u x x' h
  let U : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x - x'))ᗮ.reflection
  have hUx : U x = x' := Submodule.reflection_sub h
  have hu : pullScalar U u = u := by
    funext k i
    rcases i with i | ⟨⟩
    · change (0 : ℂ) = Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ)
      rw [smul_zero]
    · have hk : ‖U k‖ = ‖k‖ := U.norm_map k
      have hr : (S.radialData z) (U k) sc = (S.radialData z) k sc :=
        spherical_is_radial _ _ _ hk
      change Real.sqrt (units.hbar * ‖U k‖) • (S.radialData z) (U k) sc =
        Real.sqrt (units.hbar * ‖k‖) • (S.radialData z) k sc
      rw [hk, hr]
  have hs : (solve (pullScalar U u)).1.1 x = (solve u).1.1 (U x) := he U x
  simpa only [hu, hUx] using hs

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Use the actual radial datum to select an entrance chart. All native
data operations and the projected tube test are inherited from the stage. -/
def installStageRadialSolve {s : Schedule} {j : ℕ} (S : Stage s j)
    (A : Canonical.BH.Continuation g J) (date : Amp → ℝ) : Stage s j :=
  { S with
    solve := fun q => A.solve (date q) (toEnergy units q)
    conformal := fun q => radialFourthRoot (A.solve (date q) (toEnergy units q)) }

theorem installStageRadialSolve_onTube {s : Schedule} {j : ℕ} (S : Stage s j)
    (A : Canonical.BH.Continuation g J) (date : Amp → ℝ) (z : Amp) :
    (installStageRadialSolve S A date).onTube z ↔ S.onTube z := Iff.rfl

/-- Coverage by selected compact-date charts and radiality of their
conformal slot suffice to install the full radial clause on the actual
native tube, including the active projected inputs. -/
theorem installStageRadialSolve_eventually_tubes (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {s : Schedule} (S : ∀ j, Stage s j) (date : Amp → ℝ)
    (hcover : ∀ d > 0, ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let q := (S j).radialData z
      let u := toEnergy units q
      date q ∈ K ∧ SmoothEnergy u ∧ xNorm 6 (u - A.y (date q)) < d ∧
      ∀ x x' : Space3, ‖x‖ = ‖x'‖ → (A.solve (date q) u).1.1 x = (A.solve (date q) u).1.1 x') :
    ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let T := installStageRadialSolve (S j) A date
      let q := T.radialData z
      regularSolve q (T.solve q) (T.conformal q) := by
  obtain ⟨d, hd, B, hbase⟩ := continuation_regularSolve_stages A hK
  filter_upwards [hcover d hd] with j hj z hz
  obtain ⟨ht, hs, hnear, hrot⟩ := hj z hz
  let q := (S j).radialData z
  let u := toEnergy units q
  let a := A.solve (date q) u
  let T := installStageRadialSolve (S j) A date
  have ha : Energy.Stationary units u 0 a := ((hbase _ ht).1.2 _ hs hnear).1
  have hy : ScalarOnly u := scalarOnly_spherical_energy _
  exact (hbase _ ht).2 T hs hnear rfl (stationary_radialFourthRoot ha hy hrot)
    (fun x => radialFourthRoot_nonneg a ‖x‖)

/-- Actual stage data have all Fourier orders for every amplitude member
of the tube. Only order-six proximity and radiality of the selected slot
are required beyond the basic amplitude and compact-date conditions. -/
theorem installStageRadialSolve_eventually_amplitude_tubes (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {s : Schedule} (S : ∀ j, Stage s j) (date : Amp → ℝ)
    (hamp : ∀ᶠ j in atTop, ∀ z ∈ (S j).tube, Amplitude z)
    (hcover : ∀ d > 0, ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let q := (S j).radialData z
      let u := toEnergy units q
      date q ∈ K ∧ xNorm 6 (u - A.y (date q)) < d ∧
      ∀ x x' : Space3, ‖x‖ = ‖x'‖ → (A.solve (date q) u).1.1 x = (A.solve (date q) u).1.1 x') :
    ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let T := installStageRadialSolve (S j) A date
      let q := T.radialData z
      regularSolve q (T.solve q) (T.conformal q) := by
  apply installStageRadialSolve_eventually_tubes A hK S date
  intro d hd
  filter_upwards [hamp, hcover d hd] with j hAm hChart z hz
  have ⟨ht, hn, hr⟩ := hChart z hz
  exact ⟨ht, stage_radialData_smoothEnergy (S j) (hAm z hz), hn, hr⟩

/-- Equip the original stage with the installed solve and its native local
symbol. The cutoff already vanishes at and below the probe edge. -/
def installStageRadialSymbol {s : Schedule} {j : ℕ} (S : Stage s j)
    (A : Canonical.BH.Continuation g J) (date : Amp → ℝ) : Stage s j :=
  let T := installStageRadialSolve S A date
  { T with localSymbol := fun z =>
    let p := probePower S.probe z
    S.cutoff p / p^2 * (T.six z / normalization S.probe S.cutoff z) }

/-- With the native local formula installed, a regular radial solve and
the probe, ADM and outer-root margins supply stage validity. The support
radius and the positive margin are common to every input in the stage. -/
theorem installStageRadialSymbol_eventually_valid {s : Schedule}
    (S : ∀ j, Stage s j) (A : Canonical.BH.Continuation g J) (date : Amp → ℝ)
    (hSolve : ∀ᶠ j in atTop, ∀ z ∈ (S j).tube,
      let T := installStageRadialSolve (S j) A date
      let q := T.radialData z
      regularSolve q (T.solve q) (T.conformal q))
    (hMargins : ∀ᶠ j in atTop, ∃ lower > (0:ℝ), ∃ H > (0:ℝ), ∀ z ∈ (S j).tube,
      let T := installStageRadialSolve (S j) A date
      let ψ := T.conformal (T.radialData z)
      (Function.support (weight T.probe T.cutoff z) ⊆ Metric.closedBall (0 : Space3) H) ∧
      Integrable (weight T.probe T.cutoff z) ∧
      Integrable (fun y => weight T.probe T.cutoff z y • y) ∧
      lower ≤ normalization T.probe T.cutoff z ∧ lower ≤ mass ψ ∧
      IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
      lower ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ))) :
    ∀ᶠ j in atTop, (installStageRadialSymbol (S j) A date).valid := by
  filter_upwards [hSolve, hMargins] with j hs hm
  constructor
  · intro z hz
    change probePower (S j).probe z ≤ (S j).edge at hz
    change (S j).cutoff (probePower (S j).probe z) / _ * _ = 0
    rw [(S j).cutoffStep.2.2.2.1 _ hz, zero_div, zero_mul]
  · obtain ⟨lower, hl, H, hH, hp⟩ := hm
    refine ⟨lower, hl, H, hH, fun z hz => ?_⟩
    obtain ⟨hSupport, hInt, hMoment, hNorm, hMass, hRoot, hArea⟩ := hp z hz
    exact ⟨hSupport, hInt, hMoment, hNorm, hs z hz, hMass, hRoot, hArea, rfl⟩

end QG.Scalar.Geometry
