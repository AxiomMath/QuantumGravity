import QG.Scalar.Measurements.Stations.Writing.StationRimLift
import QG.Scalar.Measurements.Stations.Writing.StationRimMoment
import QG.Scalar.Measurements.Stations.Writing.StationRimPhase
import QG.Scalar.Measurements.Stations.Writing.StationWeylChange
import QG.Scalar.Measurements.Stations.Writing.StationCountReached

/-! The clipped pilot quadrature on ordinary returned columns. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped FourierTransform ContDiff Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {K Y : Hilbert}

private def rimSymbol (D : Canonical.PilotSettings.Design) : SchwartzMap ℝ ℂ :=
  (D.saturationCompact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr D.saturationSmooth))

/-- The returned generator, at scale d = √P, on the whole laboratory. -/
def stationRimOp (D : Canonical.PilotSettings.Design) (w : Field x) (J : Split x.H K Y)
    (d : ℝ) (g : Amp) : Op Y :=
  J.left.pull ((w.freeΦ g).bounded (fun r => ↑(d * D.saturation (r/d))))

private theorem stationRimOp_eq (D : Canonical.PilotSettings.Design) (w : Field x)
    (J : Split x.H K Y) {d : ℝ} (hd : 1 ≤ d) {g : Amp} (hg : Amplitude g) (v : Y.E) :
    let W := stationWeyl (originalSectors x) J
    let u := fun ξ : ℝ => (𝓕 (rimSymbol D)) ξ • W ((2 * Real.pi * ξ / d) • g) v
    Integrable u ∧ stationRimOp D w J d g v = (d:ℂ) • ∫ ξ, u ξ := by
  have hs : Stone (w.freeΦ g) (fun t : ℝ => (originalSectors x).displacement (t • g)) := by
    apply stoneOfGroup
    intro t z
    have he := (w.ordinary _ hg).1 t z
    dsimp only at he
    rw [physicalWeyl_eq x.F (Fields.line_valid hg t)] at he
    exact he
  have he : (fun r => (↑(d * D.saturation (r/d)) : ℂ)) =
      fun r => (d : ℂ) * rimSymbol D (r/d) := by
    funext r
    rw [Complex.ofReal_mul]
    rfl
  unfold stationRimOp
  rw [he]
  exact stationRimLift (originalSectors x) J hs _ (zero_lt_one.trans_le hd) v

/-- One absolute Fourier moment before the arm, the size, the true
date and the reached column. The word A may include a work insertion. -/
theorem stationRimCost (D : Canonical.PilotSettings.Design) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Constants} {x : Realized c} {K Y : Hilbert}
      (w : Field x) (J : Split x.H K Y) {d : ℝ}, 1 ≤ d →
      ∀ {f : Amp}, Amplitude f →
      let S := originalSectors x
      StationWeylCost S J (stationRimOp D w J d f) (2*C*normAmp f) ∧
      ∀ {g : Amp}, Amplitude g →
      ∀ {A : Op Y} {B : ℝ}, StationWeylCost S J A B → ∀ z : K.E,
        let v := A (J.pair S.vac z)
        ‖stationRimOp D w J d f v - stationRimOp D w J d g v‖ ≤
          C * ((B+‖A‖+‖A‖*normAmp g)*normAmp (f-g)*‖z‖) := by
  obtain ⟨C,hC,hInt⟩ := stationRimMoment (rimSymbol D)
  refine ⟨C,hC,?_⟩
  intro c x K Y w J d hd f hf S
  let W := stationWeyl S J
  let R := stationRimOp D w J d
  have hF : 0 ≤ normAmp f := Real.sqrt_nonneg _
  constructor
  · refine ⟨by positivity,?_⟩
    intro ι _ p L hL v
    have hPoint (q : Amp) (hq : Amplitude q) :
        ‖W q (R f v) - R f (W q v)‖ ≤ 2*C*‖v‖ * ‖pairAmp q f‖ := by
      obtain ⟨hu,eu⟩ := stationRimOp_eq D w J hd hf v
      obtain ⟨hv,ev⟩ := stationRimOp_eq D w J hd hf (W q v)
      let u := fun t : ℝ => W q (W (t • f) v)
      let y := fun t : ℝ => W (t • f) (W q v)
      have h := hInt (Y := Y) hd u y
        (by positivity : 0 ≤ 2 * ‖pairAmp q f‖ * ‖v‖)
        (by simpa only [u,W,S,map_smul] using (W q).integrable_comp hu) hv
        (fun t => (stationRimPhase S J hq hf t v).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)))
      rw [show R f v = _ from eu, show R f (W q v) = _ from ev, map_smul,
        ← (W q).integral_comp_comm hu]
      simp only [map_smul]
      exact h.trans_eq (by ring)
    calc
      _ ≤ ∑ i, (2*C*‖v‖ * ‖pairAmp (p i) f‖)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hPoint _ (hL.2.1 i)) _
      _ = (2*C*‖v‖)^2 * ∑ i, ‖pairAmp (p i) f‖^2 := by rw [Finset.mul_sum]; simp only [mul_pow]
      _ ≤ (2*C*‖v‖)^2 * (L * normAmp f)^2 :=
        mul_le_mul_of_nonneg_left (hL.2.2 f hf) (sq_nonneg _)
      _ = _ := by ring
  · intro g hg A B hA z v
    have hB := hA.1
    have hn : 0 ≤ normAmp g := Real.sqrt_nonneg _
    have hm : 0 ≤ normAmp (f-g) := Real.sqrt_nonneg _
    obtain ⟨hu,eu⟩ := stationRimOp_eq D w J hd hf v
    obtain ⟨hv,ev⟩ := stationRimOp_eq D w J hd hg v
    rw [eu,ev]
    apply hInt (Y := Y) hd (fun t => W (t • f) v) (fun t => W (t • g) v)
      (by positivity) hu hv
    intro t
    refine (hA.change hf hg z t).trans ?_
    calc
      _ ≤ ((B+‖A‖+‖A‖*normAmp g) * |t| + (B+‖A‖+‖A‖*normAmp g)*t^2) *
          normAmp (f-g) * ‖z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
        apply mul_le_mul_of_nonneg_right _ hm
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg t))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg t))
      _ = _ := by ring

end QG.Scalar.Measurements.Stations
