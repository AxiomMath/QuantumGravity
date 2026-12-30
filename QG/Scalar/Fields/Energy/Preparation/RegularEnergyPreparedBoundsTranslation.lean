import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBounds
import QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual
import QG.Scalar.Geometry.Flow.LinearizedAxis

/-! Transport the actual selected entrance equation to each translated
chart on the full prepared coherent mesh. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

open private translateMap translateMap_coordinates
  from QG.Scalar.Geometry.Flow.LinearizedAxis

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

private theorem regularEnergy_translate_sub (x : Space3) (z w : Amp) :
    DS.translate x (z - w) = DS.translate x z - DS.translate x w := by
  funext k
  exact smul_sub _ _ _

private theorem regularEnergy_translate_cancel (x : Space3) (z : Amp) :
    DS.translate x (DS.translate (-x) z) = z := by
  rw [QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel]
  funext k i
  simp [DS.translate, cis]

/-- A translated aperture of the literal prepared mesh pulls back to
the original selected entrance at the same X₆ radius. Transport of the
selected solve gives the exact weak stationary equation on that open
chart, with the original compact spatial tests. -/
theorem regularEnergyPrepared_translated_chart {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (C : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    {y₀ : Amp} {a₀ : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hy₀ : SmoothEnergy y₀) (hBranch : onBranch y₀ a₀ 6 d B solve) (x : Space3) :
    let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse C)
        (S.project (S.modes.vector p)))
    let U := {p | xNorm 6 (y p - DS.translate (-x) y₀) < d}
    let v := fun p => DS.translate x (y p)
    let b := fun p => shiftAuxFields x (solve (v p))
    IsOpen U ∧ ContDiff ℝ ∞ (fun p => coordinates 6 (v p)) ∧
      ∀ p ∈ U, SmoothEnergy (v p) ∧ xNorm 6 (v p - y₀) < d ∧
        Energy.Stationary units (v p) 0 (solve (v p)) ∧
        ∀ w, QG.ScalarModel.variation w → weakVariation units (y p) (b p) w = 0 := by
  intro y U v b
  obtain ⟨hy, hCoordinates⟩ := regularEnergyAnnularInverse_mesh_coordinates S C hL
  have hDistance := regularEnergyPrepared_xNorm_continuous S C hL 6
    (X_translate (hy₀ 6) (-x))
  have hV (p : EuclideanSpace ℂ (Fin S.modes.d)) : SmoothEnergy (v p) :=
    smoothEnergy_translate (hy p) x
  refine ⟨isOpen_lt hDistance continuous_const, ?_, fun p hp => ?_⟩
  · have he (p : EuclideanSpace ℂ (Fin S.modes.d)) :
        translateMap x (coordinates 6 (y p)) = coordinates 6 (v p) :=
      translateMap_coordinates x (hy p 6)
    have h : ContDiff ℝ ∞ (fun p => translateMap x (coordinates 6 (y p))) :=
      (translateMap x).contDiff.comp (hCoordinates 6)
    rw [funext he] at h
    exact h
  · have hEq : v p - y₀ = DS.translate x (y p - DS.translate (-x) y₀) := by
      rw [regularEnergy_translate_sub, regularEnergy_translate_cancel]
    have hNear : xNorm 6 (v p - y₀) < d := by
      rw [hEq, xNorm_translate]
      exact hp
    have hStat := (hBranch.2 _ (hV p) hNear).1
    refine ⟨hV p, hNear, hStat, ?_⟩
    have hWeak (w : Aux) (hw : QG.ScalarModel.variation w) :
        weakVariation units (v p) (solve (v p)) w = 0 :=
      (zeroSource_action_hasDerivAt_weakVariation (Energy.regularPoint_of_stationary hStat (hV p))
        (hV p) (fun f hf => (hStat.regular f hf).1) hStat.defined hw).unique (hStat.critical w hw)
    have hPush := (weakVariation_stationary_shift_iff units (v p) (solve (v p)) x).mpr hWeak
    change ∀ w, QG.ScalarModel.variation w → weakVariation units (DS.translate (-x) (v p)) (b p) w = 0 at hPush
    have hc : DS.translate (-x) (v p) = y p := by
      simpa only [v, neg_neg] using regularEnergy_translate_cancel (-x) (y p)
    rwa [hc] at hPush

end QG.Scalar.Fields
