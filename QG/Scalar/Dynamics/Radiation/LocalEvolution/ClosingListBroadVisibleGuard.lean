import QG.Scalar.Dynamics.Radiation.SoftModes.BroadSoftBand
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGuardPrice

/-! The finite common visible operator preserves the middle guard when
each dated row preserves it on the incident soft band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy middle_visible middle_wave subtractionWindow)
open QG.Scalar.Laboratory (newtonColourVisible)
open private newton_colour_visible_eq from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
open private visibleProjection_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private broad_support_fixed from QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadPlacementSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- Each selected visible carrier acts by a diagonal sector event. -/
theorem broad_visible_support (c : Constants) (visible t : ℕ) (stage : ℕ → ℕ)
    (v : completedHilbert.E) (m : ℕ) :
    ∀ᵐ k ∂volume,
      completedSectors.wave m (outerVisibleCarrierProjection completedSectors c visible t stage v) k ≠ 0 →
        completedSectors.wave m v k ≠ 0 := by
  filter_upwards [visible_wave c visible t stage m v] with k hk hne hz
  exact hne (by rw [hk, hz, ite_self])

theorem broad_visible_row_guard (c : Constants) (visible : ℕ) {W : Windows} (hW : TrialOnsets W) :
    let stage := fun i => W.stage (r i)
    ∀ᶠ j in atTop, ∀ {l d : ℝ}, c.mass*r j ≤ 8*d →
      ∀ (K : ℕ → ℕ → Op completedHilbert) (n : ℕ),
        let M := middle c visible stage j
        (∀ t ∈ Finset.Icc (j-7) (j+4), ∀ v, finiteCount (base c) n v →
          BroadSoftBand c W l d v → M (K n t v) = K n t v) →
        ∀ v, finiteCount (base c) n v → BroadSoftBand c W l d v → M v = v →
          let T := newtonColourVisible c visible stage K d n
          M (T v) = T v := by
  intro stage
  filter_upwards [subtractionWindow W hW.step, eventually_ge_atTop (visible + 7)]
    with j hWindow hj
  intro l d hd K n M hRow v hv hBand hMv T
  have hEnergy : boundedEnergy (base c) (128*d) v := by
    rw [← hMv]
    exact boundedEnergy_mono (by nlinarith only [hd]) (middle_energy c visible stage j v)
  let I := Finset.Icc (j-7) (j+4)
  have hSum := (middle_common_hasSum c visible stage K j
    (middle_visible c visible stage j (hWindow c visible)) hj n v).tsum_eq
  change (∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0) =
    visibleSum c visible stage K I n (M v) at hSum
  rw [hMv, newton_colour_visible_eq visible stage K n hEnergy] at hSum
  change M (newtonColourVisible c visible stage K d n v) = _
  rw [hSum]
  let evaluate : Op completedHilbert →+ completedHilbert.E :=
    { toFun := fun A => A v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change M (evaluate (visibleSum c visible stage K I n)) = evaluate (visibleSum c visible stage K I n)
  simp only [visibleSum, map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  let D := outerVisibleCarrierProjection completedSectors c visible t stage
  change M (D (K n t (D v))) = D (K n t (D v))
  have hCount : finiteCount (base c) n (D v) := visibleProjection_finiteCount c visible t stage hv
  have hSoft : BroadSoftBand c W l d (D v) :=
    hBand.restrict (broad_visible_support c visible t stage v)
  have hRowFixed : M (K n t (D v)) = K n t (D v) := hRow t ht _ hCount hSoft
  refine broad_support_fixed M (fun m (k : Shell m) =>
    outerSubtractionEligible c visible (r j) ((stage j:ℝ)^(-3/4:ℝ)) k ∧
      Body.energy c k ∈ Icc (r j/16) (16*r j))
    ?_ (broad_visible_support c visible t stage (K n t (D v))) hRowFixed
  intro m u
  filter_upwards [middle_wave c visible stage j m u] with k hk
  exact ⟨fun hg => hk.trans (ite_eq_left hg), fun hg => hk.trans (ite_eq_right hg)⟩

end QG.Scalar.Dynamics.Radiation
