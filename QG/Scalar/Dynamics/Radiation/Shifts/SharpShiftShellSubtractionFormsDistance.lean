import QG.Scalar.Fields.Newton.Profiles.NewtonColourForms
import QG.Scalar.Integration.LocalTests.RegisteredHitDistances

/-! The additional position distance can be chosen before either literal
outer word. It pays the same four middle norms after any installation. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (nearTest nearbyLift_transfer)
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Canonical.RadialDelay (Bump)

namespace QG.Scalar.Dynamics.Radiation

open private colour_widths from QG.Scalar.Fields.Newton.Profiles.NewtonColourForms

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Above any previously selected position distances, a common floor
works for both local/global rows and both signs. The price controls the
actual compressed difference for every subsequent installation. -/
theorem shell_subtraction_paid_near_distances
    {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ} {C : ℝ}
    {K : Bool → ℕ → ℕ → Op completedHilbert} {A : Bool → Bool → ℕ → ℕ → Op completedHilbert}
    (g : Bump) (original : ℕ → ℝ)
    (hC : 0 ≤ C) (hK : ∀ i, Hidden c visible (K i) C)
    (hRaw : ∀ t i, Raw c visible first stage (K i) (A t i) C)
    (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let y := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage y = y) :
    ∃ dist w : ℕ → ℝ, original ≤ dist ∧
      (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹ ∧ 24*w j ≤ 1) ∧
      ∀ D : ℕ → ℝ, dist ≤ D →
        (∀ j, NewtonPositionTransfer c j (nearTest c g D j) (w j)) ∧
        ∀ (t : Bool) {s T B V}, FromRows c s visible first stage K (A t) (nearTest c g D) T C B V →
          ∀ i j, first ≤ j → 24*w j * ‖difference c visible stage (T i) j‖ ≤ 1 := by
  obtain ⟨w, hw, hPrice⟩ := colour_widths hRaw
  choose floor hfloor using fun j => eventually_atTop.mp (nearbyLift_transfer c g j (hw j).1)
  let dist (j : ℕ) := max (original j) (floor j)
  refine ⟨dist,w,fun _ => le_max_left _ _,hw,?_⟩
  intro D hD
  refine ⟨fun j => hfloor j _ ((le_max_right _ _).trans (hD j)),?_⟩
  intro t s T B V h i j hj
  obtain ⟨T', _, hEq, hNorm⟩ :=
    newton_colour_extension c visible first stage (K i) (A t i) (T i)
      (hK i) hC (hRaw t i) hFirst hSelect (h.read i)
  obtain ⟨b, hb, hPaid, hMiddle⟩ := hPrice j hj t i
  rw [← hEq j hj]
  exact (mul_le_mul_of_nonneg_left (hNorm j hj b hb hMiddle)
    (mul_nonneg (by norm_num) (hw j).1.le)).trans hPaid

end QG.Scalar.Dynamics.Radiation
