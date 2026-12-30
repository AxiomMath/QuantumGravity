import QG.Scalar.Fields.Newton.Spin.NewtonSpinRow
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

/-! Scalar Cartesian components of the zero-time active spin pairing. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open Canonical.CellFrame (atSpatial)
open private spinColumn newtonSpinRow_column_ae from QG.Scalar.Fields.Newton.Spin.NewtonSpinRow
open private trialIncomingChart trialIncomingChart_preserving from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

set_option autoImplicit false

/-- The scalar product amplitude at a fixed Cartesian spin configuration. -/
def newtonSpinComponent (k : ℕ) {f : Amp} (hf : Amplitude f) (d : Spins k) :
    Lp ℂ 2 (volume : Measure (Shell k)) :=
  (product_mem (fun _ : Fin k => hf) d).toLp _

theorem newtonSpinComponent_ae_eq (k : ℕ) {f : Amp} (hf : Amplitude f) (d : Spins k) :
    ∀ᵐ x : Shell k ∂volume, newtonSpinComponent k hf d x = ∏ i, f (x i) (d i) :=
  (product_mem (fun _ : Fin k => hf) d).coeFn_toLp

private theorem newtonSpinComponent_eq_coordinate (k : ℕ) {f : Amp} (hf : Amplitude f)
    (d : Spins k) :
    trialSpinComponentEquiv volume (newtonSpinProduct k hf) d = newtonSpinComponent k hf d := by
  apply Lp.ext
  filter_upwards [trialSpinComponentEquiv_ae_eq volume (newtonSpinProduct k hf) d,
    newtonSpinComponent_ae_eq k hf d, newtonSpinProduct_ae_eq k hf] with x hCoord hScalar hSpin
  rw [hCoord, hScalar, hSpin d]

variable (c : Constants) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private theorem newton_spin_row_components {g : Amp} (hg : Amplitude g) (d : Spins (m+2)) :
    trialSpinComponentEquiv volume (newtonSpinRow c hR hmK hC hK (newtonSpinProduct (n+2) hg)) d =
      ∑ e : Spins (n+2), spatialTrialCartesianRow c hR (hmK d e) (hC d e) (hK d e) 0
        (newtonSpinComponent (n+2) hg e) := by
  let u := newtonSpinProduct (n+2) hg
  let S := newtonSpinRow c hR hmK hC hK u
  let T (e : Spins (n+2)) :=
    spatialTrialCartesianRow c hR (hmK d e) (hC d e) (hK d e) 0 (newtonSpinComponent (n+2) hg e)
  let L := trialSpinComponentEquiv volume S d
  change L = ∑ e, T e
  apply (trialSpatialLp c (m+1)).injective
  rw [_root_.map_sum]
  apply Lp.ext
  have hOut := (trialSpatialLp_ae_eq c (m+1) L).trans
    ((trialSpatialChart_measurePreserving c (m+1)).quasiMeasurePreserving.ae
      (trialSpinComponentEquiv_ae_eq volume S d))
  have hRow := newtonSpinRow_column_ae c hR hmK hC hK u d
  have hScalar := ae_all_iff.mpr (fun e => spatialTrialCartesianRow_ae_eq c hR
    (hmK d e) (hC d e) (hK d e) 0 (newtonSpinComponent (n+2) hg e))
  have hInput (e : Spins (n+2)) :
      (fun x => u x e) =ᵐ[volume] newtonSpinComponent (n+2) hg e := by
    filter_upwards [newtonSpinProduct_ae_eq (n+2) hg, newtonSpinComponent_ae_eq (n+2) hg e]
      with x hProd hComp
    exact (hProd e).trans hComp.symm
  have hFiber := ae_all_iff.mpr (fun e => (quasiMeasurePreserving_fst
    (ν := (volume : Measure (Shell (m+1))))).ae
    (ae_ae_of_ae_prod ((trialIncomingChart_preserving c n).quasiMeasurePreserving.ae (hInput e))))
  filter_upwards [hOut, hRow, hScalar, hFiber,
    Lp.coeFn_finsetSum Finset.univ (fun e => trialSpatialLp c (m+1) (T e))]
    with y hOut hRow hScalar hFiber hSum
  change trialSpatialLp c (m+1) L y = S (atSpatial c y.1 y.2) d at hOut
  rw [hOut, hRow, hSum, spinColumn]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [hScalar e]
  apply integral_congr_ae
  filter_upwards [hFiber e] with z hz
  change u (atSpatial c y.1 (Fin.snoc z.1 z.2)) e =
    newtonSpinComponent (n+2) hg e (atSpatial c y.1 (Fin.snoc z.1 z.2)) at hz
  simp [hz, forward]

/-- At zero time the active spin pairing is the sum of the ordinary
Cartesian pairings of the scalar spin components. -/
theorem newton_spin_components {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪newtonSpinProduct (m+2) hf, newtonSpinRow c hR hmK hC hK (newtonSpinProduct (n+2) hg)⟫_ℂ =
      ∑ d : Spins (m+2), ∑ e : Spins (n+2),
        ⟪newtonSpinComponent (m+2) hf d, spatialTrialCartesianRow c hR (hmK d e) (hC d e) (hK d e) 0
          (newtonSpinComponent (n+2) hg e)⟫_ℂ := by
  rw [← (trialSpinComponentEquiv (volume : Measure (Shell (m+2)))).inner_map_map,
    PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [newtonSpinComponent_eq_coordinate, newton_spin_row_components c hR hmK hC hK hg d, inner_sum]

end QG.Scalar.Fields
