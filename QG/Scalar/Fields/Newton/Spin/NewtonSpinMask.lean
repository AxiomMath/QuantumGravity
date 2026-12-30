import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct
import QG.Scalar.Fields.Newton.Spin.NewtonSpinRow

/-! An annulus-supported kernel is unchanged by masking its spin columns. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering
open Canonical.CellFrame (atSpatial)
open private spinColumn newtonSpinRow_column_ae from QG.Scalar.Fields.Newton.Spin.NewtonSpinRow
open private trialIncomingChart trialIncomingChart_preserving
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

set_option autoImplicit false

/-- The spin-row pairing is unchanged by inserting the same annulus
indicator on every outgoing and incoming amplitude. -/
theorem newton_spin_mask (c : Constants) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {V : Set Space3} (hV : MeasurableSet V)
    (hSupport : ∀ d e {z}, K d e z ≠ 0 → (∀ i, z.1 i ∈ V) ∧ (∀ i, z.2 i ∈ V))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪newtonSpinProduct (m+2) (newton_indicator_amp hV hf),
      newtonSpinRow c hR hmK hC hK (newtonSpinProduct (n+2) (newton_indicator_amp hV hg))⟫_ℂ =
    ⟪newtonSpinProduct (m+2) hf, newtonSpinRow c hR hmK hC hK (newtonSpinProduct (n+2) hg)⟫_ℂ := by
  let u := newtonSpinProduct (m+2) hf
  let v := newtonSpinProduct (n+2) hg
  let uV := newtonSpinProduct (m+2) (newton_indicator_amp hV hf)
  let vV := newtonSpinProduct (n+2) (newton_indicator_amp hV hg)
  let P := newtonSpinRow c hR hmK hC hK
  let o := trialSpatialChart c (m+1)
  let i := trialIncomingChart c n
  let σ := trialSpatialMeasure c
  let μ : Measure (Shell (m+1)) := volume
  have ho := trialSpatialChart_measurePreserving c (m+1)
  have hi := trialIncomingChart_preserving c n
  have hOut := ho.quasiMeasurePreserving.ae (newtonSpinProduct_ae_eq (m+2) hf)
  have hOutV := ho.quasiMeasurePreserving.ae
    (newtonSpinProduct_ae_eq (m+2) (newton_indicator_amp hV hf))
  have hIn := hi.quasiMeasurePreserving.ae (newtonSpinProduct_ae_eq (n+2) hg)
  have hInV := hi.quasiMeasurePreserving.ae
    (newtonSpinProduct_ae_eq (n+2) (newton_indicator_amp hV hg))
  have hFiber := (quasiMeasurePreserving_fst (μ := σ) (ν := μ)).ae (ae_ae_of_ae_prod hIn)
  have hFiberV := (quasiMeasurePreserving_fst (μ := σ) (ν := μ)).ae (ae_ae_of_ae_prod hInV)
  have hRow := ae_all_iff.mpr (newtonSpinRow_column_ae c (m := m+1) hR hmK hC hK v)
  have hRowV := ae_all_iff.mpr (newtonSpinRow_column_ae c (m := m+1) hR hmK hC hK vV)
  change ⟪uV, P vV⟫_ℂ = ⟪u, P v⟫_ℂ
  rw [L2.inner_def, L2.inner_def, ← ho.integral_comp o.measurableEmbedding,
    ← ho.integral_comp o.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hOut, hOutV, hFiber, hFiberV, hRow, hRowV] with y hy hyV hz hzV hr hrV
  change ⟪uV (o y), P vV (o y)⟫_ℂ = ⟪u (o y), P v (o y)⟫_ℂ
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  refine Finset.sum_congr rfl fun d _ => ?_
  have hCol : P v (o y) d = spinColumn c (K := K) v d y := hr d
  have hColV : P vV (o y) d = spinColumn c (K := K) vV d y := hrV d
  rw [hCol, hColV, spinColumn, spinColumn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hz, hzV] with z hgz hgzV
  change conj (uV (o y) d) * (K d e (o y, i (y.1,z)) * vV (i (y.1,z)) e) =
    conj (u (o y) d) * (K d e (o y, i (y.1,z)) * v (i (y.1,z)) e)
  by_cases hk : K d e (o y, i (y.1,z)) = 0
  · simp only [hk, zero_mul, mul_zero]
  · obtain ⟨hLeft, hRight⟩ := hSupport d e hk
    have hF : uV (o y) d = u (o y) d := by
      have h1 : uV (o y) d = ∏ a, (V.indicator f) (o y a) (d a) := hyV d
      have h2 : u (o y) d = ∏ a, f (o y a) (d a) := hy d
      rw [h1, h2]
      simp only [indicator_of_mem (hLeft _)]
    have hG : vV (i (y.1,z)) e = v (i (y.1,z)) e := by
      have h1 : vV (i (y.1,z)) e = ∏ a, (V.indicator g) (i (y.1,z) a) (e a) := hgzV e
      have h2 : v (i (y.1,z)) e = ∏ a, g (i (y.1,z) a) (e a) := hgz e
      rw [h1, h2]
      simp only [indicator_of_mem (hRight _)]
    rw [hF, hG]

end QG.Scalar.Fields
