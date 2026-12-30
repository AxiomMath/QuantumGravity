import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcWeight
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadVectorWeight
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Dirichlet.SpatialSpeed

/-! Energy and amplitude bounds for a signed Hamiltonian increment. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open QG.Scalar.Geometry.Dirichlet
  (amplitude_norm_of_order spatialAxis spatialAxis_bound vectorField_bound_of_spatial x_of_ae)
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- A bound one order higher on the Hamiltonian source controls both weighted
energy and ordinary amplitude increments along the signed arc. -/
theorem broad_arc_prices {c : Constants} {T : ℝ} {F v G : ℝ → Amp}
    (hF : ∀ s, Amplitude (F s)) (hv : ∀ s ∈ uIcc (0 : ℝ) T, Amplitude (v s))
    (hd : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (fun r => ampLp (F r)) (ampLp (v s)) s)
    (he : ∀ s ∈ uIcc (0 : ℝ) T, toEnergy c (v s) =ᵐ[volume] vectorField (G s))
    (m : ℕ) {B : ℝ} (hB : ∀ s ∈ uIcc (0 : ℝ) T, X (m + 1) (G s) ∧ xNorm (m + 1) (G s) ≤ B) :
    let u := F T - F 0
    (X m (toEnergy c u) ∧ xNorm m (toEnergy c u) ≤ (3 * B) * |T|) ∧
      Amplitude (toAmp c u) ∧ normAmp (toAmp c u) ≤ (c.hbar⁻¹ * B) * |T| := by
  intro u
  let q (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  have hq : Measurable q :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_norm)
  let w (k : Space3) := bracket k ^ m * q k
  have hWeight (f : Amp) : xWeight m (toEnergy c f) = weightAmp w f := by
    funext k
    change bracket k ^ m • (q k • f k) = (bracket k ^ m * q k) • f k
    rw [smul_smul]
  constructor
  · have hb : Measurable (fun k : Space3 => bracket k ^ m) := by
      unfold bracket
      fun_prop
    have hw : Measurable w := hb.mul hq
    have hw₀ (k : Space3) : 0 ≤ w k :=
      mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
    change Amplitude (xWeight m (toEnergy c u)) ∧
      normAmp (xWeight m (toEnergy c u)) ≤ (3 * B) * |T|
    rw [hWeight]
    apply broad_arc_weight hF hv hd hw hw₀
    intro s hs
    have hAxis (j : Axis) := spatialAxis_bound m j (hB s hs).1
    obtain ⟨hVector, hBound⟩ := vectorField_bound_of_spatial m (fun j => (hAxis j).1)
    have hEq : xWeight m (toEnergy c (v s)) =ᵐ[volume] xWeight m (vectorField (G s)) :=
      (he s hs).mono fun k hk => by simp only [xWeight, weightedAmp, hk]
    rw [← hWeight]
    refine ⟨x_of_ae hVector (he s hs).symm, ?_⟩
    calc
      normAmp (xWeight m (toEnergy c (v s))) = xNorm m (vectorField (G s)) :=
        normAmp_congr hEq
      _ ≤ ∑ j : Axis, xNorm m (spatialAxis j (G s)) := hBound
      _ ≤ ∑ _ : Axis, B := Finset.sum_le_sum fun j _ => (hAxis j).2.trans (hB s hs).2
      _ = 3 * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
        norm_num
  · change Amplitude (weightAmp (fun k => (q k)⁻¹) u) ∧
      normAmp (weightAmp (fun k => (q k)⁻¹) u) ≤ (c.hbar⁻¹ * B) * |T|
    apply broad_arc_weight hF hv hd hq.inv (fun k => inv_nonneg.mpr (Real.sqrt_nonneg _))
    intro s hs
    obtain ⟨hG, hGNorm⟩ := amplitude_norm_of_order (hB s hs).1
    obtain ⟨hAmp, hNorm⟩ := broad_vector_weight (hv s hs) hG (he s hs)
    change Amplitude (toAmp c (v s)) ∧ normAmp (toAmp c (v s)) ≤ c.hbar⁻¹ * B
    refine ⟨hAmp, ?_⟩
    rw [hNorm]
    exact mul_le_mul_of_nonneg_left (hGNorm.trans (hB s hs).2) (inv_nonneg.mpr c.quantum.le)

end QG.Scalar.Dynamics.Radiation
