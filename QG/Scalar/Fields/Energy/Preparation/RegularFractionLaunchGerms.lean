import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation
import QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice

/-! The literal translated coherent perturbations stay in the paid label collar. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH
open QG.Canonical.BH (FittedPath native)
open QG.Canonical.BH.FractionSymbol
open QG.Boson (ampLp_norm)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeMeshInputSymbol
open NativeFractionFit (launchCentres nativePlane)

set_option maxHeartbeats 900000

/-- A collar of the full paid activation label set contains the entire
finite annular germ, uniformly over all spatial translations.
Agreement of one symbol on that collar gives agreement on every
annular germ at both launch paths. -/
theorem regularFraction_paid_germ_agreement {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) (S : ∀ j, Stage s j) (B : ∀ j, MeshSpace (S j).modes → ℝ)
    (R₀ : ℝ) (start : ℕ) (σ : ℕ → ℝ) (hσ : ∀ j ≥ start, 0 < σ j)
    (hAmp : ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, Amplitude (toAmp units y))
    (hSymbol : ∀ j ≥ start, ∀ w ∈ cthickening (σ j) (closure (regularHeatScheduledTubeRaw P (S j) R₀)),
      B j w = (S j).localSymbol (NativeAperture.amplitude (S j) (projectCoefficients (S j) w))) :
    ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
        ∃ b > (0 : ℝ), ∀ q ∈ closedBall (0 : Fin n → ℝ) b, ∀ u : Space3,
          let z := DS.translate u (nativePlane R j y v q)
          B j (label (S j).modes z) = (S j).localSymbol ((S j).project z) := by
  intro n v hv
  have hFloor : ∀ᶠ R in atTop, ∀ j, active R j → start ≤ j :=
    eventually_active_stage_of_eventually (p := fun j _ => start ≤ j)
      ((eventually_ge_atTop start).mono fun _ hj _ _ => hj)
  filter_upwards [hAmp, hFloor, eventually_ge_atTop R₀,
    eventually_gt_atTop (0 : ℝ)] with R hValid hFloorR hR₀ hR
  intro y hy j hj
  have hLate := hFloorR j hj
  let C := (R / r j) * ∑ i, normAmp (v i)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hR.le (by unfold r; positivity))
    (Finset.sum_nonneg fun i _ => by rw [← ampLp_norm (hv i).1]; positivity)
  let ε := σ j / (1 + C)
  have h1C : 0 < 1 + C := by linarith
  refine ⟨ε, div_pos (hσ j hLate) h1C, ?_⟩
  intro q hq u
  let z := DS.translate u (nativePlane R j y v q)
  have hqNorm := mem_closedBall_zero_iff.mp hq
  let w := label (S j).modes (DS.translate u (native R j y))
  have hw : w ∈ closure (regularHeatScheduledTubeRaw P (S j) R₀) := by
    apply subset_closure
    obtain ⟨i,t,ht,hy'⟩ := hy
    let γ : regularHeatScheduledTubeActivationIndex s R₀ j := ⟨(R,i,t),hR₀,hj,ht⟩
    rcases hy' with rfl | rfl
    · exact ⟨γ,true,u,rfl⟩
    · exact ⟨γ,false,u,rfl⟩
  obtain ⟨L,hL,hAffine⟩ := native_label_linear_norm_le (S j).modes hR j (hValid y hy)
    (fun i => (hv i).1) u
  have hDist : dist (label (S j).modes z) w ≤ σ j := by
    change dist (label (S j).modes (DS.translate u
      (NativePlaneLocality.nativePlane R j y v q))) w ≤ σ j
    rw [hAffine, dist_eq_norm]
    change ‖w + L q - w‖ ≤ σ j
    rw [add_sub_cancel_left]
    calc
      ‖L q‖ ≤ ‖L‖ * ‖q‖ := L.le_opNorm q
      _ ≤ (1 + C) * (σ j / (1 + C)) :=
        mul_le_mul (hL.trans (by linarith)) hqNorm (norm_nonneg _) h1C.le
      _ = σ j := mul_div_cancel₀ _ h1C.ne'
  have hw' := mem_cthickening_of_dist_le _ _ _ _ hw hDist
  exact hSymbol j hLate (label (S j).modes z) hw'

end QG.Scalar.Fields
