import QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
import QG.Scalar.Scattering.Radial.RadialClip
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenCompression
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenSupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Contraction and clipped-weight compatibility for the upper-cell operators. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexOrder InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {X : Op x.H} {width : ℕ → Option ℝ}

theorem upper_compress_norm_le_one (d : Design c M) (V : CellReserve.Data x M ϑ)
    (F : CellFrame.Data x M X) (j : ℕ) : ‖compress d V F j‖ ≤ 1 := by
  let A := LI x d j
  let Q := protectedSpace V F j
  have hA := delayLI_bounds x d j
  have hL : ‖1 - A‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hA.2)).mpr (sub_le_self _ hA.1)
  have hQ : IsStarProjection Q :=
    ⟨(protectedSpace_projection (V := V) F j).2, (protectedSpace_projection (V := V) F j).1⟩
  have hR : ‖1 - Q‖ ≤ 1 := IsStarProjection.norm_le _ hQ.one_sub
  change ‖(1 - A) * (1 - Q)‖ ≤ 1
  calc
    _ ≤ ‖1 - A‖ * ‖1 - Q‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul hL hR (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem upper_cellRadial_norm_le (M : UpperMesh) (T : Carrier x ϑ width) (j : ℕ) :
    ‖cellRadial (M := M) T j‖ ≤ ‖T.op‖ := by
  let P := cellProjection x M j
  have hP : ‖P‖ ≤ 1 := IsStarProjection.norm_le _
    ⟨cellProjection_idempotent x M j, cellProjection_selfAdjoint x M j⟩
  change ‖P * T.op * P‖ ≤ ‖T.op‖
  calc
    _ ≤ ‖P * T.op‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖T.op‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖T.op‖) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) hP
        (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
    _ = _ := by rw [one_mul, mul_one]

/-- The commutation and occupation support required of a clipped upper-cell weight. -/
def UpperClipCompatible (d : Design c M) (V : CellReserve.Data x M ϑ) {X : Op x.H}
    (F : CellFrame.Data x M X) {width : ℕ → Option ℝ} (T : Carrier x ϑ width)
    (j : ℕ) (W : Op x.H) : Prop :=
  Commute W (cellProjection x M j) ∧ Commute W (compress d V F j) ∧ Commute W T.op ∧
    (∀ (n : ℕ) (v : x.H.E), finiteCount x n v → finiteCount x n (W v))

private theorem finiteCount_of_commute_numberCut {W : Op x.H} {n : ℕ} {v : x.H.E}
    (h : Commute W (x.F.number.P (Iic (n : ℝ)))) (hv : finiteCount x n v) :
    finiteCount x n (W v) := by
  have he := DFunLike.congr_fun h.symm.eq v
  change x.F.number.P (Iic (n : ℝ)) (W v) = W (x.F.number.P (Iic (n : ℝ)) v) at he
  exact he.trans (congrArg W hv)

theorem upperClipCompatible_number (d : Design c M) (V : CellReserve.Data x M ϑ)
    (F : CellFrame.Data x M X) (T : Carrier x ϑ width) (j L r : ℕ) :
    UpperClipCompatible d V F T j (radialClip (radialNumber x) 0 L r) := by
  have hmeas (B : Set ℕ) : MeasurableSet ((fun n : ℕ => (n : ℝ)) '' B) :=
    ((Set.to_countable B).image _).measurableSet
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (radialClip_commute (radialNumber x) 0 L r _ (fun B _ => ?_)).symm
    rw [radialNumber_P_eq]
    exact energy_number_commute x (cellEvent_measurable c M j) (hmeas B)
  · refine (radialClip_commute (radialNumber x) 0 L r _ (fun B _ => ?_)).symm
    rw [radialNumber_P_eq]
    obtain ⟨hP, hL⟩ := upperCompression_count (d := d) (V := V) F j _ (hmeas B)
    exact ((Commute.one_left _).sub_left hL).mul_left ((Commute.one_left _).sub_left hP)
  · refine (radialClip_commute (radialNumber x) 0 L r _ (fun B _ => ?_)).symm
    rw [radialNumber_P_eq]
    exact carrier_number_commute T (hmeas B)
  · intro n v hv
    apply finiteCount_of_commute_numberCut _ hv
    rw [← radialNumber_P_Iic x n]
    exact radialClip_commute_event (radialNumber x) 0 L r _

theorem upperClipCompatible_frozen (d : Design c M) (V : CellReserve.Data x M ϑ)
    (F : CellFrame.Data x M X) (T : Carrier x ϑ width) (j L r : ℕ)
    (hhigh : 16 ≤ M.edge j)
    (hwidth : M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4) :
    UpperClipCompatible d V F T j
      (radialClip (upperFrozenSpectral x (M.edge (j+1))) ⌈(1 + M.edge (j+1))^66⌉₊ L r) := by
  let u := M.edge (j+1)
  let K := ⌈(1+u)^66⌉₊
  let S := upperFrozenSpectral x u
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (radialClip_commute S K L r _ (fun B _ =>
      (upperFrozenSpectral_cellProjection_commute x u B M j).symm)).symm
  · exact (radialClip_commute S K L r _ (fun B hB =>
      (upperFrozenSpectral_compress_commute d V F j B hhigh hwidth hB).symm)).symm
  · exact (radialClip_commute S K L r _ (fun B _ => upperFrozenSpectral_carrier_commute T u B)).symm
  · intro n v hv
    apply finiteCount_of_commute_numberCut _ hv
    exact (radialClip_commute S K L r _ (fun B _ =>
      (upperFrozenSpectral_number_commute x u B (measurableSet_Iic (a := (n : ℝ)))).symm)).symm

end QG.Scalar.Scattering
