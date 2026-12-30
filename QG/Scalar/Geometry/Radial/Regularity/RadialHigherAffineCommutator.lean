import QG.Scalar.Geometry.Radial.Regularity.RadialHigherTaperedRow
import QG.Scalar.Geometry.Radial.Regularity.RadialHigherRawRows
import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileAtOrder

/-! The literal twice-tapered projected generator at a fixed energy order. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The taper commutator on every row of the actual screened affine rate.
The compact-date constant is independent of the taper and all smooth fields. -/
theorem radial_affine_taper_commutator_at_order (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {order : ℕ} (hm : 6 ≤ order)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ N ≥ (0 : ℝ), ∀ a ∈ K, ∀ (χ : Space3 → ℝ)
      (hχM : Measurable χ) (hχ : ∀ k, χ k ∈ Icc 0 1),
      (∀ k, χ (-k) = χ k) →
      (∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
        ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖) →
      ∀ (w v : Amp), SmoothEnergy w → SmoothEnergy v →
      RadialAffinePhaseRate A a w (coordinates 6 v) →
      ∀ (i : RadialEnergySlot order) {E : ℝ}
        (hW : AEStronglyMeasurable (fun x => radialPrincipalWeight A a x i.1.2 i.2) volume)
        (hWbd : ∀ᵐ x ∂volume, ‖radialPrincipalWeight A a x i.1.2 i.2‖ ≤ E),
        let Q := radialPhysicalTaper hχM hχ
        let H := radialSpatialWeight hW hWbd
        let f := radialRawProfileCLM i (coordinates order v)
        ‖Q (H f) - H (Q f)‖ ≤ (1+E)*N*xNorm order w := by
  obtain ⟨B,hB,hRate⟩ := radial_affine_physical_remainder A hK hm
  obtain ⟨N,hN,hComm⟩ := radial_tapered_physical_row_commutator A hK hC hB
  refine ⟨N,hN,fun a ha χ hχM hχ hEven hSymbol w v hw hv hR i E hW hWbd => ?_⟩
  rcases i with ⟨⟨⟨n,l⟩,c⟩,b⟩
  let i : RadialEnergySlot order := ⟨⟨⟨n,l⟩,c⟩,b⟩
  let vWord := List.ofFn l
  let f := radialRawProfileCLM i (coordinates order v)
  have hl : vWord.length ≤ order := by simpa [vWord] using Nat.le_of_lt_succ n.isLt
  obtain ⟨R,hR,hRep⟩ := hRate a ha hw hv hR c b vWord hl
  refine hComm a ha χ hχM hχ hEven hSymbol hw c b vWord hl f R hR ?_ hW hWbd
  filter_upwards [radial_raw_profile_clm_ae hv i,hRep] with x hx hRx
  change f x = _ at hx ⊢
  rw [hx]
  have he : rawRadialProfile v i x = spatialDerivative (radialPhysicalField v c b) vWord x := rfl
  rw [he]
  simp only [Pi.sub_apply] at hRx
  have hSum := (eq_sub_iff_add_eq.mp hRx)
  refine hSum.symm.trans ?_
  congr 1
  cases b <;> rfl

end QG.Scalar.Geometry.Dirichlet
