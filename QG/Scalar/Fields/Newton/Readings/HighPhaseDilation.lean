import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseTranslation
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowTranslation

/-! Exact translation and cutoff identities for the dilated edge triple. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Geometry.Dirichlet Scattering QG.Scalar.Laboratory
open Canonical.BH.RegularFlow (coordinates)
open Canonical.CellRegion (bandScale)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private physical_edge_translate from QG.Scalar.Laboratory.Newton.Flow.NewtonRowTranslation
open private cutoff_dilatedEnergy_cutoff from QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The positive dilation preserves translation invariance of the whole
edge triple. Its finite cutoff threshold is uniform in the strong input,
translation parameter and edge variable. -/
theorem high_phase_dilation_edge (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b ℓ : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ) ^ 18) (hℓ : 0 < ℓ) {s : ℝ} (hs : 0 < s) :
    let w := fun z : ↥freeSpace =>
      newtonPhysicalEdge c a hj hb hbj hℓ (newtonPhaseDilation hs z)
    (∀ v z, w (newtonTranslate v z) = w z) ∧
      ∀ᶠ N : ℕ in atTop, ∀ z, w (newtonCut N z) = w z := by
  dsimp only
  constructor
  · intro v z
    obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
    rw [← (Subtype.ext hyz : trialStrongPoint hy = z), newtonTranslate_apply v hy,
      newton_phase_dilation_translate hs hy v, newtonPhaseDilation_apply hs hy]
    exact physical_edge_translate c a hj hb hbj hℓ (dilatedEnergy_X_of_pos hs hy).1 (s • v)
  · obtain ⟨K, hK⟩ := exists_nat_gt (2 * bandScale j ^ 16 / c.length)
    have hLarge : ∀ᶠ N : ℕ in atTop, s * (K : ℝ) < (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (s * (K : ℝ))
    filter_upwards [hLarge] with N hN z
    obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
    rw [← (Subtype.ext hyz : trialStrongPoint hy = z), newtonCut_apply,
      newtonPhaseDilation_apply, newtonPhaseDilation_apply]
    let hCut := (dilatedEnergy_X_of_pos hs (cutoff_order_bound N hy).1).1
    let hFull := (dilatedEnergy_X_of_pos hs hy).1
    have hEq : trialStrongPoint (cutoff_order_bound K hCut).1 =
        trialStrongPoint (cutoff_order_bound K hFull).1 :=
      Subtype.ext (congrArg (coordinates 2) (cutoff_dilatedEnergy_cutoff hs hN.le y))
    exact (newton_physical_edge_truncation c a hj hb hbj hℓ hK hCut).symm.trans
      ((congrArg (newtonPhysicalEdge c a hj hb hbj hℓ) hEq).trans
        (newton_physical_edge_truncation c a hj hb hbj hℓ hK hFull))

end QG.Scalar.Fields
