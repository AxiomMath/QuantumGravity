import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourSide
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourSplit

/-! Comparison of the diagonal boundary flow with the slab flow. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C B d : ℝ}

/-- On a band inside a full boundary window, the two adjacent slab comparisons
bound the difference between the diagonal and the installed slab action. -/
theorem newton_colour_boundary (bounds : NewtonColourBounds c C d) (hd : 0 < d)
    (D : Blocks c s visible first stage K near T C B) (hB : 0 < B) (j : ℕ)
    (inside : newtonColourBand d 3 ⊆ rareReturn_outerDyadicBoundaryWindow B j)
    (formL : NewtonColourForm c (D.left j).generator d)
    (formR : NewtonColourForm c (D.right j).generator d)
    (form₀ : NewtonColourForm c (D.slab j).generator d)
    (form₁ : NewtonColourForm c (D.slab (j + 1)).generator d)
    {t : ℝ} (ht : |t| ≤ c.hbar⁻¹)
    (U : Unitary completedHilbert completedHilbert)
    (applySlab : ∀ i (w : completedHilbert.E),
      U ((base c).F.energy.P (rareReturn_outerDyadicSlab B i) w) =
        (D.slab i).flow t ((base c).F.energy.P (rareReturn_outerDyadicSlab B i) w))
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d 2) v = v)
    (hn : finiteCount (base c) ⌈d^8⌉₊ v) :
    ‖D.diagonal j t v - U v‖ ≤ 2 * (d^8)⁻¹ * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let w₀ : completedHilbert.E := E.P (I j) v
  let w₁ : completedHilbert.E := E.P (I (j + 1)) v
  have hI (i : ℕ) : MeasurableSet (I i) := (rareReturn_outerDyadicSlab_laws hB).1 i
  have hJ : MeasurableSet (J j) := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  have hSplit : v = w₀ + w₁ :=
    newton_colour_split_boundary E hB j (newton_colour_support hd hJ inside hv)
  have agree (i : ℕ) :
      newtonColourBand d 3 ∩ (J j ∩ I i) = newtonColourBand d 3 ∩ I i := by
    rw [← inter_assoc, inter_eq_left.mpr inside]
  obtain ⟨hw₀, hn₀, hSide₀, hN₀⟩ := newton_colour_project hd (hI j) hJ inside hv hn
  obtain ⟨hw₁, hn₁, hSide₁, hN₁⟩ := newton_colour_project hd (hI (j + 1)) hJ inside hv hn
  have hLeft : ‖D.diagonal j t w₀ - U w₀‖ ≤ (d^8)⁻¹ * ‖v‖ := by
    have hFix : E.P (J j ∩ I j) w₀ = w₀ := by
      rw [inter_comm (J j) (I j)]
      exact hSide₀
    rw [newton_colour_left D hB j t hFix,
      show U w₀ = (D.slab j).flow t w₀ from applySlab j v]
    exact (bounds.compare (D.left j) (D.slab j) (hJ.inter (hI j)) (hI j)
      formL form₀ (agree j) ht hw₀ hn₀).trans (mul_le_mul_of_nonneg_left hN₀ (by positivity))
  have hRight : ‖D.diagonal j t w₁ - U w₁‖ ≤ (d^8)⁻¹ * ‖v‖ := by
    have hFix : E.P (J j ∩ I (j + 1)) w₁ = w₁ := by
      rw [inter_comm (J j) (I (j + 1))]
      exact hSide₁
    rw [newton_colour_right D hB j t hFix,
      show U w₁ = (D.slab (j + 1)).flow t w₁ from applySlab (j + 1) v]
    exact (bounds.compare (D.right j) (D.slab (j + 1)) (hJ.inter (hI (j + 1))) (hI (j + 1))
      formR form₁ (agree (j + 1)) ht hw₁ hn₁).trans (mul_le_mul_of_nonneg_left hN₁ (by positivity))
  calc
    ‖D.diagonal j t v - U v‖ =
        ‖(D.diagonal j t w₀ - U w₀) + (D.diagonal j t w₁ - U w₁)‖ := by
      conv_lhs => rw [hSplit, map_add, map_add, add_sub_add_comm]
    _ ≤ ‖D.diagonal j t w₀ - U w₀‖ + ‖D.diagonal j t w₁ - U w₁‖ := norm_add_le _ _
    _ ≤ (d^8)⁻¹ * ‖v‖ + (d^8)⁻¹ * ‖v‖ := add_le_add hLeft hRight
    _ = 2 * (d^8)⁻¹ * ‖v‖ := by ring

end QG.Scalar.Laboratory
