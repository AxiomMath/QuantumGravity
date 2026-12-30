import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourSide
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourSplit
import QG.Scalar.Integration.LocalTests.RegisteredColourInstallation

/-! The boundary correction on a Newton band contained in one slab. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private stone_add stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C B d : ℝ}

private theorem boundary_defect_norm (D : Blocks c s visible first stage K near T C B)
    (hB : 0 < B) (j : ℕ) (t : ℝ) (w : completedHilbert.E) :
    ‖D.boundary j t w - w‖ = ‖(D.full j).flow t w - D.diagonal j t w‖ := by
  obtain ⟨_, hStone, _⟩ := D.diagonal_laws hB j
  have hCancel : D.diagonal j (-t) (D.diagonal j t w) = w := by
    rw [stone_add hStone, neg_add_cancel, stone_zero hStone]
  change ‖D.diagonal j (-t) ((D.full j).flow t w) - w‖ = _
  calc
    _ = ‖D.diagonal j (-t) ((D.full j).flow t w) -
        D.diagonal j (-t) (D.diagonal j t w)‖ := by rw [hCancel]
    _ = _ := by rw [← map_sub, (D.diagonal j (-t)).norm_map]

/-- On a Newton band contained in one slab, only its two adjacent windows
contribute to the boundary correction. Each contributes one comparison error. -/
theorem newton_colour_interior (bounds : NewtonColourBounds c C d) (hd : 0 < d)
    (D : Blocks c s visible first stage K near T C B) (hB : 0 < B) (j : ℕ)
    (inside : newtonColourBand d 3 ⊆ rareReturn_outerDyadicSlab B (j + 1))
    (form₀ : NewtonColourForm c (D.full j).generator d)
    (form₁ : NewtonColourForm c (D.full (j + 1)).generator d)
    (formR : NewtonColourForm c (D.right j).generator d)
    (formL : NewtonColourForm c (D.left (j + 1)).generator d)
    {t : ℝ} (ht : |t| ≤ c.hbar⁻¹) (X : Unitary completedHilbert completedHilbert)
    (hOff : ∀ w : completedHilbert.E,
      let E : Spectrum completedHilbert := (base c).F.energy
      let off := (⋃ i, rareReturn_outerDyadicBoundaryWindow B i)ᶜ
      X (E.P off w) = E.P off w)
    (hOn : ∀ i (w : completedHilbert.E),
      let E : Spectrum completedHilbert := (base c).F.energy
      let A := rareReturn_outerDyadicBoundaryWindow B i
      X (E.P A w) = D.boundary i t (E.P A w))
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d 2) v = v)
    (hn : finiteCount (base c) ⌈d^8⌉₊ v) : ‖X v - v‖ ≤ 2 * (d^8)⁻¹ * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let w₀ := E.P (J j) v
  let w₁ := E.P (J (j + 1)) v
  let wOff := E.P (⋃ i, J i)ᶜ v
  have hI := (rareReturn_outerDyadicSlab_laws hB).1 (j + 1)
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hAgree (i : ℕ) : newtonColourBand d 3 ∩ J i =
      newtonColourBand d 3 ∩ (J i ∩ I (j + 1)) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2, inside hx.1⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
  have hSlab := newton_colour_support hd hI inside hv
  have hSplit : v = w₀ + w₁ + wOff := newton_colour_split_slab E hB j hSlab
  obtain ⟨hE₀, hN₀, hSide₀, hNorm₀⟩ := newton_colour_project hd (hJ j) hI inside hv hn
  obtain ⟨hE₁, hN₁, hSide₁, hNorm₁⟩ := newton_colour_project hd (hJ (j + 1)) hI inside hv hn
  have hErr₀ : ‖X w₀ - w₀‖ ≤ (d^8)⁻¹ * ‖v‖ := by
    have h := bounds.compare (D.full j) (D.right j) (hJ j) ((hJ j).inter hI)
      form₀ formR (hAgree j) ht hE₀ hN₀
    rw [show X w₀ = D.boundary j t w₀ from hOn j v, boundary_defect_norm D hB j t w₀,
      newton_colour_right D hB j t hSide₀]
    exact h.trans (mul_le_mul_of_nonneg_left hNorm₀ (by positivity))
  have hErr₁ : ‖X w₁ - w₁‖ ≤ (d^8)⁻¹ * ‖v‖ := by
    have h := bounds.compare (D.full (j + 1)) (D.left (j + 1)) (hJ (j + 1))
      ((hJ (j + 1)).inter hI) form₁ formL (hAgree (j + 1)) ht hE₁ hN₁
    rw [show X w₁ = D.boundary (j + 1) t w₁ from hOn (j + 1) v,
      boundary_defect_norm D hB (j + 1) t w₁, newton_colour_left D hB (j + 1) t hSide₁]
    exact h.trans (mul_le_mul_of_nonneg_left hNorm₁ (by positivity))
  have hFix : X wOff = wOff := hOff v
  have hDiff : X v - v = (X w₀ - w₀) + (X w₁ - w₁) := by
    calc
      _ = X (w₀ + w₁ + wOff) - (w₀ + w₁ + wOff) := congrArg (fun w => X w - w) hSplit
      _ = _ := by rw [map_add, map_add, hFix]; abel
  rw [hDiff]
  exact (norm_add_le _ _).trans ((add_le_add hErr₀ hErr₁).trans_eq (by ring))

end QG.Scalar.Laboratory
