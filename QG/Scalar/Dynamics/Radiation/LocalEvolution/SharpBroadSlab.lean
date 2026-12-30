import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterior

/-! Adjacent interval comparisons on the laboratory energy band, with
no occupation bound on the input. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newton_colour_mono newton_colour_split_boundary
  newton_colour_split_slab newton_colour_left newton_colour_right)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private boundary_defect_norm from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterior

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The flows of measurable intervals that agree on band four are close
on band two when the first interval lies in the laboratory energy window. -/
def BroadSlabComparison (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert) (C d ε : ℝ) : Prop :=
  ∀ {A B : Set ℝ} (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T C B),
    MeasurableSet A → MeasurableSet B → A ⊆ Icc (d/4) (4*d) →
    newtonColourBand d 4 ∩ A = newtonColourBand d 4 ∩ B →
    ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ → ∀ {v : completedHilbert.E},
      (base c).F.energy.P (newtonColourBand d 2) v = v →
      ‖D.flow t v - F.flow t v‖ ≤ ε*‖v‖

private theorem broad_slab_project (E : Spectrum completedHilbert) {A B : Set ℝ} {d : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (inside : newtonColourBand d 2 ⊆ B)
    {v : completedHilbert.E} (hv : E.P (newtonColourBand d 2) v = v) :
    let w := E.P A v
    E.P (newtonColourBand d 2) w = w ∧ E.P (A ∩ B) w = w ∧ ‖w‖ ≤ ‖v‖ := by
  intro w
  let I := newtonColourBand d 2
  have hI : MeasurableSet I := measurableSet_Icc
  have hProjected : E.P (A ∩ I) v = w :=
    (DFunLike.congr_fun (E.inter _ _ hA hI) v).trans (congrArg (E.P A) hv)
  refine ⟨?_, ?_, (fromSpectral E).toEvents.contract hA v⟩
  · rw [← hProjected]
    exact outer_projection_of_subset E (hA.inter hI) hI inter_subset_right v
  · rw [← hProjected]
    exact outer_projection_of_subset E (hA.inter hI) (hA.inter hB)
      (inter_subset_inter Subset.rfl inside) v

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C B d ε : ℝ}

/-- On a band inside one boundary window, the diagonal boundary action
and the installed slab action differ by at most the sum of the two side errors. -/
theorem broad_slab_boundary (hCompare : BroadSlabComparison c s visible first stage K near T C d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (D : Blocks c s visible first stage K near T C B)
    (hB : 0 < B) (j : ℕ)
    (inside : newtonColourBand d 4 ⊆ rareReturn_outerDyadicBoundaryWindow B j)
    (hWindow : rareReturn_outerDyadicBoundaryWindow B j ⊆ Icc (d/4) (4*d))
    {t : ℝ} (ht : |t| ≤ c.hbar⁻¹) (U : Unitary completedHilbert completedHilbert)
    (applySlab : ∀ i (w : completedHilbert.E),
      U ((base c).F.energy.P (rareReturn_outerDyadicSlab B i) w) =
        (D.slab i).flow t ((base c).F.energy.P (rareReturn_outerDyadicSlab B i) w))
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d 2) v = v) :
    ‖D.diagonal j t v - U v‖ ≤ 2*ε*‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let w₀ := E.P (I j) v
  let w₁ := E.P (I (j + 1)) v
  have hI (i : ℕ) : MeasurableSet (I i) := (rareReturn_outerDyadicSlab_laws hB).1 i
  have hJ : MeasurableSet (J j) := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  have hBand := (newton_colour_mono hd (by norm_num : (2 : ℝ) ≤ 4)).trans inside
  have hFix : E.P (J j) v = v :=
    (congrArg (E.P (J j)) hv.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc hJ hBand v).trans hv)
  have hSplit : v = w₀ + w₁ := newton_colour_split_boundary E hB j hFix
  have hAgree (i : ℕ) :
      newtonColourBand d 4 ∩ (J j ∩ I i) = newtonColourBand d 4 ∩ I i := by
    rw [← inter_assoc, inter_eq_left.mpr inside]
  obtain ⟨hw₀, hSide₀, hNorm₀⟩ := broad_slab_project E (hI j) hJ hBand hv
  obtain ⟨hw₁, hSide₁, hNorm₁⟩ := broad_slab_project E (hI (j + 1)) hJ hBand hv
  have hLeft : ‖D.diagonal j t w₀ - U w₀‖ ≤ ε*‖v‖ := by
    have hSide : E.P (J j ∩ I j) w₀ = w₀ := by
      rw [inter_comm (J j) (I j)]
      exact hSide₀
    rw [newton_colour_left D hB j t hSide,
      show U w₀ = (D.slab j).flow t w₀ from applySlab j v]
    exact (hCompare (D.left j) (D.slab j) (hJ.inter (hI j)) (hI j)
      (inter_subset_left.trans hWindow) (hAgree j) ht hw₀).trans
        (mul_le_mul_of_nonneg_left hNorm₀ hε)
  have hRight : ‖D.diagonal j t w₁ - U w₁‖ ≤ ε*‖v‖ := by
    have hSide : E.P (J j ∩ I (j + 1)) w₁ = w₁ := by
      rw [inter_comm (J j) (I (j + 1))]
      exact hSide₁
    rw [newton_colour_right D hB j t hSide,
      show U w₁ = (D.slab (j + 1)).flow t w₁ from applySlab (j + 1) v]
    exact (hCompare (D.right j) (D.slab (j + 1)) (hJ.inter (hI (j + 1))) (hI (j + 1))
      (inter_subset_left.trans hWindow) (hAgree (j + 1)) ht hw₁).trans
        (mul_le_mul_of_nonneg_left hNorm₁ hε)
  calc
    ‖D.diagonal j t v - U v‖ =
        ‖(D.diagonal j t w₀ - U w₀) + (D.diagonal j t w₁ - U w₁)‖ := by
      conv_lhs => rw [hSplit, map_add, map_add, add_sub_add_comm]
    _ ≤ ‖D.diagonal j t w₀ - U w₀‖ + ‖D.diagonal j t w₁ - U w₁‖ := norm_add_le _ _
    _ ≤ ε*‖v‖ + ε*‖v‖ := add_le_add hLeft hRight
    _ = 2*ε*‖v‖ := by ring

/-- Inside a noninitial slab, the installed boundary correction is
the identity up to the two adjacent interval comparison errors. -/
theorem broad_slab_interior (hCompare : BroadSlabComparison c s visible first stage K near T C d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (D : Blocks c s visible first stage K near T C B)
    (hB : 0 < B) (j : ℕ)
    (inside : newtonColourBand d 4 ⊆ rareReturn_outerDyadicSlab B (j + 1))
    (hWindow₀ : rareReturn_outerDyadicBoundaryWindow B j ⊆ Icc (d/4) (4*d))
    (hWindow₁ : rareReturn_outerDyadicBoundaryWindow B (j + 1) ⊆ Icc (d/4) (4*d))
    {t : ℝ} (ht : |t| ≤ c.hbar⁻¹) (X : Unitary completedHilbert completedHilbert)
    (hOff : ∀ w : completedHilbert.E,
      let E : Spectrum completedHilbert := (base c).F.energy
      let off := (⋃ i, rareReturn_outerDyadicBoundaryWindow B i)ᶜ
      X (E.P off w) = E.P off w)
    (hOn : ∀ i (w : completedHilbert.E),
      let E : Spectrum completedHilbert := (base c).F.energy
      let A := rareReturn_outerDyadicBoundaryWindow B i
      X (E.P A w) = D.boundary i t (E.P A w))
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d 2) v = v) :
    ‖X v - v‖ ≤ 2*ε*‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let w₀ := E.P (J j) v
  let w₁ := E.P (J (j + 1)) v
  let wOff := E.P (⋃ i, J i)ᶜ v
  have hI := (rareReturn_outerDyadicSlab_laws hB).1 (j + 1)
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hBand := (newton_colour_mono hd (by norm_num : (2 : ℝ) ≤ 4)).trans inside
  have hSlab : E.P (I (j + 1)) v = v :=
    (congrArg (E.P (I (j + 1))) hv.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc hI hBand v).trans hv)
  have hSplit : v = w₀ + w₁ + wOff := newton_colour_split_slab E hB j hSlab
  have hAgree (i : ℕ) : newtonColourBand d 4 ∩ J i =
      newtonColourBand d 4 ∩ (J i ∩ I (j + 1)) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2, inside hx.1⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
  obtain ⟨hE₀, hSide₀, hNorm₀⟩ := broad_slab_project E (hJ j) hI hBand hv
  obtain ⟨hE₁, hSide₁, hNorm₁⟩ := broad_slab_project E (hJ (j + 1)) hI hBand hv
  have hErr₀ : ‖X w₀ - w₀‖ ≤ ε*‖v‖ := by
    have h := hCompare (D.full j) (D.right j) (hJ j) ((hJ j).inter hI)
      hWindow₀ (hAgree j) ht hE₀
    rw [show X w₀ = D.boundary j t w₀ from hOn j v, boundary_defect_norm D hB j t w₀,
      newton_colour_right D hB j t hSide₀]
    exact h.trans (mul_le_mul_of_nonneg_left hNorm₀ hε)
  have hErr₁ : ‖X w₁ - w₁‖ ≤ ε*‖v‖ := by
    have h := hCompare (D.full (j + 1)) (D.left (j + 1)) (hJ (j + 1))
      ((hJ (j + 1)).inter hI) hWindow₁ (hAgree (j + 1)) ht hE₁
    rw [show X w₁ = D.boundary (j + 1) t w₁ from hOn (j + 1) v,
      boundary_defect_norm D hB (j + 1) t w₁, newton_colour_left D hB (j + 1) t hSide₁]
    exact h.trans (mul_le_mul_of_nonneg_left hNorm₁ hε)
  have hFix : X wOff = wOff := hOff v
  have hDiff : X v - v = (X w₀ - w₀) + (X w₁ - w₁) := by
    calc
      _ = X (w₀ + w₁ + wOff) - (w₀ + w₁ + wOff) := congrArg (fun w => X w - w) hSplit
      _ = _ := by rw [map_add, map_add, hFix]; abel
  rw [hDiff]
  exact (norm_add_le _ _).trans ((add_le_add hErr₀ hErr₁).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation
