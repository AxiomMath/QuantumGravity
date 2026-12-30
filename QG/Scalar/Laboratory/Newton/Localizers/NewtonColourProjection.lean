import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval

/-! Splitting a Newton band by an adjacent interval preserves both
cutoffs, including the common endpoint of the two projections. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition
open Scattering.RadialRegistration (base)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false

variable {c : Constants} {d : ℝ} {A B : Set ℝ} {v : completedHilbert.E}

theorem newton_colour_mono (hd : 0 < d) {a b : ℝ} (h : a ≤ b) :
    newtonColourBand d a ⊆ newtonColourBand d b :=
  Icc_subset_Icc (sub_le_sub_left (mul_le_mul_of_nonneg_right h (by positivity)) _)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity)))

theorem newton_colour_support (hd : 0 < d) (hB : MeasurableSet B)
    (h : newtonColourBand d 3 ⊆ B)
    (hv : (base c).F.energy.P (newtonColourBand d 2) v = v) :
    (base c).F.energy.P B v = v := by
  have hfix := outer_projection_of_subset (base c).F.energy measurableSet_Icc hB
    ((newton_colour_mono hd (show (2 : ℝ) ≤ 3 by norm_num)).trans h) v
  unfold newtonColourBand at hv
  rwa [hv] at hfix

theorem newton_colour_project (hd : 0 < d) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : newtonColourBand d 3 ⊆ B)
    (hv : (base c).F.energy.P (newtonColourBand d 2) v = v)
    (hn : finiteCount (base c) ⌈d^8⌉₊ v) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let w := E.P A v
    E.P (newtonColourBand d 2) w = w ∧ finiteCount (base c) ⌈d^8⌉₊ w ∧
      E.P (A ∩ B) w = w ∧ ‖w‖ ≤ ‖v‖ := by
  intro E w
  let I := newtonColourBand d 2
  have hI : MeasurableSet I := measurableSet_Icc
  have hSub : I ⊆ B := (newton_colour_mono hd (by norm_num : (2 : ℝ) ≤ 3)).trans h
  have he : E.P (A ∩ I) v = w :=
    (DFunLike.congr_fun (E.inter _ _ hA hI) v).trans (congrArg (E.P A) hv)
  refine ⟨?_,outer_energy_project_finiteCount hA hn,?_,(fromSpectral E).toEvents.contract hA v⟩
  · rw [← he]
    exact outer_projection_of_subset E (hA.inter hI) hI inter_subset_right _
  · rw [← he]
    exact outer_projection_of_subset E (hA.inter hI) (hA.inter hB)
      (inter_subset_inter Subset.rfl hSub) _

end QG.Scalar.Laboratory
