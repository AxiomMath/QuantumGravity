import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourBoundary
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterior
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInverse
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRows

/-! `sp:I:qu:slab-op` and `sp:I:qu:slab-error` on the Newton bands. At a boundary use the
inverse comparison first. In the interior use the direct comparison first. Both give the
same two signs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- The reference group is one of the actual closed interval groups.
Choose it once for the whole band, including both signs. -/
theorem newton_colour_installed (installed : Installed c s visible first stage K near T C B V)
    (hC : 0 ≤ C) (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop, NewtonColourRows c s visible first stage K near T d →
      ∃ (A : Set ℝ) (F : Interval c s visible first stage K near T C A),
        MeasurableSet A ∧ newtonColourBand d 4 ⊆ A ∧ A ⊆ Icc (d/4) (4*d) ∧
        ∀ v : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 1) v = v →
        finiteCount (base c) ⌈d^4⌉₊ v →
        let t := -1 / c.hbar
        ‖V v - F.flow t v‖ ≤ 4 * (d^8)⁻¹ * ‖v‖ ∧
        ‖V.symm v - F.flow (-t) v‖ ≤ 4 * (d^8)⁻¹ * ‖v‖ := by
  obtain ⟨D,G,U,X,hU,rfl,hGraph,hOff,hOn⟩ := installed
  let t := -1 / c.hbar
  have ht : |t| ≤ c.hbar⁻¹ := by
    simp only [t, abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div, le_refl]
  have ht' : |-t| ≤ c.hbar⁻¹ := by rwa [abs_neg]
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  filter_upwards [newton_colour_interval c hC, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * B)] with d bounds hd hLarge rows
  have hd₀ := zero_lt_one.trans_le hd
  have sub := newton_colour_mono hd₀ (by norm_num : (3 : ℝ) ≤ 4)
  rcases newton_colour_cover hB hLarge with ⟨j,inside,hFull,h₀,h₁⟩ | ⟨j,inside,hSlab,h₀,h₁⟩
  · have hIn := sub.trans inside
    have hForm := rows.form hd₀ (D.full j) (hJ j) hFull
    have left := rows.form hd₀ (D.left j) ((hJ j).inter (hI j))
      (inter_subset_left.trans hFull)
    have right := rows.form hd₀ (D.right j) ((hJ j).inter (hI (j+1)))
      (inter_subset_left.trans hFull)
    have diagonal {w : completedHilbert.E}
        (hw : (base c).F.energy.P (newtonColourBand d 2) w = w)
        (hwN : finiteCount (base c) ⌈d^8⌉₊ w) :=
      newton_colour_boundary bounds hd₀ D hB j hIn left right
      (rows.form hd₀ (D.slab j) (hI j) h₀) (rows.form hd₀ (D.slab (j+1)) (hI (j+1)) h₁)
      ht' (U (-t)) (D.slab_apply hB hU hGraph (-t)) hw hwN
    refine ⟨_,D.full j,hJ j,inside,hFull,?_⟩
    intro v hv hn
    have both := bounds.both hd (D.full j) hForm ht' (X.trans (U t)).symm
      (fun w hw hwN => (newton_colour_cancel D hB j hU X (hOn j)
        (newton_colour_support hd₀ (hJ j) hIn hw)).trans_le (diagonal hw hwN)) hv hn
    rw [neg_neg] at both
    exact both.symm
  · have hIn := sub.trans inside
    have hForm := rows.form hd₀ (D.slab (j+1)) (hI (j+1)) hSlab
    have right := rows.form hd₀ (D.right j) ((hJ j).inter (hI (j+1)))
      (inter_subset_left.trans h₀)
    have left := rows.form hd₀ (D.left (j+1)) ((hJ (j+1)).inter (hI (j+1)))
      (inter_subset_left.trans h₁)
    refine ⟨_,D.slab (j+1),hI (j+1),inside,hSlab,?_⟩
    intro v hv hn
    refine bounds.both hd _ hForm ht _ ?_ hv hn
    intro w hw hwN
    have fix := newton_colour_support hd₀ (hI (j+1)) hIn hw
    have hApply : U t w = (D.slab (j+1)).flow t w :=
      (congrArg (U t) fix.symm).trans ((D.slab_apply hB hU hGraph t (j+1) w).trans
        (congrArg ((D.slab (j+1)).flow t) fix))
    change ‖U t (X w) - (D.slab (j+1)).flow t w‖ ≤ _
    rw [← hApply, ← map_sub, LinearIsometryEquiv.norm_map]
    exact newton_colour_interior bounds hd₀ D hB j hIn
      (rows.form hd₀ (D.full j) (hJ j) h₀)
      (rows.form hd₀ (D.full (j+1)) (hJ (j+1)) h₁) right left ht X hOff hOn hw hwN

end QG.Scalar.Laboratory
