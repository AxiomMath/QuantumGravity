import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInstalled

/-! An interval chosen uniformly for the inverse installed colour comparison. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- The same registered slab or full boundary window serves every
installed colour with the given base and price. -/
theorem opening_square_installed (c : Constants) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) :
    ∀ᶠ d : ℝ in atTop,
    ∃ A : Set ℝ, MeasurableSet A ∧ newtonColourBand d 4 ⊆ A ∧ A ⊆ Icc (d/4) (4*d) ∧
      ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
        {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
        {V : Unitary completedHilbert completedHilbert},
        Installed c s visible first stage K near T C B V →
        NewtonColourRows c s visible first stage K near T d →
        ∃ F : Interval c s visible first stage K near T C A,
          ∀ v : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 1) v = v →
          finiteCount (base c) ⌈d^4⌉₊ v →
          let t := -1 / c.hbar
          ‖V.symm v - F.flow (-t) v‖ ≤ 4 * (d^8)⁻¹ * ‖v‖ := by
  let t := -1 / c.hbar
  have ht : |t| ≤ c.hbar⁻¹ := by
    simp only [t, abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div, le_refl]
  have ht' : |-t| ≤ c.hbar⁻¹ := by rwa [abs_neg]
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  filter_upwards [newton_colour_interval c hC, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * B)] with d bounds hd hLarge
  have hd₀ := zero_lt_one.trans_le hd
  have sub := newton_colour_mono hd₀ (by norm_num : (3 : ℝ) ≤ 4)
  rcases newton_colour_cover hB hLarge with ⟨j, inside, hFull, h₀, h₁⟩ |
    ⟨j, inside, hSlab, h₀, h₁⟩
  · refine ⟨_, hJ j, inside, hFull, ?_⟩
    intro s visible first stage K near T V installed rows
    obtain ⟨D, G, U, X, hU, rfl, hGraph, _, hOn⟩ := installed
    have hIn := sub.trans inside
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
    refine ⟨D.full j, ?_⟩
    intro v hv hn
    exact (bounds.both hd (D.full j) hForm ht' (X.trans (U t)).symm
      (fun w hw hwN => (newton_colour_cancel D hB j hU X (hOn j)
        (newton_colour_support hd₀ (hJ j) hIn hw)).trans_le (diagonal hw hwN)) hv hn).1
  · refine ⟨_, hI (j+1), inside, hSlab, ?_⟩
    intro s visible first stage K near T V installed rows
    obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := installed
    have hIn := sub.trans inside
    have hForm := rows.form hd₀ (D.slab (j+1)) (hI (j+1)) hSlab
    have right := rows.form hd₀ (D.right j) ((hJ j).inter (hI (j+1)))
      (inter_subset_left.trans h₀)
    have left := rows.form hd₀ (D.left (j+1)) ((hJ (j+1)).inter (hI (j+1)))
      (inter_subset_left.trans h₁)
    refine ⟨D.slab (j+1), ?_⟩
    intro v hv hn
    refine (bounds.both hd _ hForm ht _ ?_ hv hn).2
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

end QG.Scalar.Dynamics.Einstein
