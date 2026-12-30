import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadSlab
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInstalled

/-! Two-sided physical slab replacement from the comparison on overlapping energy intervals. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open private colour_replace from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInverse
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C B d ε : ℝ}
    {V : Unitary completedHilbert completedHilbert}

private theorem broad_slab_both (hd : 0 < d) (hε : 0 ≤ ε) {A : Set ℝ}
    (D : Interval c s visible first stage K near T C A) {t : ℝ}
    (U : Unitary completedHilbert completedHilbert)
    (direct : ∀ w : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 2) w = w →
      ‖U w - D.flow t w‖ ≤ 2*ε*‖w‖)
    (v : completedHilbert.E) (hv : (base c).F.energy.P (newtonColourBand d 1) v = v)
    (hLeak : let E : Spectrum completedHilbert := (base c).F.energy
      ‖D.flow (-t) v - E.P (newtonColourBand d 2) (D.flow (-t) v)‖
      ≤ ε*‖v‖) :
    ‖U v - D.flow t v‖ ≤ 4*ε*‖v‖ ∧
    ‖U.symm v - D.flow (-t) v‖ ≤ 4*ε*‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := newtonColourBand d 2
  have hI : MeasurableSet I := measurableSet_Icc
  have hv' : E.P I v = v := (congrArg (E.P I) hv.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc hI
      (newton_colour_mono hd (by norm_num)) v).trans hv)
  refine ⟨(direct v hv').trans (by gcongr; norm_num),?_⟩
  let u := D.flow (-t) v
  let w := E.P I u
  have hw : E.P I w = w := outer_projection_of_subset E hI hI Subset.rfl _
  have hNorm : ‖w‖ ≤ ‖v‖ := ((fromSpectral E).toEvents.contract hI u).trans_eq
    ((D.flow (-t)).norm_map v)
  have he : D.flow t u = v := by
    unfold u
    rw [← D.inverse,LinearIsometryEquiv.apply_symm_apply]
  rw [← U.norm_map,map_sub,U.apply_symm_apply,norm_sub_rev]
  calc
    _ = ‖U u - D.flow t u‖ := by rw [he]
    _ ≤ 2*‖u-w‖ + ‖U w - D.flow t w‖ := colour_replace U (D.flow t) u w
    _ ≤ 2*(ε*‖v‖) + 2*ε*‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hLeak (by norm_num))
        ((direct w hw).trans (mul_le_mul_of_nonneg_left hNorm (by positivity)))
    _ = _ := by ring

/-- One actual interval at the given centre works simultaneously
for both signs and every column supported in the first band. -/
theorem broad_slab_restore (installed : Installed c s visible first stage K near T C B V)
    (hB : 0 < B) (hd : 4*B ≤ d) (hε : 0 ≤ ε)
    (compare : BroadSlabComparison c s visible first stage K near T C d ε)
    (leak : ∀ {A : Set ℝ} (D : Interval c s visible first stage K near T C A),
      MeasurableSet A → A ⊆ Icc (d/4) (4*d) →
      ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ → ∀ v : completedHilbert.E,
        (base c).F.energy.P (newtonColourBand d 1) v = v →
        let E : Spectrum completedHilbert := (base c).F.energy
        ‖D.flow t v - E.P (newtonColourBand d 2) (D.flow t v)‖ ≤ ε*‖v‖) :
    ∃ (A : Set ℝ) (F : Interval c s visible first stage K near T C A),
      MeasurableSet A ∧ newtonColourBand d 4 ⊆ A ∧ A ⊆ Icc (d/4) (4*d) ∧
      ∀ v : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 1) v = v →
        let t := -1 / c.hbar
        ‖V v - F.flow t v‖ ≤ 4*ε*‖v‖ ∧ ‖V.symm v - F.flow (-t) v‖ ≤ 4*ε*‖v‖ := by
  obtain ⟨D,G,U,X,hU,rfl,hGraph,hOff,hOn⟩ := installed
  let t := -1 / c.hbar
  have ht : |t| ≤ c.hbar⁻¹ := by
    simp only [t,abs_div,abs_neg,abs_one,abs_of_pos c.quantum,one_div,le_refl]
  have ht' : |-t| ≤ c.hbar⁻¹ := by rwa [abs_neg]
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hd₀ : 0 < d := (by positivity : (0:ℝ) < 4*B).trans_le hd
  have sub := newton_colour_mono hd₀ (by norm_num : (3:ℝ) ≤ 4)
  rcases newton_colour_cover hB hd with ⟨j,inside,hFull,_,_⟩ | ⟨j,inside,hSlab,h₀,h₁⟩
  · have hIn := sub.trans inside
    refine ⟨_,D.full j,hJ j,inside,hFull,?_⟩
    intro v hv
    have both := broad_slab_both hd₀ hε (D.full j) (t := -t) (X.trans (U t)).symm
      (fun w hw => (newton_colour_cancel D hB j hU X (hOn j)
        (newton_colour_support hd₀ (hJ j) hIn hw)).trans_le
          (broad_slab_boundary compare hd₀ hε D hB j inside hFull ht' (U (-t))
            (D.slab_apply hB hU hGraph (-t)) hw))
      v hv (leak _ (hJ j) hFull (by rwa [abs_neg]) _ hv)
    rw [neg_neg] at both
    exact both.symm
  · have hIn := sub.trans inside
    refine ⟨_,D.slab (j+1),hI (j+1),inside,hSlab,?_⟩
    intro v hv
    refine broad_slab_both hd₀ hε _ _ ?_ v hv (leak _ (hI (j+1)) hSlab ht' _ hv)
    intro w hw
    have fix := newton_colour_support hd₀ (hI (j+1)) hIn hw
    have hApply : U t w = (D.slab (j+1)).flow t w :=
      (congrArg (U t) fix.symm).trans ((D.slab_apply hB hU hGraph t (j+1) w).trans
        (congrArg ((D.slab (j+1)).flow t) fix))
    change ‖U t (X w) - (D.slab (j+1)).flow t w‖ ≤ _
    rw [← hApply,← map_sub,LinearIsometryEquiv.norm_map]
    exact broad_slab_interior compare hd₀ hε D hB j inside h₀ h₁ ht X hOff hOn hw

end QG.Scalar.Dynamics.Radiation
