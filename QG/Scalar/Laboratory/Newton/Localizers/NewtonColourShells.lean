import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourMotion
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourHiddenForm
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourPolarization

/-! The signed transfer test for the installed rows from the separate
unpolarized forms on one hidden carrier and one guarded difference. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide wide_borel)
open private narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private colour_bounded_congr_on_cut from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourPartition
open private boundedSmul from QG.Spectral.Continuous
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Test a single radius before the two window placements. The hidden
row is tested only on its own visible carrier. -/
def NewtonColourShellForms (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert) (d : ℝ) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ n : ℕ,
    let W := E.bounded (newtonColourWeight d σ)
    let M := c.hbar * d / 30000
    let R := newtonColourDifference c visible stage K H near (2*d) n
    (∀ j ∈ commonIndices c visible (128*(2*d)), ∀ u, finiteCount (base c) n u →
      E.P (Icc (d/4) (4*d)) u = u →
      outerVisibleCarrierProjection completedSectors c visible j stage u = u →
        |(⟪W u, W (K n j u)⟫_ℂ).im| ≤ M * ‖W u‖^2) ∧
    (∀ j ≥ first, d/16 ≤ c.mass * r j ∧ c.mass * r j ≤ 16*d →
      ∀ u, E.P (Icc (d/4) (4*d)) u = u → finiteCount (base c) n u →
        |(⟪W u, W (R j u)⟫_ℂ).im| ≤ M * ‖W u‖^2)

private theorem colour_large_windows (c : Constants) (s : Schedule) (first : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∃ I : Finset ℕ, I.card ≤ 14 ∧
      (∀ j ∈ I, first ≤ j ∧ d/16 ≤ c.mass * r j ∧ c.mass * r j ≤ 16*d) ∧
      ∀ j ∉ I, ∀ e ∈ Icc (d/4) (4*d), narrow c s j e = 0 ∧ wide c j e = 0 := by
  obtain ⟨d₀, windows⟩ := eventually_atTop.mp (newton_colour_windows c s first)
  filter_upwards [eventually_ge_atTop (2*d₀), eventually_ge_atTop (0:ℝ)] with d h hd
  obtain ⟨I,hI,hIm,hIf,lo⟩ := windows (d/2) (by linarith)
  obtain ⟨J,hJ,hJm,hJf,hi⟩ := windows (2*d) (by linarith)
  refine ⟨I ∪ J,(Finset.card_union_le _ _).trans (by omega),?_,?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨a,b⟩ := (hIm j).mp hj
      exact ⟨hIf j hj,by linarith,by linarith⟩
    · obtain ⟨a,b⟩ := (hJm j).mp hj
      exact ⟨hJf j hj,by linarith,by linarith⟩
  · intro j hj e he
    rcases le_total e d with hle | hge
    · exact (lo e ⟨by linarith only [he.1],by linarith only [hle]⟩).2 j
        (fun h => hj (Finset.mem_union_left _ h))
    · exact (hi e ⟨by linarith only [hge],by linarith only [he.2]⟩).2 j
        (fun h => hj (Finset.mem_union_right _ h))

/-- Orthogonal carriers cost one local bound. The two window
orientations together cost one more per comparable dyad. -/
theorem newton_colour_shells (c : Constants) (s : Schedule) (first : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ {visible : ℕ} {stage : ℕ → ℕ} {K H : ℕ → ℕ → Op completedHilbert}
      {near : ℕ → Op completedHilbert},
      NewtonColourShellForms c visible first stage K H near d →
        NewtonColourRawForm c s visible first stage K H near d := by
  filter_upwards [colour_large_windows c s first, eventually_gt_atTop (0:ℝ)] with d windows hd
  intro visible stage K H near h σ hσ W n v hv he
  obtain ⟨I,hCard,hI,hOff⟩ := windows
  obtain ⟨common,guard⟩ := h σ hσ n
  let E : Spectrum completedHilbert := (base c).F.energy
  let M := c.hbar * d / 30000
  let R := newtonColourDifference c visible stage K H near (2*d) n
  let T := newtonColourVisible c visible stage K (2*d) n
  let Y (j : ℕ) := polarized c s j (R j)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg c.quantum.le hd.le) (by norm_num)
  have hBound : boundedEnergy (base c) (2*(2*d)) v :=
    (congrArg (E.P (Iic (2*(2*d)))) he.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Iic
        (show Icc (d/4) (4*d) ⊆ Iic (2*(2*d)) from fun _ h => h.2.trans_eq (by ring)) v).trans he)
  have zero {g : ℝ → ℂ} (hg : IsBoundedBorel g) (hz : EqOn g 0 (Icc (d/4) (4*d))) :
      E.bounded g v = 0 := by
    refine (congrArg (E.bounded g) he.symm).trans
      ((colour_bounded_congr_on_cut E measurableSet_Icc hg (bbConst 0) hz v).trans ?_)
    change E.bounded (0 : ℝ → ℂ) (E.P (Icc (d/4) (4*d)) v) = 0
    simpa only [zero_smul] using boundedSmul E 0 bbOne (E.P (Icc (d/4) (4*d)) v)
  have hSum : newtonColourRaw c s visible first stage K H near n v = T v + ∑ j ∈ I, Y j v := by
    refine newton_colour_finite (by positivity : 0 < 2*d) hBound I
      (fun j hj => ⟨(hI j hj).1,(hI j hj).2.2.trans_eq (by ring)⟩) ?_
    intro j hj
    refine ⟨zero (narrowSquare_borel c s j) ?_,zero (wide_borel c j) ?_⟩
    · intro e h
      change narrow c s j e * narrow c s j e = 0
      rw [(hOff j hj e h).1,zero_mul]
    · exact fun e h => (hOff j hj e h).2
  have hT : |(⟪W v, W (T v)⟫_ℂ).im| ≤ M * ‖W v‖^2 :=
    newton_colour_hidden_form c visible stage K _ n (σ := σ) hd hM common v hv he
  have hY (j : ℕ) (hj : j ∈ I) : |(⟪W v, W (Y j v)⟫_ℂ).im| ≤ M * ‖W v‖^2 :=
    newton_colour_polarized c s j n (R j) (σ := σ) hd (guard j (hI j hj).1 (hI j hj).2) he hv
  rw [hSum, map_add, map_sum, inner_add_right, inner_sum, Complex.add_im, Complex.im_sum]
  refine (abs_add_le _ _).trans ((add_le_add hT ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hY))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ M * ‖W v‖^2 + 14 * (M * ‖W v‖^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity))
    _ = _ := by unfold M; ring

end QG.Scalar.Laboratory
