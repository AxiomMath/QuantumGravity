import QG.Scalar.Integration.LocalTests.RegisteredRawColours
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRows

/-! The compressed colour differences of the original count-local rows. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Scalar.Laboratory (NewtonColourRows newtonColourSeries)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false

/-- The bounded extension retains the installed middle compression and
inherits any uniform bound on its finite-count rows. -/
theorem newton_colour_extension (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (K A : ℕ → ℕ → Op completedHilbert) (T : ℕ → Op completedHilbert)
    {C : ℝ} (hK : Hidden c visible K C) (hC : 0 ≤ C)
    (hRaw : Raw c visible first stage K A C) (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (hRead : ∀ j ≥ first, ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      let M := middle c visible stage j
      difference c visible stage T j v =
        M (A n j (M v) - ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0)) :
    ∃ T' : ℕ → Op completedHilbert, Difference c visible first stage T' (2 * C) ∧
      (∀ j ≥ first, difference c visible stage T' j = difference c visible stage T j) ∧
      ∀ j ≥ first, ∀ b ≥ (0 : ℝ),
        (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
          ‖middleRow c visible stage K A j n v‖ ≤ b * ‖v‖) →
        ‖difference c visible stage T' j‖ ≤ b := by
  obtain ⟨T', hT', hRead', _⟩ := exists_middleExtension c visible first stage K A hC hK
    hFirst hSelect hRaw.symmetric hRaw.step hRaw.motion hRaw.middleBound
  have hDense : Dense {v : completedHilbert.E | ∃ n, finiteCount (base c) n v} := by
    intro v
    let N := (base c).F.number
    refine mem_closure_of_tendsto (spectrum_Iic_tendsto N v) (Eventually.of_forall ?_)
    intro n
    refine ⟨n, ?_⟩
    change (N.P (Iic (n : ℝ)) * N.P (Iic (n : ℝ))) v = N.P (Iic (n : ℝ)) v
    rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  refine ⟨T', hT', ?_, ?_⟩
  · intro j hj
    ext v
    refine congrFun (Continuous.ext_on hDense
      (difference c visible stage T' j).continuous (difference c visible stage T j).continuous ?_) v
    rintro w ⟨n, hw⟩
    exact (hRead' j hj n w hw).trans (hRead j hj n w hw).symm
  · intro j hj b hb hRows
    apply (difference c visible stage T' j).opNorm_le_bound hb
    intro v
    have hClosed : IsClosed {w : completedHilbert.E |
        ‖difference c visible stage T' j w‖ ≤ b * ‖w‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hClosed (hDense v)
    rintro w ⟨n, hw⟩
    change ‖difference c visible stage T' j w‖ ≤ b * ‖w‖
    rw [(hRead' j hj n w hw).trans
      (middleRow_series c visible stage K A j (hSelect j hj) (hFirst.trans hj) n w).symm]
    exact hRows n w hw

/-- A change of representative preserving each active middle compression
preserves the weighted Newton row bound. -/
theorem newton_colour_rows_of_difference_eq {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert}
    {d : ℝ}
    (hEq : ∀ j ≥ first, difference c visible stage T' j = difference c visible stage T j)
    (hRows : NewtonColourRows c s visible first stage K near T' d) :
    NewtonColourRows c s visible first stage K near T d := by
  have hSeries (n : ℕ) (v : completedHilbert.E) :
      newtonColourSeries c s visible first stage K near T' n v =
        newtonColourSeries c s visible first stage K near T n v := by
    unfold newtonColourSeries
    congr 1
    apply tsum_congr
    intro j
    by_cases hj : first ≤ j
    · let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
      have hPlacement (w : completedHilbert.E) :=
        congrArg (fun z => P (near j z)) (DFunLike.congr_fun (hEq j hj) (near j (P w)))
      simp only [P, difference, mul_apply_eq_comp] at hPlacement
      simp only [ite_eq_left hj, subtractedTerm, hPlacement]
    · simp only [ite_eq_right hj]
  intro σ hσ W n v hv hBand
  rw [← hSeries n v]
  exact hRows σ hσ n v hv hBand

end QG.Scalar.Fields
