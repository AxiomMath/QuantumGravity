import QG.Scalar.Laboratory.Communication.Apertures.BandLoss

/-! Insertion and contraction at a fixed date on the laboratory band. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {j : ℕ}
  {T : x.H.E →L[ℂ] FrameSpace x.H} {a : ℝ}
  {u z : ℕ → Forty → x.H.E}

/-- A low row commutes through the adjoint read with the same signed phase. -/
theorem BandReader.bandLift_insert (hT : BandReader x S j T) {R : Op x.H}
    (hR : BandCommutes S (lowRegion x) R) (hu : ∀ i, MemLp (u i) 2 volume) (i : ℕ) :
    R (bandLift T a j hu i) =
      bandLift T a j (fun i => R.comp_memLp' (hu i)) i := by
  have hLp : R.compLp ((hu i).toLp (u i)) =
      (R.comp_memLp' (hu i)).toLp (R ∘ u i) := by
    apply Lp.ext
    filter_upwards [R.coeFn_compLp ((hu i).toLp (u i)), (hu i).coeFn_toLp,
      (R.comp_memLp' (hu i)).coeFn_toLp] with X hRlp huX hzX
    rw [hRlp, huX, hzX, Function.comp_apply]
  simp only [bandLift, map_smul, hT.insert hR, hLp]

/-- The squared discrepancy between two lifts at one date costs at most the
Lebesgue square discrepancy of the original position sections. -/
theorem BandReader.bandLift_centreColumnError_le (hT : BandReader x S j T)
    (hu : ∀ i, MemLp (u i) 2 volume) (hz : ∀ i, MemLp (z i) 2 volume) :
    centreColumnError (bandLift T a j hu) (bandLift T a j hz) ≤
      ∑' i, sectionMass (u i - z i) := by
  unfold centreColumnError
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [sectionMass_eq ((hu i).sub (hz i)), MemLp.toLp_sub (hu i) (hz i)]
  simp only [bandLift, ← smul_sub, norm_smul, cis,
    Complex.norm_exp_I_mul_ofReal, one_mul, ← map_sub]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (hT.adjoint_bound _) 2)

end QG.Scalar.Measurements.Laboratory
