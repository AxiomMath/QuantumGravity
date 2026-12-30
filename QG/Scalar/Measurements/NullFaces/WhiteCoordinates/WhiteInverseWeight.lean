import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePrefixGraphs

/-! Remove one outgoing polynomial weight from a real white Riesz row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private whiteVal whiteWeighted_const whiteGraphWeight_measurable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

/-- The one-leg polynomial used to dominate the physical multiplier graph. -/
def resetRowWeight (p : Space3) : ℝ := 1 + ‖p‖

private theorem resetRowWeight_pos (p : Space3) : 0 < resetRowWeight p := by
  unfold resetRowWeight
  positivity

private theorem inverseRowSection (v : realFrameSpace) :
    RealSection (weightAmp (fun p => (resetRowWeight p)⁻¹) (frameRep v)) := by
  have hv := frameRep_real v
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · refine (hv.1.1 a).norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hm : Continuous (fun p : Space3 => (((resetRowWeight p)⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).inv₀
          (fun p => (resetRowWeight_pos p).ne'))
      exact AEStronglyMeasurable.mul
        (f := fun p : Space3 => (((resetRowWeight p)⁻¹ : ℝ) : ℂ))
        (g := fun p : Space3 => frameRep v p a) hm.aestronglyMeasurable
        (hv.1.1 a).aestronglyMeasurable
    · have h : (resetRowWeight p)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by unfold resetRowWeight; linarith [norm_nonneg p])
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (resetRowWeight_pos p).le)]
      exact mul_le_of_le_one_left (norm_nonneg _) h
  · filter_upwards [hv.1.2] with p hp
    simpa only [weightAmp, Complex.ofReal_inv] using screen_smul ((resetRowWeight p)⁻¹ : ℂ) hp
  · filter_upwards [hv.2] with p hp
    funext a
    simp only [realMate, weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      resetRowWeight, norm_neg]
    rw [show conj (frameRep v (-p) a) = frameRep v p a from congrFun hp a]

def resetInverseWeight (v : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp _ (inverseRowSection v)

theorem resetInverseWeight_ae (v : realFrameSpace) :
    frameRep (resetInverseWeight v) =ᵐ[volume]
      weightAmp (fun p => (resetRowWeight p)⁻¹) (frameRep v) :=
  realFrameOfAmp_rep _ (inverseRowSection v)

private theorem resetInverseWeight_fibre (v : realFrameSpace) :
    whiteVal (resetInverseWeight v) =ᵐ[volume] fun p => (resetRowWeight p)⁻¹ • whiteVal v p := by
  filter_upwards [resetInverseWeight_ae v] with p hp
  apply PiLp.ext
  intro a
  exact congrFun hp a

theorem resetInverseWeight_inner (u v : realFrameSpace) :
    ⟪u, resetInverseWeight v⟫_ℝ = ⟪resetInverseWeight u, v⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep]
  congr 1
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [resetInverseWeight_ae u, resetInverseWeight_ae v] with p hpu hpv
  apply Finset.sum_congr rfl
  intro a _
  rw [hpu, hpv]
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

set_option maxHeartbeats 1000000 in
/-- The inverse-weighted Riesz vector lies in the physical graph, with
constant independent of the reset cut and comoving scale. -/
theorem resetInverseWeight_graph {hbar : ℝ} (hh : 0 ≤ hbar) (v : realFrameSpace) :
    ∃ hv : resetInverseWeight v ∈ whiteWeightedDomain (whiteGraphWeight hbar),
      ‖resetInverseWeight v‖ ≤ ‖v‖ ∧
      whiteGraphSize (whiteGraphWeight hbar) ⟨resetInverseWeight v, hv⟩ ≤ (2 + hbar) * ‖v‖ := by
  have hproduct : (fun p => resetRowWeight p • whiteVal (resetInverseWeight v) p) =ᵐ[volume]
      whiteVal v := by
    filter_upwards [resetInverseWeight_fibre v] with p hp
    rw [hp, smul_smul, mul_inv_cancel₀ (resetRowWeight_pos p).ne', one_smul]
  have hv : resetInverseWeight v ∈ whiteWeightedDomain resetRowWeight :=
    (Lp.memLp (v : RealFrameAmbient)).ae_eq hproduct.symm
  have hvw : whiteWeightedMap resetRowWeight ⟨resetInverseWeight v, hv⟩ = (v : RealFrameAmbient) := by
    apply Lp.ext
    exact (whiteWeightedMap_ae _ _).trans hproduct
  obtain ⟨h1, hn⟩ := whiteWeighted_of_support (w := fun _ => 1)
    measurable_const zero_le_one (s := univ) (v := resetRowWeight)
    (fun p _ => by
      rw [one_mul, abs_one, abs_of_nonneg (resetRowWeight_pos p).le]
      unfold resetRowWeight
      linarith [norm_nonneg p])
    ⟨resetInverseWeight v, hv⟩ (ae_of_all _ fun p hp => (hp (mem_univ p)).elim)
  rw [whiteWeighted_const 1 _ h1, one_smul, one_mul, hvw] at hn
  have hg (p : Space3) : |whiteGraphWeight hbar p| ≤ (1 + hbar) * |resetRowWeight p| := by
    unfold whiteGraphWeight
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (resetRowWeight_pos p).le]
    calc
      _ ≤ 1 + hbar * ‖p‖ := Real.sqrt_le_self_iff.mpr (Or.inr (by nlinarith [norm_nonneg p]))
      _ ≤ _ := by unfold resetRowWeight; nlinarith [norm_nonneg p]
  obtain ⟨hw, hbound⟩ := whiteWeighted_of_support (whiteGraphWeight_measurable hbar)
    (show 0 ≤ 1 + hbar by positivity) (s := univ) (v := resetRowWeight)
    (fun p _ => hg p) ⟨resetInverseWeight v, hv⟩ (ae_of_all _ fun p hp => (hp (mem_univ p)).elim)
  rw [hvw] at hbound
  refine ⟨hw, hn, ?_⟩
  change ‖resetInverseWeight v‖ + ‖whiteWeightedMap _ ⟨resetInverseWeight v, hw⟩‖ ≤ _
  change ‖resetInverseWeight v‖ ≤ ‖v‖ at hn
  change ‖whiteWeightedMap _ ⟨resetInverseWeight v, hw⟩‖ ≤ (1 + hbar) * ‖v‖ at hbound
  linarith

end QG.Scalar.Laboratory
