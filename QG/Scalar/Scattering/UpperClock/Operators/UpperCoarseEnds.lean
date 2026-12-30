import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding

/-! The spatially clipped trial cut is rounded in the physical transition
band before comparing its two free ends. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition
open private boundedAdd from QG.Spectral.Continuous

variable {c : Constants} (x : Realized c)

private def coarseLower (b : ℝ) : Op x.H := x.F.energy.P (Iio (b/2))
private def coarseMiddle (b : ℝ) : Op x.H := x.F.energy.P (Ico (b/2) (2*b))

private theorem freeEnergyProjection_isProjection {D : Set ℝ} (hD : MeasurableSet D) :
    Canonical.CellFrame.IsProjection (x.F.energy.P D) := by
  refine ⟨x.F.energy.symm D hD, ?_⟩
  rw [← x.F.energy.inter D D hD hD, inter_self]

private theorem coarseFree_compression {b : ℝ} (hb : 0 < b) :
    coarseLower x b + coarseMiddle x b * x.F.energy.P (Iio b) * coarseMiddle x b =
      x.F.energy.P (Iio b) := by
  let D := Ico (b/2) (2*b)
  have hD : MeasurableSet D := measurableSet_Ico
  have hSet : (D ∩ Iio b) ∩ D = Ico (b/2) b := by
    ext e
    change (((b/2 ≤ e ∧ e < 2*b) ∧ e < b) ∧ (b/2 ≤ e ∧ e < 2*b)) ↔ _
    constructor
    · exact fun h => ⟨h.1.1.1, h.1.2⟩
    · intro h
      have hLarge : e < 2*b := h.2.trans (by linarith)
      exact ⟨⟨⟨h.1,hLarge⟩,h.2⟩,h.1,hLarge⟩
  change x.F.energy.P (Iio (b/2)) + x.F.energy.P D * x.F.energy.P (Iio b) *
    x.F.energy.P D = _
  rw [← x.F.energy.inter _ _ hD measurableSet_Iio,
    ← x.F.energy.inter _ _ (hD.inter measurableSet_Iio) hD, hSet,
    ← boundedInd _ measurableSet_Iio, ← boundedInd _ measurableSet_Ico,
    ← boundedInd _ measurableSet_Iio]
  ext v : 1
  rw [add_apply, ← boundedAdd _ (indBB measurableSet_Iio) (indBB measurableSet_Ico)]
  congr 2
  ext e
  by_cases h : e < b/2
  · have hl : e ∈ Iio (b/2) := h
    have hm : e ∉ Ico (b/2) b := fun k => h.not_ge k.1
    have he : e ∈ Iio b := h.trans (by linarith)
    simp only [ind, Pi.add_apply, indicator_of_mem hl, indicator_of_notMem hm,
      indicator_of_mem he, add_zero]
  · have hl : e ∉ Iio (b/2) := h
    have he : e ∈ Ico (b/2) b ↔ e ∈ Iio b := ⟨fun k => k.2, fun k => ⟨le_of_not_gt h,k⟩⟩
    by_cases hm : e ∈ Iio b
    · simp only [ind, Pi.add_apply, indicator_of_notMem hl, indicator_of_mem (he.mpr hm),
        indicator_of_mem hm, zero_add]
    · simp only [ind, Pi.add_apply, indicator_of_notMem hl, indicator_of_notMem (fun k => hm (he.mp k)),
        indicator_of_notMem hm, add_zero]

/-- The rounded cut on the actual Fock space, using the same perturbation
in the cut and the two end limits. -/
def coarseRoundedTrialCut {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ) : Op x.H :=
  roundedTrialCut (coarseLower x b + coarseMiddle x b * coarseTrialJointCut x hb hC s * coarseMiddle x b)

/-- Both strong free limits of the rounded trial cut. No smallness or
non-atom condition for the first trial cut enters this free comparison. -/
theorem coarseRoundedTrialCut_free {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ)
    (hjoint : IsSelfAdjoint (coarseTrialJointCut x hb hC s))
    (hdisp : Canonical.CellFrame.decaysOnFree x C) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (coarseRoundedTrialCut x hb hC s) t v)
      (times out) (𝓝 (x.F.energy.P (Iio b) v)) := by
  let L := coarseLower x b
  let F := coarseMiddle x b
  let P := coarseTrialJointCut x hb hC s
  let Q := x.F.energy.P (Iio b)
  have hs : IsSelfAdjoint (L + F*P*F) := by
    change star (L + F*P*F) = L + F*P*F
    rw [star_add, star_mul, star_mul, hjoint.star_eq]
    have hL : star L = L := (x.F.energy.symm _ measurableSet_Iio).star_eq
    have hF : star F = F := (x.F.energy.symm _ measurableSet_Ico).star_eq
    rw [hL,hF,mul_assoc]
  change Tendsto (fun t => delayFreeConjugate x (roundedTrialCut (L+F*P*F)) t v)
    (times out) (𝓝 (Q v))
  apply roundedTrialCut_free_tendsto x _ Q hs (freeEnergyProjection_isProjection x measurableSet_Iio)
    (fun t => by ext u : 1; exact delayFreeCommutation_of_energyProjection x measurableSet_Iio t u) out _ v
  intro u
  have hP := coarseTrialJointCut_free x hb hC s hdisp out (F u)
  have h := (tendsto_const_nhds (x := L u)).add ((F.continuous.tendsto _).comp hP)
  have hval : L u + F (Q (F u)) = Q u :=
    DFunLike.congr_fun (coarseFree_compression x hb) u
  rw [hval] at h
  refine h.congr fun t => ?_
  have hL := delayFreeCommutation_of_energyProjection x (S := Iio (b/2)) measurableSet_Iio t u
  have hF (a : ℝ) (z : x.H.E) :=
    delayFreeCommutation_of_energyProjection x (S := Ico (b/2) (2*b)) measurableSet_Ico a z
  change L u + F (x.F.free (-t) (P (x.F.free t (F u)))) =
    x.F.free (-t) (L (x.F.free t u) + F (P (F (x.F.free t u))))
  change L (x.F.free t u) = x.F.free t (L u) at hL
  change ∀ a z, F (x.F.free a z) = x.F.free a (F z) at hF
  rw [map_add, hL, hF t u, ← hF (-t)]
  have hinv : x.F.free (-t) (x.F.free t (L u)) = L u := by
    simpa only [neg_neg] using delay_free_cancel x (-t) (L u)
  rw [hinv]

end QG.Scalar.Scattering
