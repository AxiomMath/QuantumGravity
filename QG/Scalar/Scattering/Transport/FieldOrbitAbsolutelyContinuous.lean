import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Absolute continuity of the phase distribution from strict orbit derivatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem fieldPhase_local_preimage_null {F : ℝ → ℝ} {x : ℝ} {D : ℝ ≃L[ℝ] ℝ}
    (hd : HasStrictFDerivAt F (D : ℝ →L[ℝ] ℝ) x) {N : Set ℝ} (hN : volume N = 0) :
    ∃ U : Set ℝ, x ∈ U ∧ IsOpen U ∧ volume (U ∩ F ⁻¹' N) = 0 := by
  obtain ⟨U, hxU, hU, hlin⟩ := hd.approximates_deriv_on_open_nhds
  have hD : 0 < ‖(D.symm : ℝ →L[ℝ] ℝ)‖₊ :=
    D.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton ℝ)
  have hanti := hlin.antilipschitzWith (Or.inr (NNReal.half_lt_self (inv_pos.mpr hD).ne'))
  have hn : μH[1] (U.domRestrict F ⁻¹' N) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine (hanti.hausdorffMeasure_preimage_le (by norm_num : (0 : ℝ) ≤ 1) N).trans_eq ?_
    rw [hausdorffMeasure_real, hN, mul_zero]
  have himg : Subtype.val '' (U.domRestrict F ⁻¹' N) = U ∩ F ⁻¹' N := by
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, h, rfl⟩
      exact ⟨hy, h⟩
    · rintro ⟨hz, h⟩
      exact ⟨⟨z,hz⟩, h, rfl⟩
  have hi : Isometry (Subtype.val : U → ℝ) := fun _ _ => rfl
  refine ⟨U, hxU, hU, ?_⟩
  rw [← himg, ← hausdorffMeasure_real, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  exact hn

private theorem fieldPhase_ae_preimage_null {F : ℝ → ℝ}
    (hd : ∀ᵐ x ∂(volume : Measure ℝ), ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt F d x)
    {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), F x ∉ N := by
  classical
  let S := {x : ℝ | ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt F d x}
  have hloc (x : S) : ∃ U : Set ℝ, x.val ∈ U ∧ IsOpen U ∧ volume (U ∩ F ⁻¹' N) = 0 := by
    obtain ⟨d, hd0, hderiv⟩ := x.property
    exact fieldPhase_local_preimage_null (hderiv.hasStrictFDerivAt_equiv hd0) hN
  choose U hmem hopen hnull using hloc
  obtain ⟨J, hJ, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hopen
  have : Countable J := hJ.to_subtype
  let B := ⋃ j : J, U j.val ∩ F ⁻¹' N
  have hB : volume B = 0 := measure_iUnion_null fun j : J => hnull j.val
  have hBn : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ B := by
    simp only [ae_iff, not_not]
    exact hB
  filter_upwards [hd, hBn] with x hx hxB
  intro hxN
  have hxU : x ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨x,hx⟩, hmem ⟨x,hx⟩⟩
  rw [← hcover] at hxU
  obtain ⟨i, hi, hxUi⟩ := mem_iUnion₂.mp hxU
  exact hxB (mem_iUnion.mpr ⟨⟨i,hi⟩, hxUi, hxN⟩)

private theorem fieldOrbit_map_absolutelyContinuous (R : ℝ → Angle → Angle)
    (hm : Measurable (Function.uncurry R))
    (hR : ∀ t, MeasurePreserving (R t) phaseTwo phaseTwo)
    (ha : ∀ s t l, R (s+t) l = R s (R t l))
    (e : Angle → ℝ) (he : Measurable e)
    (hd : ∀ᵐ l ∂phaseTwo, ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt (fun s => e (R s l)) d 0) :
    phaseTwo.map e ≪ (volume : Measure ℝ) := by
  let good (l : Angle) := ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt (fun s => e (R s l)) d 0
  obtain ⟨bad, hbad, hbadm, hbad0⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  have hbadAe : ∀ᵐ l ∂phaseTwo, l ∉ bad := by
    simp only [ae_iff, not_not]
    exact hbad0
  have hgood (s : ℝ) : ∀ᵐ l ∂phaseTwo, R s l ∉ bad :=
    (hR s).quasiMeasurePreserving.ae hbadAe
  have hgoodm : MeasurableSet {z : ℝ × Angle | R z.1 z.2 ∉ bad} := (hm hbadm).compl
  have horbit : ∀ᵐ l ∂phaseTwo, ∀ᵐ s ∂(volume : Measure ℝ),
      ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt (fun r => e (R r l)) d s :=
    ((Measure.ae_ae_comm hgoodm).mp (Eventually.of_forall hgood)).mono fun l hl =>
      hl.mono fun s hs => by
        have hh : good (R s l) := Classical.byContradiction fun hn => hs (hbad hn)
        obtain ⟨d, hd0, hderiv⟩ := hh
        have hshift : HasStrictDerivAt (fun r : ℝ => r - s) 1 s :=
          (hasStrictDerivAt_id (x := s)).sub_const s
        have hc := HasStrictDerivAt.comp_of_eq s hderiv hshift (sub_self s).symm
        have hfun : (fun a => e (R a (R s l))) ∘ (fun r => r - s) = fun r => e (R r l) := by
          funext r
          rw [Function.comp_apply, ← ha, sub_add_cancel]
        rw [hfun, mul_one] at hc
        exact ⟨d, hd0, hc⟩
  apply Measure.AbsolutelyContinuous.mk
  intro N hNm hN
  have hsections : ∀ᵐ l ∂phaseTwo, ∀ᵐ s ∂(volume : Measure ℝ), e (R s l) ∉ N :=
    horbit.mono fun _ hd' => fieldPhase_ae_preimage_null hd' hN
  have hmeas : MeasurableSet {z : ℝ × Angle | e (R z.1 z.2) ∉ N} := ((he.comp hm) hNm).compl
  have hs : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ l ∂phaseTwo, e (R s l) ∉ N :=
    (Measure.ae_ae_comm hmeas).mpr hsections
  obtain ⟨s, hs⟩ := hs.exists
  have hpre : phaseTwo (R s ⁻¹' (e ⁻¹' N)) = 0 := by
    simp only [ae_iff, not_not] at hs
    exact hs
  calc
    phaseTwo.map e N = phaseTwo (e ⁻¹' N) := Measure.map_apply he hNm
    _ = (phaseTwo.map (R s)) (e ⁻¹' N) := congrArg (fun μ => μ (e ⁻¹' N)) (hR s).map_eq.symm
    _ = _ := (Measure.map_apply (hR s).measurable (he hNm)).trans hpre

end QG.Scalar.Scattering
