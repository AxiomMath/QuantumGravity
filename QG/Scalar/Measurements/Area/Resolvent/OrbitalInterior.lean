import QG.Scalar.Measurements.Area.Resolvent.OrbitalBounds

/-! Interior orbit Weyls lie in the original physical interval algebra. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.Cone
open scoped Classical ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private orbitCoordinates modeOrbitLabel orbitModeCountable
  from QG.Scalar.Measurements.Area.Resolvent.Orbital
open private areaInteriorLogitProfile_domain areaOrbit_band areaMonopoleLogitShift_support
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private compact_deriv_sq_integrable radius from QG.Scalar.Measurements.Area.Resolvent.Logit
open private mem_generated_of_mem generated_strong_limit amplitude_limit from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private transform1_zero from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private rep from QG.Scalar.Measurements.Area.Traces.Modes

local instance : Countable ModeIndex := orbitModeCountable

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private def truncatedInterior {Y : Profile} (hY : smoothList Y I.range)
    (r : ℝ) (s : Finset ModeIndex) : Profile :=
  fun j => if j ∈ s then chiralOrbitTimeProfile I (modeLogitTest hY j).1 (some (false,r)) else 0

private theorem truncatedInterior_chosen {S : Set Species} {Y : Profile} (hY : smoothList Y I.range)
    (hYS : chosen S Y) (r : ℝ) (s : Finset ModeIndex) : chosen S (truncatedInterior hY r s) := by
  intro j hj
  by_cases hs : j ∈ s
  · have h : (modeLogitTest hY j).1 = 0 := by
      change Y j ∘ radius I = 0
      rw [hYS j hj]
      rfl
    rw [truncatedInterior, ite_eq_left hs]
    change areaInteriorLogitProfile I.A I.B (areaMonopoleLogitShift (modeLogitTest hY j).1 r) = 0
    rw [h]
    funext u
    simp [areaInteriorLogitProfile, areaMonopoleLogitShift]
  · simp [truncatedInterior, hs]

private theorem truncatedInterior_smooth {Y : Profile} (hY : smoothList Y I.range)
    (r : ℝ) (s : Finset ModeIndex) : smoothList (truncatedInterior hY r s) I.range := by
  obtain ⟨R,hR⟩ := modeLogitTest_uniform_support hY
  let R' := R + |2 * Real.pi * r|
  let K := areaLogitRadius I.A I.B 1 '' Icc (-R') R'
  have hDomain (j : ModeIndex) := areaInteriorLogitProfile_domain (areaOrbit_band I)
    (shiftLogitTest (modeLogitTest hY j) r).2.2 (areaMonopoleLogitShift_support (hR j) r)
  have hK : IsCompact K := (hDomain scalarMonopoleMode).1
  have hKI : K ⊆ I.range := (hDomain scalarMonopoleMode).2.1
  have hS (j : ModeIndex) : tsupport (truncatedInterior hY r s j) ⊆ K := by
    by_cases h : j ∈ s
    · rw [truncatedInterior, ite_eq_left h]
      exact (hDomain j).2.2.1
    · simp [truncatedInterior,h]
  have hD (j : ModeIndex) : ContDiff ℝ ∞ (truncatedInterior hY r s j) := by
    by_cases h : j ∈ s
    · rw [truncatedInterior, ite_eq_left h]
      exact (hDomain j).2.2.2
    · rw [truncatedInterior, ite_eq_right h]
      exact contDiff_const
  refine ⟨⟨K,hK,hKI,hS⟩, fun j n => (hD j).of_le (by simp), fun n m => ?_⟩
  rw [tsum_eq_sum (s := s) (fun j hj => by simp [truncatedInterior, hj])]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  have hk := hK.of_isClosed_subset (isClosed_tsupport _) (hS j)
  have hi := (compact_deriv_sq_integrable (hD j) hk n).const_mul (((j.degree : ℝ)+1)^m)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
  exact ENNReal.ofReal_lt_top

private theorem modeLogitTest_truncatedInterior {Y : Profile} (hY : smoothList Y I.range)
    (r : ℝ) (s : Finset ModeIndex) (j : ModeIndex) (hj : j ∈ s) :
    modeLogitTest (truncatedInterior_smooth hY r s) j = shiftLogitTest (modeLogitTest hY j) r := by
  apply Subtype.ext
  funext u
  change truncatedInterior hY r s j (radius I u) = _
  rw [truncatedInterior, ite_eq_left hj]
  exact areaInteriorLogitProfile_pullback (areaOrbit_band I) _ u

private theorem modeOrbitLabel_truncatedInterior (B : FlatInverse e H I) (t : ℝ)
    {Y : Profile} (hY : smoothList Y I.range) (r : ℝ) (s : Finset ModeIndex) (j : ModeIndex) :
    modeOrbitLabel B t (truncatedInterior_smooth hY r s) none j =
      if j ∈ s then modeOrbitLabel B t hY (some (false,r)) j else 0 := by
  by_cases h : j ∈ s
  · simp only [modeOrbitLabel, ite_eq_left h, modeLogitTest_truncatedInterior hY r s j h,
      scalarOrbitFrequency_test_none, scalarOrbitFrequency_test_interior]
  · rw [ite_eq_right h, modeOrbitLabel, scalarOrbitFrequency_test_none]
    have hz : (modeLogitTest (truncatedInterior_smooth hY r s) j).1 = 0 := by
      change truncatedInterior hY r s j ∘ radius I = 0
      rw [truncatedInterior, ite_eq_right h]
      rfl
    have he : areaMonopoleLogitTestFrequency c (modeLogitTest (truncatedInterior_smooth hY r s) j) = 0 := by
      apply Lp.ext
      filter_upwards [areaMonopoleLogitTestFrequency_ae c (modeLogitTest (truncatedInterior_smooth hY r s) j),
        Lp.coeFn_zero ℂ 2 (areaMonopoleLogitMeasure c)] with u hu h₀
      rw [hu,h₀,hz,transform1_zero, Pi.zero_apply]
    rw [he, map_zero, map_zero]

private theorem interiorTruncations_tendsto (B : FlatInverse e H I) (t : ℝ)
    {Y : Profile} (hY : smoothList Y I.range) (r : ℝ) :
    Tendsto (fun s : Finset ModeIndex => ampLp
      (physicalOrbit B t (truncatedInterior_smooth hY r s) none)) atTop
      (𝓝 (ampLp (physicalOrbit B t hY (some (false,r))))) := by
  let v := orbitCoordinates B t hY (some (false,r))
  let T : AreaScreenCoordinates →L[ℂ] RealFrameAmbient :=
    dialScreen.subtypeL.comp (areaEnclosureScreenCoordinates (2*I.center)).symm.toLinearIsometry.toContinuousLinearMap
  have ht := (T.continuous.tendsto v).comp (lp.hasSum_single ENNReal.ofNat_ne_top v)
  change Tendsto (fun s : Finset ModeIndex => T (∑ j ∈ s, lp.single 2 j (v j))) atTop (𝓝 (T v)) at ht
  have hv (s : Finset ModeIndex) : orbitCoordinates B t (truncatedInterior_smooth hY r s) none =
      ∑ j ∈ s, lp.single 2 j (v j) := by
    apply lp.ext
    funext j
    change modeOrbitLabel B t (truncatedInterior_smooth hY r s) none j = _
    rw [modeOrbitLabel_truncatedInterior B t hY r s j, lp.coeFn_sum, Finset.sum_apply]
    change (if j ∈ s then v j else 0) = ∑ k ∈ s, (lp.single 2 k (v k) : AreaScreenCoordinates) j
    have hsingle (k : ModeIndex) : (lp.single 2 k (v k) : AreaScreenCoordinates) j =
        if k = j then v j else 0 := by
      by_cases hkj : k = j
      · subst k
        simp only [lp.single_apply_self, ite_true]
      · rw [ite_eq_right hkj, lp.single_apply_ne _ _ _ (Ne.symm hkj)]
    simp only [hsingle, Finset.sum_ite_eq']
  have hRep {Z : Profile} (hZ : smoothList Z I.range) (i : Option (Bool × ℝ)) :
      ampLp (physicalOrbit B t hZ i) = T (orbitCoordinates B t hZ i) :=
    frameRep_ext (frameRep_ampLp (physicalOrbit_amplitude B t hZ i))
  simp_rw [hRep, hv]
  exact ht

/-- Finite angular truncations are original interval generators. Their
strong Weyl limit gives the actual interior orbit at each positive scale. -/
theorem physicalOrbit_interior_mem (w : Field x) (B : FlatInverse e H I) (t : ℝ)
    (hB : B.inverse = (markedModeInverse c I).inverse)
    {S : Set Species} {Y : Profile} (hY : smoothList Y I.range) (hYS : chosen S Y)
    {L : ℝ} (hL : 0 < L) (r : ℝ) :
    unitaryOp (w.W (dilate L (physicalOrbit B t hY (some (false,r))))) ∈ intervalAlgebra w B S L := by
  obtain ⟨i,hi⟩ := exists_injective_nat ModeIndex
  let F (n : ℕ) := (Finset.range n).preimage i hi.injOn
  have hF : Tendsto F atTop atTop := (tendsto_finset_preimage_atTop_atTop hi).comp tendsto_finset_range
  let f (n : ℕ) := physicalOrbit B t (truncatedInterior_smooth hY r (F n)) none
  let g := physicalOrbit B t hY (some (false,r))
  have hf (n : ℕ) : Amplitude (f n) := physicalOrbit_amplitude _ _ _ _
  have hg : Amplitude g := physicalOrbit_amplitude _ _ _ _
  have hd : Tendsto (fun n => ampLp (dilate L (f n))) atTop (𝓝 (ampLp (dilate L g))) := by
    apply (ampLp_tendsto (fun n => dilate_valid hL (hf n)) (dilate_valid hL hg)).mpr
    apply ((ampLp_tendsto hf hg).mp ((interiorTruncations_tendsto B t hY r).comp hF)).congr
    intro n
    have hdiff : dilate L (f n - g) = dilate L (f n) - dilate L g := by
      funext p k
      simp [dilate,mul_sub]
    rw [← hdiff]
    simp only [normAmp,dilate_pair hL]
  have hW (v : x.H.E) := w.strong _ _
    (amplitude_limit (dilate_valid hL hg) (fun n => dilate_valid hL (hf n)) hd) v
  have hMem (n : ℕ) : unitaryOp (w.W (dilate L (f n))) ∈ intervalAlgebra w B S L := by
    apply mem_generated_of_mem
    refine ⟨truncatedInterior hY r (F n), truncatedInterior_chosen hY hYS r (F n),
      truncatedInterior_smooth hY r (F n), ?_⟩
    unfold Canonical.Null.intervalRead Canonical.Null.FlatInverse.test
    change unitaryOp (w.W (dilate L (physicalOrbit B t (truncatedInterior_smooth hY r (F n)) none))) = _
    rw [physicalOrbit_initial, hB]
  exact generated_strong_limit hMem hW

end QG.Scalar.Measurements.Area.Resolvent
