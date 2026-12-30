import QG.Scalar.Geometry.Radial.Evolution.RadialBandUncutPairing
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedSignedPath
import QG.Scalar.Geometry.Radial.Evolution.RadialInversePriorAtOrder

/-! The selected signed forward and backward paths determine the compact inverse bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Canonical QG.Canonical.BH.RegularFlow

open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification
open private radial_toAmp_toEnergy from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
open private annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Select the signed uncut trajectory through each smooth entrance.
The signed interval and its smoothness margin are fixed before choosing the path. -/
def radialSelectedSmoothPath (A : Canonical.BH.Continuation g J) (a : ℝ)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (b : Amp) : ℝ → Amp :=
  if hb : SmoothEnergy (toEnergy units b) then ((radial_selected_smooth_path A a hT hTH).choose_spec.2 b hb).choose
  else 0

private theorem radialSelectedSmoothPath_spec (A : Canonical.BH.Continuation g J) (a : ℝ)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ b : Amp, SmoothEnergy (toEnergy units b) →
      let w := radialSelectedSmoothPath A a hT hTH b
      w 0 =ᵐ[volume] b ∧
      (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy units (w s)) ∧
        ∀ m, xNorm m (toEnergy units (w s)) ≤ C (max m 6) * xNorm (max m 6) (toEnergy units b)) ∧
      ∀ s ∈ Icc (-T) T, ∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r)))
        (coordinates m (radialSignedGenerator A (a+s) (toEnergy units (w s)))) s := by
  let h := radial_selected_smooth_path A a hT hTH
  refine ⟨h.choose,h.choose_spec.1, fun b hb => ?_⟩
  have hw := (h.choose_spec.2 b hb).choose_spec
  simpa only [radialSelectedSmoothPath, dite_eq_left hb] using
    (show _ ∧ _ ∧ _ from ⟨hw.1, hw.2.1, fun s hs => (hw.2.2 s hs).2.1⟩)

/-- Select the signed uncut trajectory through each annular entrance.
The signed interval and its smoothness margin are fixed before choosing the path. -/
def radialSelectedAnnularPath (A : Canonical.BH.Continuation g J) (a : ℝ)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (b : Amp) : ℝ → Amp :=
  if Annular b then radialSelectedSmoothPath A a hT hTH b
  else 0

theorem radialSelectedAnnularPath_eq_smooth (A : Canonical.BH.Continuation g J) (a : ℝ)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) {b : Amp} (hb : Annular b) :
    radialSelectedAnnularPath A a hT hTH b = radialSelectedSmoothPath A a hT hTH b :=
  ite_eq_left hb

private theorem radialSelectedAnnularPath_spec (A : Canonical.BH.Continuation g J) (a : ℝ)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ b : Amp, Annular b →
      let w := radialSelectedAnnularPath A a hT hTH b
      w 0 =ᵐ[volume] b ∧
      (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy units (w s)) ∧
        ∀ m, xNorm m (toEnergy units (w s)) ≤ C (max m 6) * xNorm (max m 6) (toEnergy units b)) ∧
      ∀ s ∈ Icc (-T) T, ∀ m, HasDerivAt (fun r => coordinates m (toEnergy units (w r)))
        (coordinates m (radialSignedGenerator A (a+s) (toEnergy units (w s)))) s := by
  obtain ⟨C,hC,hPath⟩ := radialSelectedSmoothPath_spec A a hT hTH
  refine ⟨C,hC,fun b hb => ?_⟩
  simpa only [radialSelectedAnnularPath_eq_smooth A a hT hTH hb] using
    hPath b (annular_toEnergy_smooth hb)

private theorem selected_annular_path_pairing
    (A : Canonical.BH.Continuation g J) (t : ℝ) {d T H : ℝ}
    (hd : 0 ≤ d) (hdT : d ≤ T) (hT : 0 ≤ T) (hTH : T < H)
    (hRead : ∀ s ∈ Icc 0 d, ∀ y, SmoothEnergy y → ∀ c : Label,
      HasDerivAt (fun z : ℝ => deriv (fun r : ℝ =>
        ell units (amplitude 1 c) (A.flow (t+s) r (A.y (t+s) + z • y))) (t+s))
        (ell units (amplitude 1 c) (radialSignedGenerator A (t+s) y)) 0)
    {f b : Amp} (hf : Annular f) (hb : Annular b) :
    (pairAmp (radialSelectedAnnularPath A t hT hTH f d) b).im =
      (pairAmp f (radialSelectedAnnularPath A (t+d) hT hTH b (-d))).im := by
  let L (s : ℝ) := radialSignedGenerator A (t+s)
  let I := Icc (t-d-1) (t+2*d+1)
  have hDate (s : ℝ) (hs : s ∈ Icc (-d-1) (2*d+1)) : t+s ∈ I :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨B,hBound,hOperator,hTime⟩ := radial_completed_rate_operators A (I := I) isCompact_Icc
  obtain ⟨C,hC,hB⟩ := hBound 6 (le_refl 6)
  have hL (s : ℝ) (hs : s ∈ Icc (-d-1) (2*d+1)) (y : Amp) (hy : SmoothEnergy y) :
      SmoothEnergy (L s y) ∧ B 6 (t+s) (coordinates 7 y) = coordinates 6 (L s y) ∧
        RadialAffinePhaseRate A (t+s) y (coordinates 6 (L s y)) := by
    obtain ⟨hSmooth,hRate⟩ := radial_signed_generator_spec A (t+s) hy
    refine ⟨hSmooth, ?_, hRate⟩
    simpa only [L,radialSignedGenerator,dite_eq_left hy] using
      hOperator 6 (le_refl 6) (t+s) (hDate s hs) ⟨y,hy⟩
  let u (s : ℝ) := radialSelectedAnnularPath A t hT hTH f s
  let v (s : ℝ) := radialSelectedAnnularPath A (t+d) hT hTH b s
  obtain ⟨_,_,hU⟩ := radialSelectedAnnularPath_spec A t hT hTH
  obtain ⟨_,_,hV⟩ := radialSelectedAnnularPath_spec A (t+d) hT hTH
  obtain ⟨hu₀,hu,huDeriv⟩ := hU f hf
  obtain ⟨hv₀,hv,hvDeriv⟩ := hV b hb
  have hSub : Icc (-d) d ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) hdT
  have hPair := radial_uncut_endpoint_pairing_of_entrance_readings A t hd (hdT.trans_lt hTH) hC
    (fun s => B 6 (t+s))
    (fun p => (hTime p).comp (continuous_const.add continuous_id).continuousOn hDate)
    (fun s hs => hB (t+s) (hDate s hs)) hL hRead hf hb
    (fun s => toEnergy units (u s)) (fun s => toEnergy units (v s))
    (hu₀.mono fun k hk => by simp only [u,toEnergy,weightedAmp,hk])
    (hv₀.mono fun k hk => by simp only [v,toEnergy,weightedAmp,hk])
    (fun s hs => (hu s hs).1) (fun s hs => (hv s hs).1)
    (fun s hs m => huDeriv s (hSub hs) m)
    (fun s hs m => by
      simpa only [L,add_assoc,add_comm d s] using hvDeriv s (hSub hs) m)
  rw [QG.Boson.realFrame_pair_congr (radial_toAmp_toEnergy (u d)) EventuallyEq.rfl,
    QG.Boson.realFrame_pair_congr EventuallyEq.rfl (radial_toAmp_toEnergy (v (-d)))] at hPair
  exact hPair

private theorem pair_im_swap (x y : Amp) : (pairAmp x y).im = -(pairAmp y x).im := by
  rw [← QG.Boson.pair_conj x y, Complex.conj_im, neg_neg]

/-- The literal entrance velocity and fixed-date forward phase derivatives
identify both inverse prior quadratures with the selected signed endpoints. -/
theorem compact_inverse_prior_of_selected_signed_paths
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ} (hK : IsCompact K)
    {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H) (hCover : ∀ a ∈ K, |a-p.date| ≤ T)
    (hEntrance : ∀ a ∈ Icc (p.date-T) (p.date+T), ∀ y, SmoothEnergy y → ∀ c : Label,
      HasDerivAt (fun z : ℝ => deriv (fun r : ℝ =>
        ell units (amplitude 1 c) (A.flow a r (A.y a + z • y))) a)
        (ell units (amplitude 1 c) (radialSignedGenerator A a y)) 0)
    (hForward : ∀ a ∈ K, ∀ b, Annular b → ∃ m : ℕ,
      HasDerivAt (fun z => coordinates m (A.flow a p.date (ray (A.y a) b z)))
        (coordinates m (toEnergy units (radialSelectedAnnularPath A a hT hTH b (p.date-a)))) 0) :
    (∀ a ∈ K, ∀ j : Fin (p.count n),
      Amplitude ((A.tangent a p.date).inverse (p.e j)) ∧
      Amplitude ((A.tangent a p.date).inverse (Complex.I • p.e j)) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j)))) ∧
    ∀ m, ∃ E ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ E ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ E) ∧
      (xNorm m (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤
          C * xNorm m (toEnergy units (p.e j)) ∧
        xNorm m (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤
          C * xNorm m (toEnergy units (Complex.I • p.e j))) := by
  let w (a : ℝ) (b : Amp) := radialSelectedAnnularPath A a hT hTH b
  let e (a : ℝ) (b : Amp) (s : ℝ) := toEnergy units (w a b s)
  have hSignedTime (a : ℝ) (ha : a ∈ K) : a-p.date ∈ Icc (-T) T := abs_le.mp (hCover a ha)
  have hSignedTime' (a : ℝ) (ha : a ∈ K) : p.date-a ∈ Icc (-T) T := by
    have h := hSignedTime a ha
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hBigger : Icc (-T) T ⊆ Icc (-H) H := Icc_subset_Icc (by linarith) hTH.le
  have hAnnular (j : Fin (p.count n)) (f : Amp) (hf : f ∈ ({p.e j, Complex.I • p.e j} : Set Amp)) :
      Annular f := by
    rcases mem_insert_iff.mp hf with h | h
    · rw [h]
      exact p.modes.2 j
    · rw [mem_singleton_iff.mp h]
      exact annular_const_smul _ (p.modes.2 j)
  obtain ⟨C,hC,hBack⟩ := radialSelectedAnnularPath_spec A p.date hT hTH
  refine compact_inverse_prior_of_signed_uncut_paths A p n hK (e p.date) e
    (fun a ha j f hf => ((hBack f (hAnnular j f hf)).2.1 _ (hBigger (hSignedTime a ha))).1)
    (fun m hm => ⟨C m,hC m,fun a ha j f hf => ?_⟩)
    (fun a ha b hb => ?_) (fun a ha j f hf b hb => ?_)
  · simpa only [w, e, max_eq_left hm] using
      (((hBack f (hAnnular j f hf)).2.1 _ (hBigger (hSignedTime a ha))).2 m)
  · obtain ⟨_,_,hPath⟩ := radialSelectedAnnularPath_spec A a hT hTH
    have hSmooth := ((hPath b hb).2.1 _ (hBigger (hSignedTime' a ha))).1
    obtain ⟨m,hm⟩ := hForward a ha b hb
    have hRead := radial_installed_forward_annular_of_phase_derivative A a p.date hb hSmooth m hm
    refine ⟨hSmooth 0, fun c hc => ?_⟩
    have h := hRead c hc
    simpa only [e, QG.Boson.realFrame_pair_congr (radial_toAmp_toEnergy (w a b (p.date-a))) EventuallyEq.rfl]
      using h
  · have hAF := hAnnular j f hf
    have hDates := hSignedTime a ha
    by_cases hOrder : a ≤ p.date
    · let d := p.date-a
      have hd : 0 ≤ d := sub_nonneg.mpr hOrder
      have hdT : d ≤ T := by dsimp [d]; linarith [hDates.1]
      have hVel (s : ℝ) (hs : s ∈ Icc 0 d) : a+s ∈ Icc (p.date-T) (p.date+T) :=
        ⟨by linarith [hs.1, hDates.1], by dsimp [d] at hs; linarith [hs.2]⟩
      have hPair := selected_annular_path_pairing A a hd hdT hT hTH
        (fun s hs => hEntrance (a+s) (hVel s hs)) hb hAF
      have hEnd : a+d = p.date := by dsimp [d]; ring
      have hTime : -d = a-p.date := by dsimp [d]; ring
      rw [hEnd, hTime] at hPair
      have hSwap := congrArg Neg.neg hPair.symm
      simpa only [e, w, d,
        QG.Boson.realFrame_pair_congr
          (radial_toAmp_toEnergy (w p.date f (a-p.date))) EventuallyEq.rfl,
        QG.Boson.realFrame_pair_congr
          EventuallyEq.rfl (radial_toAmp_toEnergy (w a b (p.date-a))),
        ← pair_im_swap] using hSwap
    · let d := a-p.date
      have hd : 0 ≤ d := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hOrder))
      have hdT : d ≤ T := hDates.2
      have hVel (s : ℝ) (hs : s ∈ Icc 0 d) : p.date+s ∈ Icc (p.date-T) (p.date+T) :=
        ⟨by linarith [hs.1], by linarith [hs.2, hdT]⟩
      have hPair := selected_annular_path_pairing A p.date hd hdT hT hTH
        (fun s hs => hEntrance (p.date+s) (hVel s hs)) hAF hb
      have hEnd : p.date+d = a := by dsimp [d]; ring
      have hTime : -d = p.date-a := by dsimp [d]; ring
      rw [hEnd, hTime] at hPair
      simpa only [e, w, d,
        QG.Boson.realFrame_pair_congr
          (radial_toAmp_toEnergy (w p.date f (a-p.date))) EventuallyEq.rfl,
        QG.Boson.realFrame_pair_congr
          EventuallyEq.rfl (radial_toAmp_toEnergy (w a b (p.date-a)))] using hPair

end QG.Scalar.Geometry.Dirichlet
