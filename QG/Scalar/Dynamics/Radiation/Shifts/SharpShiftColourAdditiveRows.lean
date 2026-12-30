import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
import QG.Scalar.Fields.Operators.SpectralUnion

/-! A Wick row preserves additive momentum observables supported away from its modes. -/

noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator QG.Scalar.Microscopic

open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private remainderCoherent remainderCoherent_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickOccupation_column_pair
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
open private sharpMomentumPhase_pair sharpMomentumPhase_wave from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private wave_commute from QG.Scalar.Fields.Operators.SpectralUnion
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

private theorem colour_countSpatial_additive_event {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {w : Space3 → ℝ} (hw : Measurable w)
    {A : Set ℝ} (hA : MeasurableSet A) (b : Space3) (v : H.E) :
    let P := ((sharpAdditiveObservable w hw).spectral S).P A
    P (countSpatial S hbar b v) = countSpatial S hbar b (P v) := by
  intro P
  apply S.ext
  intro n
  let N := sharpAdditiveObservable w hw
  filter_upwards [N.spectral_event S A hA n (countSpatial S hbar b v),
    N.spectral_event S A hA n v,
    countSpatial_wave S hh b n v, countSpatial_wave S hh b n (P v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  by_cases h : N.value n k ∈ A <;> simp [h]

private theorem colour_additive_join_outside {w : Space3 → ℝ} (hw : Measurable w)
    {n : ℕ} (a : Modes 1) (x : Modes n) (ha : w (a.1 0) = 0) :
    (sharpAdditiveObservable w hw).value (1+n) (join a x).1 =
      (sharpAdditiveObservable w hw).value n x.1 := by
  simp only [sharpAdditiveObservable, join, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Fin.sum_univ_one, ha, zero_add]

/-- An annihilator with a mode of zero observable weight commutes
with each sharp event of an additive observable. -/
theorem colour_countAnnihilation_additive_event {H : Hilbert} (S : Sectors H)
    {w : Space3 → ℝ} (hw : Measurable w) (n : ℕ) {K : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (hsupp : ∀ᵐ a ∂dm 1, w (a.1 0) ≠ 0 → K a = 0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let P := ((sharpAdditiveObservable w hw).spectral S).P A
    (relativeEntry_countAnnihilation S n hK).comp P =
      P.comp (relativeEntry_countAnnihilation S n hK) := by
  intro P
  let L := relativeEntry_countAnnihilation S n hK
  let N := sharpAdditiveObservable w hw
  ext v
  change L (P v) = P (L v)
  apply S.ext
  intro m
  have hp := N.spectral_event S A hA m (L v)
  by_cases hmn : m = n
  · subst m
    have hj := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
      S.wave (1+n) (P v) (join a x).1 (join a x).2 =
        (if N.value (1+n) (join a x).1 ∈ A then S.wave (1+n) v (join a x).1
          else 0) (join a x).2)
      (ae_join (d := 1) (n := n) (N.spectral_event S A hA (1+n) v))
    filter_upwards [hp, hj, relativeEntry_countAnnihilation_wave S n hK (P v),
      relativeEntry_countAnnihilation_wave S n hK v] with q hq hj hl hr
    rw [hl, hq, hr]
    funext p
    change (∫ a, K a * Removal.raw (S.wave (1+n) (P v)) a (q,p) ∂dm 1) =
      (if N.value n q ∈ A then relativeEntry_countContract K (S.wave (1+n) v) q else 0) p
    by_cases hqA : N.value n q ∈ A
    · rw [ite_eq_left hqA]
      apply integral_congr_ae
      filter_upwards [hj p, hsupp] with a hja hs
      by_cases ha : w (a.1 0) ≠ 0
      · simp [hs ha]
      · have hjoin : N.value (1+n) (join a (q,p)).1 ∈ A := by
          rwa [colour_additive_join_outside hw a (q,p) (not_ne_iff.mp ha)]
        rw [ite_eq_left hjoin] at hja
        simp only [Removal.raw, hja]
    · rw [ite_eq_right hqA, Pi.zero_apply, ← integral_zero (μ := dm 1) (G := ℂ)]
      apply integral_congr_ae
      filter_upwards [hj p, hsupp] with a hja hs
      by_cases ha : w (a.1 0) ≠ 0
      · simp [hs ha]
      · have hjoin : N.value (1+n) (join a (q,p)).1 ∉ A := by
          rwa [colour_additive_join_outside hw a (q,p) (not_ne_iff.mp ha)]
        rw [ite_eq_right hjoin] at hja
        simp [Removal.raw, hja]
  · filter_upwards [hp, countAnnihilation_other S n m hmn hK (P v),
      countAnnihilation_other S n m hmn hK v] with q hq hl hr
    rw [hl, hq, hr]
    change (0 : Spins m → ℂ) = if N.value m q ∈ A then 0 else 0
    rw [ite_self]

private theorem colour_additive_phase_pair {w : Space3 → ℝ} (t : ℝ) {f g : Amp}
    (hf : ∀ᵐ k ∂volume, w k ≠ 0 → f k = 0) :
    pairAmp f (sharpMomentumPhase w t g) = pairAmp f g := by
  have h : sharpMomentumPhase w t f =ᵐ[volume] f := by
    filter_upwards [hf] with k hk
    by_cases hm : w k ≠ 0
    · simp [sharpMomentumPhase, hk hm]
    · simp [sharpMomentumPhase, not_ne_iff.mp hm, wave]
  have hp : pairAmp (sharpMomentumPhase w t f)
      (sharpMomentumPhase w t g) =
        pairAmp f (sharpMomentumPhase w t g) :=
    by
    apply integral_congr_ae
    filter_upwards [h] with k hk
    rw [hk]
  exact hp.symm.trans (sharpMomentumPhase_pair w t f g)

private def colour_additive_remainder {d : ℕ} (e : Fin d → Amp)
    {w : Space3 → ℝ} (hw : Measurable w) (hs : ∀ i, ∀ᵐ k ∂volume, w k ≠ 0 → e i k = 0)
    (t : ℝ) (r : RemainderAmplitude e) : RemainderAmplitude e :=
  ⟨⟨sharpMomentumPhase w t r.val.val,
    sharpMomentumPhase_valid hw t r.val.property⟩, fun i => by
    rw [colour_additive_phase_pair t (hs i), r.property i]⟩

private theorem colour_occupation_additive_phase {H : Hilbert} (S : Sectors H)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    {w : Space3 → ℝ} (hw : Measurable w) (hs : ∀ i, ∀ᵐ k ∂volume, w k ≠ 0 → e i k = 0)
    (t : ℝ) (a : Occupation d) (r : RemainderAmplitude e) :
    let N := (sharpAdditiveObservable w hw).spectral S
    let V := (relativeEntry_wickOccupationColumns S e he ho).V a
    N.bounded (wave t) (V (remainderCoherent e S r)) =
      V (remainderCoherent e S (colour_additive_remainder e hw hs t r)) := by
  intro N V
  let rp := colour_additive_remainder e hw hs t r
  apply ext_inner_right ℂ
  have hEq : innerSL ℂ (N.bounded (wave t) (V (remainderCoherent e S r))) =
      innerSL ℂ (V (remainderCoherent e S rp)) := by
    apply onTotal S.total
    rintro ⟨f,hf⟩
    change ⟪N.bounded (wave t) (V (remainderCoherent e S r)), S.expVec f⟫_ℂ =
      ⟪V (remainderCoherent e S rp), S.expVec f⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, boundedAdj N (waveBB t), ← waveNeg,
      sharpMomentumPhase_wave S hw (-t) hf,
      wickOccupation_column_pair S e he ho a
        (r := r) (sharpMomentumPhase_valid hw (-t) hf),
      wickOccupation_column_pair S e he ho a (r := rp) hf]
    simp_rw [colour_additive_phase_pair (g := f) (-t) (hs _)]
    have hInv : sharpMomentumPhase w t
        (sharpMomentumPhase w (-t) f) = f := by
      funext k
      rw [sharpMomentumPhase, sharpMomentumPhase, smul_smul]
      change (wave t * wave (-t)) (w k) • f k = f k
      rw [← waveAdd, add_neg_cancel, waveZero]
      simp
    have hpair : pairAmp r.val.val (sharpMomentumPhase w (-t) f) =
        pairAmp rp.val.val f := by
      rw [← sharpMomentumPhase_pair w t r.val.val
        (sharpMomentumPhase w (-t) f), hInv]
      rfl
    rw [hpair]
  exact fun w => DFunLike.congr_fun hEq w

/-- The middle count-cut creator commutes with every event of the
spectator observable. The spectral phase acts on the same remainder in
each occupation column, independently of the middle creation step. -/
theorem colour_countMiddle_additive_event {H : Hilbert} (S : Sectors H)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    {w : Space3 → ℝ} (hw : Measurable w) (hs : ∀ i, ∀ᵐ k ∂volume, w k ≠ 0 → e i k = 0)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    let P := ((sharpAdditiveObservable w hw).spectral S).P A
    let M := relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j F
    M.comp P = P.comp M := by
  intro P M
  let N := (sharpAdditiveObservable w hw).spectral S
  let T := relativeEntry_wickOccupationColumns S e he ho
  have hPhase (t : ℝ) : Commute M (N.bounded (wave t)) := by
    change M.comp (N.bounded (wave t)) = (N.bounded (wave t)).comp M
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    have hColumn :
        (M.comp (N.bounded (wave t))).comp (T.V a).toContinuousLinearMap =
          ((N.bounded (wave t)).comp M).comp (T.V a).toContinuousLinearMap := by
      apply onTotal (remainderCoherent_total e S)
      intro r
      let rp := colour_additive_remainder e hw hs t r
      change M (N.bounded (wave t) (T.V a (remainderCoherent e S r))) =
        N.bounded (wave t) (M (T.V a (remainderCoherent e S r)))
      rw [show N.bounded (wave t) (T.V a (remainderCoherent e S r)) =
          T.V a (remainderCoherent e S rp) from colour_occupation_additive_phase S e he ho hw hs t a r]
      have hAct (a' : Occupation d) (r' : RemainderAmplitude e) :
          M (T.V a' (remainderCoherent e S r')) = if level a' ≤ cap then
            ((F (level a') * Real.sqrt ((a' j : ℝ) + 1) : ℝ) : ℂ) •
              T.V (a' + step j) (remainderCoherent e S r') else 0 :=
        relativeEntry_countMiddle_apply T cap j F a' (remainderCoherent e S r')
      rw [hAct, hAct]
      by_cases ha : level a ≤ cap
      · rw [ite_eq_left ha, ite_eq_left ha, map_smul]
        exact congrArg (_ • ·) (colour_occupation_additive_phase S e he ho hw hs t (a + step j) r).symm
      · rw [ite_eq_right ha, ite_eq_right ha, map_zero]
    exact DFunLike.congr_fun hColumn w
  rw [show P = N.bounded (ind A) from (boundedInd N hA).symm]
  exact (wave_commute N M hPhase (indBB hA)).eq

/-- The full translated contact integrand permits moving a sharp
spectator event from one argument to the other. -/
theorem colour_countContact_additive_event {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) {w : Space3 → ℝ} (hw : Measurable w)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, w k ≠ 0 → e i k = 0)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfB : ∀ᵐ k ∂volume, w k ≠ 0 → f k = 0) (hgB : ∀ᵐ k ∂volume, w k ≠ 0 → g k = 0)
    {A : Set ℝ} (hA : MeasurableSet A) (b : Space3) (u v : H.E) :
    let P := ((sharpAdditiveObservable w hw).spectral S).P A
    let L := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)
    let R := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b)
    let W := countMiddleTranslate S ħ
      (relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j F) b
    ⟪L u, W (R (P v))⟫_ℂ = ⟪L (P u), W (R v)⟫_ℂ := by
  intro P L R W
  let M := relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j F
  have hProbe {p : Amp} (hp : ∀ᵐ k ∂volume, w k ≠ 0 → p k = 0) :
      ∀ᵐ a ∂dm 1, w (a.1 0) ≠ 0 → relativeEntry_countProbe p b a = 0 := by
    have hc : ∀ᵐ k ∂volume, k ∉ {k | w k = 0} → p k = 0 := by
      exact hp
    exact relativeEntry_countProbe_band_support hc b
  have hL (z : H.E) : L (P z) = P (L z) := DFunLike.congr_fun
    (colour_countAnnihilation_additive_event S hw n (relativeEntry_countProbe_memLp hf b)
      (hProbe hfB) hA) z
  have hR (z : H.E) : R (P z) = P (R z) := DFunLike.congr_fun
    (colour_countAnnihilation_additive_event S hw m (relativeEntry_countProbe_memLp hg b)
      (hProbe hgB) hA) z
  have hM (z : H.E) : M (P z) = P (M z) :=
    DFunLike.congr_fun (colour_countMiddle_additive_event S e he ho hw hs cap j F hA) z
  have hS (a : Space3) (z : H.E) : P (countSpatial S ħ a z) = countSpatial S ħ a (P z) :=
    colour_countSpatial_additive_event S hħ hw hA a z
  have hW (z : H.E) : W (P z) = P (W z) := by
    change countSpatial S ħ b (M (countSpatial S ħ (-b) (P z))) =
      P (countSpatial S ħ b (M (countSpatial S ħ (-b) z)))
    rw [← hS, hM, hS]
  have hSelf : P.adjoint = P := ((sharpAdditiveObservable w hw).spectral S).symm _ hA
  rw [hR, hW, hL, ← ContinuousLinearMap.adjoint_inner_left, hSelf]

end QG.Scalar.Dynamics.Radiation
