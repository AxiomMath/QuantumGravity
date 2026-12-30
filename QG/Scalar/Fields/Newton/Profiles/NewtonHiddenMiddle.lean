import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
import QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw

/-! Coherent factorization of the finite occupation middle across a measurable band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Microscopic Oscillator

open private pairAmp_portSum_left remainderCoherent remainderCoherent_total
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickOccupationIndex wickOccupation_column_pair
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
open private countMiddleOccupations countMiddleEmbedding
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private indicator_amp from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ} (S : Sectors H) (e : Fin d → Amp)
  (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private def middleModes (p : Amp) : Amp :=
  portSum e (Finsupp.equivFunOnFinite.symm (fun i => pairAmp (e i) p))

include he in
private theorem middleModes_valid (p : Amp) : Amplitude (middleModes e p) :=
  portSum_valid e he _

include he ho in
private def middleRemainder {p : Amp} (hp : Amplitude p) : RemainderAmplitude e :=
  ⟨⟨p - middleModes e p, amplitude_sub hp (middleModes_valid e he p)⟩, fun i => by
    have h := pair_add_right (middleModes_valid e he p)
      (amplitude_sub hp (middleModes_valid e he p)) (he i)
    rw [add_comm (middleModes e p), sub_add_cancel, middleModes,
      pairAmp_portSum_right e he ho] at h
    change pairAmp (e i) p = pairAmp (e i) p + _ at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)⟩

include he in
private theorem middleModes_pair_remainder (p : Amp) (r : RemainderAmplitude e) :
    pairAmp (middleModes e p) r.val.val = 0 := by
  simp [middleModes, pairAmp_portSum_left e he _ r.val.property, r.property]

include he in
private theorem middleRemainder_pair_modes (p : Amp) (r : RemainderAmplitude e) :
    pairAmp r.val.val (middleModes e p) = 0 := by
  rw [← pair_conj, middleModes_pair_remainder e he, map_zero]

private theorem middleRemainder_add_modes {p : Amp} (hp : Amplitude p) :
    middleModes e p + (middleRemainder e he ho hp).val.val = p := by
  change middleModes e p + (p - middleModes e p) = p
  rw [add_comm, sub_add_cancel]

private theorem middleRemainder_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (middleRemainder e he ho hf).val.val (middleRemainder e he ho hg).val.val =
      pairAmp f g - pairAmp (middleModes e f) (middleModes e g) := by
  let rf := middleRemainder e he ho hf
  let rg := middleRemainder e he ho hg
  have h : pairAmp f g = pairAmp (middleModes e f) (middleModes e g) +
        pairAmp rf.val.val rg.val.val := by
    calc
      pairAmp f g = pairAmp (middleModes e f + rf.val.val) (middleModes e g + rg.val.val) := by
        rw [middleRemainder_add_modes e he ho, middleRemainder_add_modes e he ho]
      _ = _ := by
        rw [pair_add_left (middleModes_valid e he f) rf.val.property
            (amplitude_add (middleModes_valid e he g) rg.val.property),
          pair_add_right (middleModes_valid e he g) rg.val.property (middleModes_valid e he f),
          pair_add_right (middleModes_valid e he g) rg.val.property rf.val.property,
          middleModes_pair_remainder e he, middleRemainder_pair_modes e he, add_zero, zero_add]
  rw [h, add_sub_cancel_left]

private def middleCoefficient (p : Amp) (a : Occupation d) : ℂ :=
  visitOccupationCoefficient (fun i => pairAmp (e i) p) (wickOccupationIndex a)

private theorem middleColumn_adjoint_coherent (a : Occupation d) {p : Amp} (hp : Amplitude p) :
    (countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a).adjoint (S.expVec p) =
      middleCoefficient e p a • remainderCoherent e S (middleRemainder e he ho hp) := by
  let r := middleRemainder e he ho hp
  let C := relativeEntry_wickOccupationColumns S e he ho
  let E := countMiddleEmbedding C a
  let r' : C.rem.E := remainderCoherent e S r
  have h : innerSL ℂ (E.adjoint (S.expVec p)) =
      innerSL ℂ (middleCoefficient e p a • r') := by
    apply onTotal (remainderCoherent_total e S)
    intro t
    have hp' : pairAmp t.val.val p = pairAmp t.val.val r.val.val := calc
      _ = pairAmp t.val.val (middleModes e p + r.val.val) := by
        rw [middleRemainder_add_modes e he ho]
      _ = _ := by
        rw [pair_add_right (middleModes_valid e he p) r.val.property t.val.property,
          middleRemainder_pair_modes e he, zero_add]
    let t' : C.rem.E := remainderCoherent e S t
    change ⟪E.adjoint (S.expVec p), t'⟫_ℂ = ⟪middleCoefficient e p a • r', t'⟫_ℂ
    rw [E.adjoint_inner_left]
    have hcol : ⟪E t', S.expVec p⟫_ℂ = ⟪t', middleCoefficient e p a • r'⟫_ℂ := by
      rw [inner_smul_right]
      change ⟪(relativeEntry_wickOccupationColumns S e he ho).V a
          (remainderCoherent e S t), S.expVec p⟫_ℂ =
        middleCoefficient e p a * ⟪S.expVec t.val.val, S.expVec r.val.val⟫_ℂ
      rw [wickOccupation_column_pair S e he ho a t hp, hp',
        S.coherent_pair t.val.property r.val.property]
      rfl
    simpa only [inner_conj_symm] using congrArg conj hcol
  exact ext_inner_right ℂ fun t => DFunLike.congr_fun h t

private theorem middleCoherent_pair (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec f, relativeEntry_countMiddle
      (relativeEntry_wickOccupationColumns S e he ho) cap j F (S.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f g - pairAmp (middleModes e f) (middleModes e g)) *
        ∑ a ∈ countMiddleOccupations cap,
          ((F (level a) * Real.sqrt ((a j : ℝ) + 1) : ℝ) : ℂ) *
            conj (middleCoefficient e f (a + step j)) * middleCoefficient e g a := by
  simp only [relativeEntry_countMiddle, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    inner_sum, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left,
    middleColumn_adjoint_coherent S e he ho (a + step j) hf,
    middleColumn_adjoint_coherent S e he ho a hg]
  let C := relativeEntry_wickOccupationColumns S e he ho
  let u : C.rem.E := remainderCoherent e S (middleRemainder e he ho hf)
  let v : C.rem.E := remainderCoherent e S (middleRemainder e he ho hg)
  change ((F (level a) * Real.sqrt ((a j : ℝ) + 1) : ℝ) : ℂ) *
    ⟪middleCoefficient e f (a + step j) • u, middleCoefficient e g a • v⟫_ℂ = _
  rw [inner_smul_right, inner_smul_left]
  have h : ⟪u, v⟫_ℂ =
        Complex.exp (pairAmp f g - pairAmp (middleModes e f) (middleModes e g)) := by
    rw [← middleRemainder_pair e he ho hf hg]
    exact S.coherent_pair (middleRemainder e he ho hf).val.property
      (middleRemainder e he ho hg).val.property
  rw [h]
  ring

private theorem middleMode_pair_indicator {V : Set Space3}
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) (p : Amp) (i : Fin d) :
    pairAmp (e i) (V.indicator p) = pairAmp (e i) p := by
  apply integral_congr_ae
  filter_upwards [hs i] with k hk
  by_cases h : k ∈ V
  · rw [indicator_of_mem h]
  · simp [hk h]

private theorem middlePair_indicator_split {V : Set Space3} (hV : MeasurableSet V)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp f g = pairAmp (Vᶜ.indicator f) (Vᶜ.indicator g) +
      pairAmp (V.indicator f) (V.indicator g) := by
  rw [pairAmp, pairAmp, pairAmp, ← integral_add
    (amplitude_integrable (indicator_amp hV.compl hf) (indicator_amp hV.compl hg))
    (amplitude_integrable (indicator_amp hV hf) (indicator_amp hV hg))]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro k
  by_cases hk : k ∈ V <;> simp [hk]

/-- A finite-mode count middle supported on a measurable band acts only on
the band factor of a coherent pairing. -/
theorem newton_hidden_middle_coherent
    (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    {V : Set Space3} (hV : MeasurableSet V)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let S := completedSectors
    let T := relativeEntry_countMiddle
      (relativeEntry_wickOccupationColumns S e he ho) cap j F
    ⟪S.expVec f, T (S.expVec g)⟫_ℂ =
      ⟪S.expVec (Vᶜ.indicator f), S.expVec (Vᶜ.indicator g)⟫_ℂ *
        ⟪S.expVec (V.indicator f), T (S.expVec (V.indicator g))⟫_ℂ := by
  dsimp only
  have hm (p : Amp) : middleModes e (V.indicator p) = middleModes e p := by
    simp only [middleModes, middleMode_pair_indicator e hs]
  have hc (p : Amp) (a : Occupation d) :
      middleCoefficient e (V.indicator p) a = middleCoefficient e p a := by
    simp only [middleCoefficient, middleMode_pair_indicator e hs]
  rw [middleCoherent_pair _ e he ho cap j F hf hg,
    middleCoherent_pair _ e he ho cap j F (indicator_amp hV hf) (indicator_amp hV hg),
    completedSectors.coherent_pair (indicator_amp hV.compl hf) (indicator_amp hV.compl hg),
    hm, hm, middlePair_indicator_split hV hf hg, add_sub_assoc, Complex.exp_add, mul_assoc]
  simp only [hc]

end QG.Scalar.Fields
