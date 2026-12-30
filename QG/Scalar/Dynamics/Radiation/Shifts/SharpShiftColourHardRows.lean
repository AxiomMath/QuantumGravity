import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourAdditiveRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin

/-! Locality of the contact rows with respect to exterior spin events. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Removal Oscillator QG.Spectral QG.Scalar.Microscopic QG.Scalar.Records
open private housingSectors frequencySplit_exists from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_spin_left from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private remainderCoherent remainderCoherent_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickOccupation_column_pair from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private local_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private countSpatial countSpatial_wave from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

variable {H : Hilbert} {X : Type} [MeasurableSpace X]

theorem colour_spin_diagonal (S : Sectors H) (A : SpinShellObservable X)
    {D : Set X} (hD : MeasurableSet D) (U : Op H) {f : ∀ n, Shell n → ℂ}
    (hU : ∀ n v, ∀ᵐ k ∂volume, S.wave n (U v) k = f n k • S.wave n v k) (v : H.E) :
    let P := (A.spectral S).P D
    P (U v) = U (P v) := by
  intro P
  apply S.ext
  intro n
  filter_upwards [A.event S D hD (U v) n, hU n v, hU n (P v), A.event S D hD v n]
    with k hp hu hup hv
  funext σ
  rw [hp σ, hup, Pi.smul_apply, hu, Pi.smul_apply, hv σ]
  by_cases hk : A.value k σ ∈ D <;> simp [hk]

/-- A one-leg contraction cannot read the inserted leg in an exterior event. -/
theorem colour_countAnnihilation_spin_event (S : Sectors H) (A : SpinShellObservable X)
    {V : Set Space3}
    (hJoin : ∀ (n : ℕ) (a : Modes 1) (x : Modes n), a.1 0 ∈ V →
      A.value (join a x).1 (join a x).2 = A.value x.1 x.2)
    (n : ℕ) {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1))
    (hsupp : ∀ᵐ a ∂dm 1, a.1 0 ∉ V → K a = 0)
    {D : Set X} (hD : MeasurableSet D) :
    let P := (A.spectral S).P D
    (relativeEntry_countAnnihilation S n hK).comp P =
      P.comp (relativeEntry_countAnnihilation S n hK) := by
  intro P
  let L := relativeEntry_countAnnihilation S n hK
  ext v
  change L (P v) = P (L v)
  apply S.ext
  intro m
  have hp := A.event S D hD (L v) m
  by_cases hmn : m = n
  · subst m
    have hEvent : ∀ᵐ q ∂volume, S.wave (1+n) (P v) q =
        fun σ => if A.value q σ ∈ D then S.wave (1+n) v q σ else 0 :=
      (A.event S D hD v (1+n)).mono fun _ h => funext h
    have hj := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
      S.wave (1+n) (P v) (join a x).1 (join a x).2 =
        if A.value (join a x).1 (join a x).2 ∈ D then
          S.wave (1+n) v (join a x).1 (join a x).2 else 0)
      (ae_join (d := 1) (n := n) hEvent)
    filter_upwards [hp, hj, relativeEntry_countAnnihilation_wave S n hK (P v),
      relativeEntry_countAnnihilation_wave S n hK v] with q hq hj hl hr
    funext p
    rw [hl, hq p, hr]
    change (∫ a, K a * Removal.raw (S.wave (1+n) (P v)) a (q,p) ∂dm 1) =
      if A.value q p ∈ D then (relativeEntry_countContract K (S.wave (1+n) v)) q p else 0
    by_cases hqD : A.value q p ∈ D
    · rw [ite_eq_left hqD]
      apply integral_congr_ae
      filter_upwards [hj p, hsupp] with a hja hs
      by_cases ha : a.1 0 ∈ V
      · rw [hJoin n a (q,p) ha, ite_eq_left hqD] at hja
        simp only [Removal.raw, hja]
      · simp [hs ha]
    · rw [ite_eq_right hqD, ← integral_zero (μ := dm 1) (G := ℂ)]
      apply integral_congr_ae
      filter_upwards [hj p, hsupp] with a hja hs
      by_cases ha : a.1 0 ∈ V
      · rw [hJoin n a (q,p) ha, ite_eq_right hqD] at hja
        simp [Removal.raw, hja]
      · simp [hs ha]
  · filter_upwards [hp, countAnnihilation_other S n m hmn hK (P v),
      countAnnihilation_other S n m hmn hK v] with q hq hl hr
    funext p
    rw [hl, hq p, hr]
    split <;> rfl

private def colour_shifted_remainder {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    {f : Amp} (hf : Amplitude f) (hOrth : ∀ i, pairAmp (e i) f = 0)
    (r : RemainderAmplitude e) : RemainderAmplitude e :=
  ⟨⟨f + r.val.val, amplitude_add hf r.val.property⟩, fun i => by
    rw [pair_add_right hf r.val.property (he i), hOrth i, r.property i, add_zero]⟩

private theorem colour_occupation_exteriorWeyl (S : Sectors H)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    {f : Amp} (hf : Amplitude f) (hOrth : ∀ i, pairAmp (e i) f = 0)
    (a : Occupation d) (r : RemainderAmplitude e) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    S.displacement f (T.V a (remainderCoherent e S r)) =
      shiftCoeff f r.val.val • T.V a (remainderCoherent e S (colour_shifted_remainder e he hf hOrth r)) := by
  intro T
  let r' := colour_shifted_remainder e he hf hOrth r
  apply ext_inner_right ℂ
  have hEq : innerSL ℂ (S.displacement f (T.V a (remainderCoherent e S r))) =
      innerSL ℂ (shiftCoeff f r.val.val • T.V a (remainderCoherent e S r')) := by
    apply onTotal S.total
    rintro ⟨g,hg⟩
    change ⟪S.displacement f (T.V a (remainderCoherent e S r)), S.expVec g⟫_ℂ =
      ⟪shiftCoeff f r.val.val • T.V a (remainderCoherent e S r'), S.expVec g⟫_ℂ
    calc
      _ = ⟪T.V a (remainderCoherent e S r), (S.displacement f).symm (S.expVec g)⟫_ℂ := by
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          (S.displacement f).inner_map_map (T.V a (remainderCoherent e S r))
            ((S.displacement f).symm (S.expVec g))
      _ = _ := by
        rw [S.displacement_symm hf, S.ordinary (amplitude_neg hf) hg, inner_smul_right,
          inner_smul_left, wickOccupation_column_pair S e he ho a
            (r := r) (amplitude_add (amplitude_neg hf) hg),
          wickOccupation_column_pair S e he ho a (r := r') hg]
        have hneg (u : Amp) : pairAmp u (-f) = -pairAmp u f := by
          rw [← neg_one_smul ℂ f, pair_smul_right, neg_one_mul]
        have hneg' (u : Amp) : pairAmp (-f) u = -pairAmp f u := by
          rw [← neg_one_smul ℂ f, pair_smul_left, map_neg, map_one, neg_one_mul]
        simp_rw [pair_add_right (amplitude_neg hf) hg (he _), hneg, hOrth, neg_zero, zero_add]
        change _ * (_ * Complex.exp (pairAmp r.val.val (-f+g))) =
          _ * (_ * Complex.exp (pairAmp (f+r.val.val) g))
        rw [mul_left_comm, mul_left_comm (conj (shiftCoeff f r.val.val))]
        congr 1
        rw [shiftCoeff, shiftCoeff, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
        apply congrArg Complex.exp
        rw [pair_add_right (amplitude_neg hf) hg r.val.property,
          pair_add_left hf r.val.property hg, hneg, hneg', hneg]
        simp only [map_sub, map_neg, map_div₀, map_ofNat, pair_conj, hneg']
        ring
  exact fun w => DFunLike.congr_fun hEq w

/-- The middle creator acts on the active factor of the same physical split as the event. -/
theorem colour_countMiddle_spin_event {c : Constants} {x : Realized c}
    {V : Set Space3} (hV : MeasurableSet V) (A : SpinShellObservable X)
    (hA : A.ignoresActive V) {D : Set X} (hD : MeasurableSet D)
    {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0)
    (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) :
    let S := housingSectors x
    let P := (A.spectral S).P D
    let M := relativeEntry_countMiddle (relativeEntry_wickOccupationColumns S e he ho) cap j F
    M.comp P = P.comp M := by
  intro S P M
  let T := relativeEntry_wickOccupationColumns S e he ho
  have hW (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0) :
      ∀ v, M (S.displacement f v) = S.displacement f (M v) := by
    have hOrth (i : Fin d) : pairAmp (e i) f = 0 := local_pair_zero (hs i) hfV
    have hAct (a : Occupation d) (r : RemainderAmplitude e) :
        M (T.V a (remainderCoherent e S r)) = if level a ≤ cap then
          ((F (level a) * Real.sqrt ((a j : ℝ)+1) : ℝ) : ℂ) •
            T.V (a + step j) (remainderCoherent e S r) else 0 :=
      relativeEntry_countMiddle_apply T cap j F a (remainderCoherent e S r)
    let W := unitaryOp (S.displacement f)
    have hTotal : M.comp W = W.comp M := by
      apply onTotal (wickOccupation_total T)
      rintro ⟨a,v⟩
      have hCol : (M.comp W).comp (T.V a).toContinuousLinearMap =
          (W.comp M).comp (T.V a).toContinuousLinearMap := by
        apply onTotal (remainderCoherent_total e S)
        intro r
        change M (S.displacement f (T.V a (remainderCoherent e S r))) =
          S.displacement f (M (T.V a (remainderCoherent e S r)))
        rw [colour_occupation_exteriorWeyl S e he ho hf hOrth, map_smul, hAct, hAct]
        split_ifs
        · rw [map_smul, colour_occupation_exteriorWeyl S e he ho hf hOrth, smul_comm]
        · simp
      exact DFunLike.congr_fun hCol v
    exact fun v => DFunLike.congr_fun hTotal v
  have hKeep (v : x.H.E) (hv : v ∈ sharpOffBand S Vᶜ) : M v ∈ sharpOffBand S Vᶜ := by
    have hv' := (sharpOffBand S Vᶜ).starProjection_eq_self_iff.mpr hv
    apply (sharpOffBand S Vᶜ).starProjection_eq_self_iff.mp
    rw [impulse_active_projection S hV] at hv' ⊢
    let b : Space3 → ℝ := Vᶜ.indicator fun _ => 1
    have hb : Measurable b := measurable_const.indicator hV.compl
    have hm (i : Fin d) : ∀ᵐ k ∂volume, b k ≠ 0 → e i k = 0 := (hs i).mono fun k hk hn => by
      apply hk
      intro h
      exact hn (indicator_of_notMem (notMem_compl_iff.mpr h) _)
    have hLabel : sharpBandCount Vᶜ hV.compl = sharpAdditiveObservable b hb := by
      rfl
    rw [hLabel] at hv' ⊢
    let Q := ((sharpAdditiveObservable b hb).spectral S).P ({0} : Set ℝ)
    change Q (M v) = M v
    have hc : M.comp Q = Q.comp M :=
      colour_countMiddle_additive_event S e he ho hb hm cap j F (measurableSet_singleton (0 : ℝ))
    have hh : M (Q v) = Q (M v) := DFunLike.congr_fun hc v
    rw [← hh, hv']
  let J := (frequencySplit_exists S hV).choose
  obtain ⟨R,hR,_⟩ := impulse_local_split S hV M hW hKeep
  obtain ⟨L,hL⟩ := impulse_spin_left hV A hA hD (x := x)
  change M = J.right.pull R at hR
  change P = J.left.pull L at hL
  rw [hR, hL]
  exact (split_commute J L R).symm.eq

end QG.Scalar.Dynamics.Radiation
