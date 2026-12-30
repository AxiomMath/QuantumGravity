import QG.Scalar.Laboratory.Communication.Apertures.IncidentPairing
import QG.Scalar.Laboratory.Controls.LabClockFit
import QG.Boson.Diagonal
import QG.Boson.Cone

/-! Resolve the incident signs by testing the adjoint synthesis on
the complementary permutation-invariant shell event. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply
open private QG.Scalar.Laboratory.labelHead QG.Scalar.Laboratory.labelBand_high QG.Scalar.Laboratory.labelBand_unique from QG.Scalar.Laboratory.Controls.LabFrameOccupation
open private QG.Scalar.Laboratory.clock_mass_units from QG.Scalar.Laboratory.Controls.LabClockFit

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {c : Constants} {x : Realized c} {j n : ℕ}

private def signedSupport (c : Constants) (j : ℕ) (k : Shell n) : Prop :=
  ∃ e : Fin 40 ↪ Fin n, ∀ i, |c.length * ‖k (e i)‖ - bandSlot j i| < (j : ℝ)^(-3:ℤ) ∧
    0 < side i * k (e i) 2

private theorem signedSupport_measurable (c : Constants) (j n : ℕ) :
    MeasurableSet {k : Shell n | signedSupport c j k} := by
  rw [show {k : Shell n | signedSupport c j k} =
    ⋃ e : Fin 40 ↪ Fin n, ⋂ i, {k : Shell n |
      |c.length * ‖k (e i)‖ - bandSlot j i| < (j : ℝ)^(-3:ℤ) ∧ 0 < side i * k (e i) 2}
      by ext k; simp [signedSupport]]
  refine MeasurableSet.iUnion fun e => MeasurableSet.iInter fun i => ?_
  have hm : Measurable (fun k : Shell n => side i * k (e i) 2) := by fun_prop
  exact MeasurableSet.inter (measurableSet_lt
    (((measurable_pi_apply (e i)).norm.const_mul c.length).sub_const (bandSlot j i)).abs
      measurable_const) (measurableSet_lt measurable_const hm)

private def signObservable (c : Constants) (j : ℕ) : ShellObservable Bool where
  value _ k := if signedSupport c j k then true else false
  measurable n := measurable_const.ite (signedSupport_measurable c j n) measurable_const
  perm n σ k := by
    have he : signedSupport c j (k ∘ σ) ↔ signedSupport c j k := by
      constructor
      · rintro ⟨e, h⟩
        exact ⟨e.trans σ.toEmbedding, h⟩
      · rintro ⟨e, h⟩
        exact ⟨e.trans σ.symm.toEmbedding, fun i => by simpa using h i⟩
    simp only [he]

private theorem signedSupport_append (E : Envelopes)
    (hSign : ∀ i, ∀ k ∈ tsupport (packetAmp c E j i), 0 < side i * k 2)
    {p : Forty} (k : Shell n) (hp : highSupport c j p)
    (hProd : (∏ i, packetAmp c E j i (p i) sc) ≠ 0) :
    signedSupport c j (Fin.append p k) := by
  refine ⟨QG.Scalar.Laboratory.labelHead n, fun i => ?_⟩
  change |c.length * ‖Fin.append p k (Fin.castAdd n i)‖ - bandSlot j i| < _ ∧
    0 < side i * Fin.append p k (Fin.castAdd n i) 2
  rw [Fin.append_left]
  refine ⟨hp i, hSign i _ (subset_closure ?_)⟩
  exact fun hz => (Finset.prod_ne_zero_iff.mp hProd i (Finset.mem_univ i)) (congrFun hz sc)

private theorem incident_signs {D : Labels x j} {E : Envelopes} {b u : x.H.E}
    (hSign : ∀ i, ∀ k ∈ tsupport (packetAmp c E j i), 0 < side i * k 2)
    (h : highColumn D (fun X => packet E j X • u) b) (n : ℕ) :
    ∀ᵐ k ∂volume, ¬signedSupport c j k → x.F.wave n b k = 0 := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let A := signObservable c j
  let P := (A.spectral S).P {false}
  let z := P b
  have hm : MeasurableSet ({false} : Set Bool) := measurableSet_singleton _
  have hWave (m : ℕ) : ∀ᵐ k ∂volume, x.F.wave m z k =
      if signedSupport c j k then 0 else x.F.wave m b k := by
    filter_upwards [A.spectral_event S _ hm m b] with k hk
    change S.wave m ((A.spectral S).P {false} b) k =
      if signedSupport c j k then 0 else S.wave m b k
    rw [hk]
    by_cases hs : signedSupport c j k <;> simp [A, signObservable, hs]
  have hRead (m : ℕ) : ∀ᵐ p : Forty ∂volume, (∏ i, packetAmp c E j i (p i) sc) ≠ 0 →
      x.F.wave m (D.momentum z p) =ᵐ[volume] 0 := by
    have ha := Measure.ae_ae_of_ae_prod
      ((Scattering.fin_append_volume_preserving (V := Space3) 40 m).quasiMeasurePreserving.ae
        ((hWave (40 + m)).and (D.selects (40 + m) z)))
    filter_upwards [(D.reads z).2.2 m, ha] with p hRead ha hProd
    filter_upwards [hRead, ha] with k hk ha
    funext a
    rw [hk, splitHigh]
    split_ifs with hp
    · have hs := signedSupport_append E hSign k hp hProd
      simp only [ha.2, ha.1, ite_eq_left hs, Pi.zero_apply, ite_self, mul_zero]
    · rfl
  have hPair : ⟪P b, b⟫_ℂ = 0 := by
    rw [h.2, incident_pairing]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_all_iff.mpr hRead] with p hp
    by_cases hProd : (∏ i, packetAmp c E j i (p i) sc) = 0
    · simp [hProd]
    have hz : D.momentum (P b) p = 0 := wave_eq_zero x.F _ (fun m => hp m hProd)
    simp [hz]
  have hP : IsStarProjection P := ⟨by
    change P * P = P
    unfold P
    rw [← (A.spectral S).inter _ _ hm hm, inter_self], (A.spectral S).symm _ hm⟩
  have hz : z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have he : P (P b) = P b := DFunLike.congr_fun hP.isIdempotentElem.eq b
    change ⟪P b, P b⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hP.isSelfAdjoint.star_eq, he, hPair]
  have hzWave : x.F.wave n z =ᵐ[volume] 0 := by
    rw [hz]
    simpa using S.wave_smul n 0 0
  filter_upwards [hWave n, hzWave] with k hk h0 hs
  exact (ite_eq_right hs).symm.trans (hk.symm.trans h0)

private theorem shellStock_of_signed (hj : 2 ≤ j) {k : Shell n} {a : Spins n}
    (hm : multiplier c j k a) (hs : signedSupport c j k) : shellStock c j k a := by
  obtain ⟨b, hb, hspin, hlow, hsum, hrest⟩ := hm
  obtain ⟨e, he⟩ := hs
  have heq : e = b := by
    apply Function.Embedding.ext
    intro l
    have hr := QG.Scalar.Laboratory.labelBand_high hj (he l).1
    have hm : e l ∈ Set.range b := by
      by_contra hh
      exact (not_lt_of_ge hr.le) (hlow _ hh)
    obtain ⟨i, hi⟩ := hm
    have hs := hb i
    change |c.length * ‖k (b i)‖ - bandSlot j i| < _ at hs
    rw [hi] at hs
    exact hi.symm.trans (congrArg b (QG.Scalar.Laboratory.labelBand_unique hj hs (he l).1))
  subst e
  have hu (i : Fin n) : c.hbar * ‖k i‖ / c.mass = c.length * ‖k i‖ := by
    have hc := QG.Scalar.Laboratory.clock_mass_units c
    rw [div_mul_eq_mul_div, div_eq_iff c.quantum.ne', one_mul] at hc
    have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
    rw [div_eq_iff hMass.ne', ← hc]
    ring
  unfold shellStock
  simp only [hu]
  refine ⟨b, fun i => ⟨hspin i, hb i, ?_⟩, ?_, hlow, hrest⟩
  · have hi := (he i).2
    unfold side at hi
    split_ifs at hi ⊢ <;> simpa using hi
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hr : i ∈ Set.range b
    · obtain ⟨l, rfl⟩ := hr
      have hx : 1 < c.length * ‖k (b l)‖ := QG.Scalar.Laboratory.labelBand_high hj (hb l)
      simp [hx.not_gt]
    · rw [ite_eq_left (hlow i hr), ite_eq_left hr]

/-- Every incident adjoint synthesis is supported on the exact signed
forty-leg stock, even when some low components miss the multiplier. -/
theorem incident_stock_support {D : Labels x j} {E : Envelopes} {b u : x.H.E}
    (hj : 2 ≤ j) (hSign : ∀ i, ∀ k ∈ tsupport (packetAmp c E j i), 0 < side i * k 2)
    (h : highColumn D (fun X => packet E j X • u) b) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ a, ¬shellStock c j k a → x.F.wave n b k a = 0 := by
  filter_upwards [D.selects n b, incident_signs hSign h n] with k hk hs a ha
  rw [selected_of_highColumn h] at hk
  rcases em (signedSupport c j k) with hgood | hbad
  · exact (hk a).trans (ite_eq_right (fun hm => ha (shellStock_of_signed hj hm hgood)))
  · rw [hs hbad]
    rfl

end QG.Scalar.Measurements.Laboratory
