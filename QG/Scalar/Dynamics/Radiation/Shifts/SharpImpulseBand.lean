import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShellRapid
import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
import QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector

/-! Physical spectral projections for the energy outside a main frequency band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Canonical.BodyPlacement
open private impulseActiveObservable impulseActiveWeight impulseActiveWeight_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private mass_mul_length from QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem impulseOutside_measurable (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet {k : Space3 | frequency c k ∉ I} :=
  (hI.preimage (measurable_const.mul continuous_norm.measurable)).compl

/-- Physical free energy of the legs whose frequency lies outside the
main band. The paper's frequency sum equals this energy divided by c.mass. -/
def impulseOutsideEnergy (S : Sectors H) (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) :
    Spectrum H := impulseActiveEnergy S c.hbar (impulseOutside_measurable c hI)

private theorem impulseOutside_value (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {n : ℕ} (k : Shell n) :
    (impulseActiveObservable c.hbar (impulseOutside_measurable c hI)).value n k =
      c.mass * (responseBandSums c I k).1 := by
  change (∑ i, impulseActiveWeight c.hbar {k : Space3 | frequency c k ∉ I} (k i)) =
    c.mass * ∑ i, if frequency c (k i) ∈ I then 0 else frequency c (k i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : frequency c (k i) ∈ I
  · simp [impulseActiveWeight, hi]
  · unfold impulseActiveWeight
    rw [indicator_of_mem (show k i ∈ {k : Space3 | frequency c k ∉ I} from hi),
      ite_eq_right hi]
    change c.hbar * ‖k i‖ = c.mass * (c.length * ‖k i‖)
    rw [← mul_assoc, mass_mul_length]

/-- Its spectral compression is the coefficientwise cutoff on the
same frequency sum on every physical sector. -/
theorem impulseOutside_spectral_event (S : Sectors H) (c : Constants) {I : Set ℝ}
    (hI : MeasurableSet I) {D : Set ℝ} (hD : MeasurableSet D) (v : H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, S.wave n ((impulseOutsideEnergy S c hI).P D v) k =
      if c.mass * (responseBandSums c I k).1 ∈ D then S.wave n v k else 0 := by
  filter_upwards [(impulseActiveObservable c.hbar (impulseOutside_measurable c hI)).spectral_event
    S D hD n v] with k hk
  rw [impulseOutside_value c hI k] at hk
  exact hk

/-- Every measurable outside-energy projection is contractive. -/
theorem impulseOutside_projection_contract (S : Sectors H) (c : Constants) {I : Set ℝ}
    (hI : MeasurableSet I) {D : Set ℝ} (hD : MeasurableSet D) (v : H.E) :
    ‖(impulseOutsideEnergy S c hI).P D v‖ ≤ ‖v‖ := by
  let E := impulseOutsideEnergy S c hI
  change ‖E.P D v‖ ≤ ‖v‖
  rw [← boundedInd _ hD, ← one_mul ‖v‖]
  exact (E.bounded (ind D)).le_of_opNorm_le
    (boundedNorm _ (indBB hD) zero_le_one fun e => by by_cases he : e ∈ D <;> simp [ind, he]) v

/-- An outside cap in frequency units is equivalent to the spectral cap
at the corresponding physical energy, with no restriction on the energy inside I. -/
theorem impulseOutside_cap_iff (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {I : Set ℝ} (hI : MeasurableSet I) (A : ℝ) (v : x.H.E) :
    (impulseOutsideEnergy S c hI).P (Iic (c.mass * A)) v = v ↔
      Supported x v (fun _ k _ => (responseBandSums c I k).1 ≤ A) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hv (n : ℕ) := impulseOutside_spectral_event S c hI measurableSet_Iic v n
    (D := Iic (c.mass * A))
  constructor
  · intro h n
    rw [hF]
    filter_upwards [hv n] with k hk σ hσ
    rw [h] at hk
    by_contra hCap
    have hOut : c.mass * (responseBandSums c I k).1 ∉ Iic (c.mass * A) :=
      fun hInside => hCap ((mul_le_mul_iff_right₀ hm).mp hInside)
    rw [ite_eq_right hOut] at hk
    exact hσ (congrFun hk σ)
  · intro h
    apply S.ext
    intro n
    have hs := h n
    rw [hF] at hs
    filter_upwards [hv n, hs] with k hk hs
    rw [hk]
    split_ifs with hIn
    · rfl
    · symm
      funext σ
      by_contra hn
      exact hIn (mul_le_mul_of_nonneg_left (hs σ hn) hm.le)

private theorem impulseOutside_mono (c : Constants) {I J : Set ℝ} (hIJ : I ⊆ J)
    {n : ℕ} (k : Shell n) : (responseBandSums c J k).1 ≤ (responseBandSums c I k).1 := by
  change (∑ i, if frequency c (k i) ∈ J then 0 else frequency c (k i)) ≤
    ∑ i, if frequency c (k i) ∈ I then 0 else frequency c (k i)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : frequency c (k i) ∈ I
  · simp [hi, hIJ hi]
  · by_cases hj : frequency c (k i) ∈ J
    · rw [ite_eq_left hj, ite_eq_right hi]
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    · simp [hi, hj]

/-- If the impulse stays outside the measurable main band, the outside
projection above d^β has a rapid norm bound for either orientation. -/
theorem shifted_impulse_band_missed (a : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {r R α β δ N K M : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    (hGap : α < β) (hδ : 0 < δ) (hN : 0 ≤ N) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t d : ℝ}, 1 ≤ L → |b| ≤ M → |t| ≤ K*|b| →
      1 ≤ d → L ≤ d^(1/δ) → ∀ (B : WhiteBasis) {I : Set ℝ} (hI : MeasurableSet I),
      (∀ k ∈ impulseAnnulus r R L, frequency c k ∉ I) →
      ∀ {A : ℝ}, 1+L*b^2 ≤ c.mass * A → c.mass * A ≤ d^α →
      ∀ {v : x.H.E}, Supported x v (fun _ k _ => (responseBandSums c I k).1 ≤ A) →
        let E := impulseOutsideEnergy S c hI
        let U := a.W S B (dilate L ((L*t) • f))
        let price := C*d^(-N)*‖v‖
        ‖E.P (Ioi (d^β)) (U v)‖ ≤ price ∧ ‖E.P (Ioi (d^β)) (U.symm v)‖ ≤ price := by
  obtain ⟨C,hC,hTail⟩ := shifted_impulse_active_tail_rapid a S hf hr hR hBand hGap hδ hN hK hM
  refine ⟨C, hC, ?_⟩
  intro L b t d hL hb ht hd hLd B I hI hMiss A hA hAd v hv
  exact hTail hL hb ht hd hLd B (impulseOutside_measurable c hI) hMiss hA hAd
    ((impulseOutside_cap_iff S hF hI A v).2 hv)

/-- After including the entire impulse annulus in an enlarged measurable
main band, the incident outside cap is preserved at the same value in both directions. -/
theorem shifted_impulse_band_enlarged (a : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (B : WhiteBasis) {r R L : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)
    {I J : Set ℝ} (hIJ : I ⊆ J) (hJ : MeasurableSet J)
    (hCover : ∀ k ∈ impulseAnnulus r R L, frequency c k ∈ J) {A : ℝ} {v : x.H.E}
    (hv : Supported x v (fun _ k _ => (responseBandSums c I k).1 ≤ A)) :
    let E := impulseOutsideEnergy S c hJ
    let U := a.W S B (dilate L ((L*t) • f))
    E.P (Iic (c.mass * A)) (U v) = U v ∧ E.P (Iic (c.mass * A)) (U.symm v) = U.symm v := by
  intro E U
  have hv' : Supported x v (fun _ k _ => (responseBandSums c J k).1 ≤ A) :=
    fun n => (hv n).mono fun k hk σ hσ => (impulseOutside_mono c hIJ k).trans (hk σ hσ)
  have hCap := (impulseOutside_cap_iff S hF hJ A v).2 hv'
  have hWeight (k : Space3) (hk : k ∈ impulseAnnulus r R L) :
      impulseActiveWeight c.hbar {k | frequency c k ∉ J} k = 0 :=
    indicator_of_notMem (fun h : frequency c k ∉ J => h (hCover k hk)) _
  have h := impulse_exterior_event a S B hr hR hL hf hBand t
    (impulseActiveWeight_measurable c.hbar (impulseOutside_measurable c hJ)) hWeight
    (measurableSet_Iic (a := c.mass * A)) v
  change E.P (Iic (c.mass * A)) (U v) = U (E.P (Iic (c.mass * A)) v) ∧
    E.P (Iic (c.mass * A)) (U.symm v) = U.symm (E.P (Iic (c.mass * A)) v) at h
  rw [show E.P (Iic (c.mass * A)) v = v from hCap] at h
  exact h

end QG.Scalar.Dynamics.Radiation
