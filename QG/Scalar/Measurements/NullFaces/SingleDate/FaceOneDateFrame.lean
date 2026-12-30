import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateInformation
import QG.Witness.Frames

/-! The physical observation and price in the same ordinary chart. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Scalar.Records

variable {H R L : Hilbert}

private def referenceFrameSplit (U : Unitary H H) (X : Split H R L) : Split H R L where
  pair v r := X.pair (U.symm v) r
  inner v r w s := by rw [X.inner, U.symm.inner_map_map]
  full := by
    have h :
        {z | ∃ v r, z = X.pair (U.symm v) r} = {z | ∃ v r, z = X.pair v r} := by
      ext z
      constructor
      · rintro ⟨v, r, hz⟩
        exact ⟨U.symm v, r, hz⟩
      · rintro ⟨v, r, hz⟩
        exact ⟨U v, r, by simpa only [LinearIsometryEquiv.symm_apply_apply] using hz⟩
    rw [h]
    exact X.full
  left := postChannel X.left (rotation U)
  right := X.right
  first T v r := by
    rw [postChannel_pull, rotationPull, X.first]
    change X.pair (U.symm (T (U (U.symm v)))) r = _
    rw [U.apply_symm_apply]
  second T v r := X.second T (U.symm v) r

/-- The field changes coordinates, while the joint stock, reference
register, joint extraction and relative information remain the same. -/
theorem referenceTest_inFrame (U : Unitary H H) {M : Algebra H} {ρ : State H} {I : ℝ≥0∞}
    (h : referenceTest M ρ I) :
    referenceTest (pullOp U.symm '' M) (inFrame U ρ) I := by
  obtain ⟨R, L, X, ω, hρ, n, E, Y, D, Λ, τ, hD, hAct, hτ, hI⟩ := h
  let X' := referenceFrameSplit U X
  let D' := postChannel (rotation U.symm) D
  have hX (T : Op H) : X'.left.pull T = X.left.pull (pullOp U T) := by
    change (postChannel X.left (rotation U)).pull T = _
    rw [postChannel_pull, rotationPull]
  have hD' (T : Op (Dits n)) : D'.pull T = pullOp U.symm (D.pull T) := by
    change (postChannel (rotation U.symm) D).pull T = _
    rw [postChannel_pull, rotationPull]
  refine ⟨R, L, X', ω, ?_, n, E, Y, D', Λ, τ, ?_, ?_, hτ, hI⟩
  · intro T
    rw [pushed U ρ T, hX]
    exact hρ _
  · intro T
    exact ⟨D.pull T, hD T, (hD' T).symm⟩
  · refine ⟨⟨D', fun _ => rfl⟩, hAct.2.1, hAct.2.2.1, fun P Q => ?_⟩
    rw [hX, hD', cancelPull]
    exact hAct.2.2.2 P Q

/-- A uniform form comparison on the original physical vectors charges
the lower spectrum of every normal stock in the ordinary chart. -/
theorem oneDateLowerMean_inFrame {c : Constants} {x : Realized c}
    (G : OneDateOrdinaryGuard) (U : Unitary x.H x.H) {K m : ℝ} (hK : 0 ≤ K)
    (hform : ∀ v : x.H.E,
      (∫⁻ e, ENNReal.ofReal e ∂(G.lowerSpectrum x.F).law (U v)) ≤
        ENNReal.ofReal K * (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law v))
    {ρ : State x.H} (hprice : MeanBound ρ x.D.energy (m * c.mass)) :
    MeanBound (inFrame U ρ) (G.lowerSpectrum x.F) ((K * c.mass) * m) := by
  refine ⟨?_, by rw [mul_assoc, mul_comm c.mass]; exact mul_nonneg hK hprice.2⟩
  have hMean : (inFrame U ρ).mean (G.lowerSpectrum x.F) ≤
      ENNReal.ofReal K * ρ.mean x.D.energy := by
    rw [trueMean, trueMean, stateLaw, stateLaw, lintegral_sum_measure, lintegral_sum_measure,
      ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun j => hform (ρ.vec j)
  refine hMean.trans ?_
  rw [mul_assoc, mul_comm c.mass, ENNReal.ofReal_mul hK]
  gcongr
  exact hprice.1

namespace OneDateOrdinaryGuard

/-- Both native information tests in the actual physical frame, using
the ordinary dyads on the pulled-back stock. The cut and physical mark
are related by the same unitary used on the whole price form. -/
theorem gridInformationBound_inFrame {c : Constants} {x : Realized c} (G : OneDateOrdinaryGuard)
    (ratio K Kinfo : ℝ) (hratio : 1 ≤ ratio) (hK : 0 ≤ K) (hInfo : 1 ≤ Kinfo) :
    ∃ C ≥ 0, ∀ (U : Unitary x.H x.H) {M N : Algebra x.H} {B m : ℝ},
      M = commutant N → 1 ≤ B → 1 ≤ m → B ≤ ratio * m →
      (∀ v : x.H.E, (∫⁻ e, ENNReal.ofReal e ∂(G.lowerSpectrum x.F).law (U v)) ≤
        ENNReal.ofReal K * (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law v)) →
      (∀ ρ : State x.H, MeanBound ρ x.D.energy (m * c.mass) →
        ∀ j : Bool × ℕ, 0 < dyadMass (inFrame U ρ) (G.gridDyad x.F j.1 j.2) →
        ∀ (ρ' : State x.H) (I' : ℝ≥0∞),
        (∀ T, dyadRead (inFrame U ρ) (G.gridDyad x.F j.1 j.2) T =
          (dyadMass (inFrame U ρ) (G.gridDyad x.F j.1 j.2) : ℂ) * ρ'.read T) →
        referenceTest (pullOp U.symm '' M) ρ' I' →
        I' ≤ ENNReal.ofReal (Kinfo * oneDateComponentProfile B m j.1 ((2 : ℝ)^j.2))) →
      ∀ {qu : Bool} {I : ℝ≥0∞}, information x M qu m I →
        I ≤ ENNReal.ofReal (C * m ^ (65/32 : ℝ)) := by
  obtain ⟨C, hC, hBound⟩ := G.gridReferenceInformationBound x.F ratio (K * c.mass) Kinfo
    hratio (mul_nonneg hK (Real.sqrt_nonneg _)) hInfo
  refine ⟨C, hC, ?_⟩
  intro U M N B m hMN hB hm hBm hform hComponent qu I hI
  have hApply (ρ : State x.H) (hPrice : MeanBound ρ x.D.energy (m * c.mass))
      (hRef : referenceTest M ρ I) : I ≤ ENNReal.ofReal (C * m ^ (65/32 : ℝ)) :=
    hBound hB hm zero_lt_one hBm (oneDateLowerMean_inFrame G U hK hform hPrice)
      (hComponent ρ hPrice) (referenceTest_inFrame U hRef)
  cases qu
  · obtain ⟨a, n, D, hPrice, rfl⟩ := hI
    exact hApply a.average hPrice (measurementGain_referenceTest D a N hMN)
  · obtain ⟨ρ, hPrice, hRef⟩ := hI
    exact hApply ρ hPrice hRef

end OneDateOrdinaryGuard

end QG.Scalar.Laboratory
