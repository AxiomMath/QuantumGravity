import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateClassicalReference
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateGridReference

/-! Both canonical information tests at their registered physical mean. -/

noncomputable section

open scoped Classical ENNReal

namespace QG.Scalar.Laboratory.OneDateOrdinaryGuard

open QG.ScalarModel QG.ScalarModel.Comm QG.Boson QG.Witness

/-- The two native information converses at one common exponent and
constant. The input mean is the actual registered energy of the
original state. The field projections in the component hypothesis
are the literal dyads of the ordinary guarded observable. -/
theorem gridInformationBound {c : Constants} {x : Realized c} (G : OneDateOrdinaryGuard)
    (ratio K Kinfo : ℝ) (hratio : 1 ≤ ratio) (hK : 0 ≤ K) (hInfo : 1 ≤ Kinfo) :
    ∃ C ≥ 0, ∀ {M N : Algebra x.H} {B m μ : ℝ}, M = commutant N →
      1 ≤ B → 1 ≤ m → 0 < μ → B ≤ ratio * m →
      (∀ ρ : State x.H, MeanBound ρ x.D.energy (m * c.mass) →
        MeanBound ρ (G.lowerSpectrum x.F) (K * m)) →
      (∀ ρ : State x.H, MeanBound ρ x.D.energy (m * c.mass) →
        ∀ j : Bool × ℕ, 0 < dyadMass ρ (G.gridDyad x.F j.1 j.2) →
        ∀ (ρ' : State x.H) (I' : ℝ≥0∞),
        (∀ T, dyadRead ρ (G.gridDyad x.F j.1 j.2) T =
          (dyadMass ρ (G.gridDyad x.F j.1 j.2) : ℂ) * ρ'.read T) →
        referenceTest M ρ' I' →
        I' ≤ ENNReal.ofReal (Kinfo * oneDateComponentProfile B m j.1 ((2 : ℝ)^j.2))) →
      ∀ {qu : Bool} {I : ℝ≥0∞}, information x M qu m I →
        I ≤ ENNReal.ofReal (C * m ^ (65/32 : ℝ)) := by
  obtain ⟨C, hC, hBound⟩ := G.gridReferenceInformationBound x.F ratio K Kinfo hratio hK hInfo
  refine ⟨C, hC, ?_⟩
  intro M N B m μ hMN hB hm hμ hBm hMean hComponent qu I hI
  cases qu
  · obtain ⟨a, n, D, hPrice, rfl⟩ := hI
    exact hBound hB hm hμ hBm (hMean _ hPrice) (hComponent _ hPrice)
      (measurementGain_referenceTest D a N hMN)
  · obtain ⟨ρ, hPrice, hRef⟩ := hI
    exact hBound hB hm hμ hBm (hMean ρ hPrice) (hComponent ρ hPrice) hRef

end QG.Scalar.Laboratory.OneDateOrdinaryGuard
