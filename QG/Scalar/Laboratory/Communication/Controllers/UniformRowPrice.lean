import QG.Scalar.Laboratory.Communication.Offers.ProgrammePrice
import QG.Scalar.Laboratory.Communication.Controllers.UniformChargeBefore

/-! Programme row prices on the elementary chart hold uniformly after registration. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

private abbrev chartUnitary {c : Constants} (r : Registration c) : Unitary (base c).H r.x.H :=
  (base c).J.symm.trans r.x.J

/-- The same ordinary working gauge read in the elementary physical coordinates. -/
theorem Registration.workingGauge {c : Constants} (r : Registration c) {S : ℝ} {n : ℕ}
    (E : Equipment r.field S n) (G : Unitary r.x.H r.x.H) (hG : QG.Scalar.Laboratory.LabWorkingGauge E.modes G) :
    QG.Scalar.Laboratory.LabWorkingGauge (r.before E).modes (G.trans (r.x.J.symm.trans (base c).J)) := by
  intro i t v
  have line (f : Amp) (hf : Amplitude f) (h : r.field.W f (G v) = G (r.x.F.D f v)) :
      (baseField c).W f ((base c).J (r.x.J.symm (G v))) =
        (base c).J (r.x.J.symm (G ((base c).F.D f v))) := by
    have hActual := Fields.field_action r.x E.a E.B E.b E.hx r.field hf (r.x.J.symm (G v))
    rw [r.x.J.apply_symm_apply] at hActual
    have hMapped := congrArg r.x.J.symm (hActual.symm.trans h)
    rw [r.x.J.symm_apply_apply] at hMapped
    have hBase := Fields.field_action (base c) E.a E.B E.b
      (show (base c).θ.boundary = E.a.boundary E.B E.b from E.hx) (baseField c) hf (r.x.J.symm (G v))
    exact hBase.trans (congrArg (base c).J hMapped)
  exact ⟨line _ (amplitude_smul (t : ℂ) (E.modes.skew.1 i).1) (hG i t v).1,
    line _ (amplitude_smul (t : ℂ) (E.modes.skew.1 i).2) (hG i t v).2⟩

private theorem carry_baseGauge {c : Constants} (r : Registration c)
    (G : Unitary r.x.H r.x.H) (Q : Op r.x.H) :
    carry (chartUnitary r) (carry (G.trans (r.x.J.symm.trans (base c).J)) Q) = carry G Q := by
  let G₀ := G.trans (r.x.J.symm.trans (base c).J)
  have hAt (v : r.x.H.E) : chartUnitary r (G₀ v) = G v := by
    change r.x.J ((base c).J.symm ((base c).J (r.x.J.symm (G v)))) = G v
    exact (congrArg r.x.J ((base c).J.symm_apply_apply (r.x.J.symm (G v)))).trans
      (r.x.J.apply_symm_apply (G v))
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := G.surjective w
  calc
    carry (chartUnitary r) (carry G₀ Q) (G v) = chartUnitary r (carry G₀ Q (G₀ v)) := by
      rw [← hAt v, carryAt]
    _ = G (Q v) := by rw [carryAt, hAt]
    _ = carry G Q (G v) := (carryAt G Q v).symm

private theorem physical_graph {c : Constants} (r : Registration c) (S : Sectors (base c).H)
    (p : ℝ) (v : (base c).H.E) (b : ℝ) :
    (physicalSpectrum r.x S).graphBound p (chartUnitary r v) b ↔
      (physicalSpectrum (base c) S).graphBound p v b := by
  rw [physicalSpectrum_graphBound_iff r.x S, physicalSpectrum_graphBound_iff (base c) S]
  change (S.jointEnergy c.hbar 1).graphBound p (r.x.J.symm (r.x.J ((base c).J.symm v))) b ↔ _
  erw [r.x.J.symm_apply_apply]

private theorem carry_rowPrice {c : Constants} (r : Registration c) (S : Sectors (base c).H)
    {n m : ℕ} {C : ℝ} {W : Op (base c).H} (h : RowPrice (physicalSpectrum (base c) S) n m C W) :
    RowPrice (physicalSpectrum r.x S) n m C (carry (chartUnitary r) W) := by
  intro v b hv
  obtain ⟨v, rfl⟩ := (chartUnitary r).surjective v
  rw [carryAt]
  exact (physical_graph r S m _ _).mpr (h ((physical_graph r S n _ _).mp hv))

/-- Fix the price exponent and dyad threshold before the registration. -/
theorem uniform_programmePrices {c : Constants} {n : ℕ} (E₀ : Equipment (baseField c) 1 n)
    (l : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ r : Registration c,
      ∀ (E : Equipment r.field (physicalS j) n),
        E.D = ScaledSpares.stageOrdinary (r.equipment E₀) E →
        ∀ G : Unitary r.x.H r.x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes G →
          ∀ Q ∈ E.ordinaryRows,
            RowPrice (physicalSpectrum r.x E₀.B) (priceDepth (StageIndex n) l) l
              ((j : ℝ)^d) (carry G Q) ∧
            RowPrice (physicalSpectrum r.x E₀.B) (priceDepth (StageIndex n) l) l
              ((j : ℝ)^d) (carry G Q).adjoint := by
  obtain ⟨d, hPrice⟩ := eventually_programmePrices E₀ (baseField c) l
  refine ⟨d, hPrice.mono ?_⟩
  intro j hStage r E hD G hG Q hQ
  have hQ₀ : Q ∈ (r.before E).ordinaryRows := by rwa [r.before_rows E₀ E hD]
  obtain ⟨hForward, hAdjoint⟩ := hStage (r.before E) (r.before_ordinary E₀ E hD) _
    (r.workingGauge E G hG) Q hQ₀
  have h₁ := carry_rowPrice r E₀.B hForward
  have h₂ := carry_rowPrice r E₀.B hAdjoint
  let price := RowPrice (physicalSpectrum r.x E₀.B) (priceDepth (StageIndex n) l) l ((j : ℝ)^d)
  have hCarry := carry_baseGauge r G Q
  have hCarryAdj := (carryAdj (chartUnitary r) _).trans (congrArg ContinuousLinearMap.adjoint hCarry)
  exact ⟨(congrArg price hCarry).mp h₁, (congrArg price hCarryAdj).mp h₂⟩

end QG.Scalar.Measurements.Laboratory
