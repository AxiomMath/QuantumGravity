import QG.Scalar.Laboratory.Communication.Offers.ProgrammeDifference
import QG.Scalar.Laboratory.Communication.Controllers.UniformRowPrice
import QG.Scalar.Laboratory.Communication.Controllers.UniformFrame

/-! Programme row comparisons retain their error after registration. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply
open Scattering.RadialRegistration (base)
open private chartUnitary carry_baseGauge physical_graph from QG.Scalar.Laboratory.Communication.Controllers.UniformRowPrice

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

private theorem carry_rowTest {c : Constants} (r : Registration c) (S : Sectors (base c).H)
    {j k : ℕ} {δ : ℝ} {W Q : Op (base c).H} (h : RowTest (base c) S j k δ W Q) :
    RowTest r.x S j k δ (carry (chartUnitary r) W) Q := by
  obtain ⟨V, hCommute, hNorm, hPhysical, hOrdinary⟩ := h
  have hChart (v : (base c).C.H.E) : r.x.J v = chartUnitary r ((base c).J v) := by
    change r.x.J v = r.x.J ((base c).J.symm ((base c).J v))
    erw [(base c).J.symm_apply_apply]
  refine ⟨carry (chartUnitary r) V, ?_, (carryBound _ _).trans hNorm, ?_, ?_⟩
  · have hPull : pullOp r.x.J (carry (chartUnitary r) V) = pullOp (base c).J V := by
      apply ContinuousLinearMap.ext
      intro v
      change r.x.J.symm (carry (chartUnitary r) V (r.x.J v)) = (base c).J.symm (V ((base c).J v))
      rw [hChart v, carryAt]
      change r.x.J.symm (r.x.J ((base c).J.symm (V ((base c).J v)))) = _
      erw [r.x.J.symm_apply_apply]
    rw [hPull]
    exact hCommute
  · intro v b hv
    obtain ⟨v, rfl⟩ := (chartUnitary r).surjective v
    change ‖carry (chartUnitary r) W (chartUnitary r v) -
      carry (chartUnitary r) V (chartUnitary r v)‖ ≤ δ * b
    rw [carryAt, carryAt, ← map_sub, (chartUnitary r).norm_map]
    exact hPhysical ((physical_graph r S k v b).mp hv)
  · intro v b hv
    have hAt (u : (base c).H.E) : ((S.scaling (physicalS j)).trans r.x.J) u =
        chartUnitary r (((S.scaling (physicalS j)).trans (base c).J) u) :=
      hChart (S.scaling (physicalS j) u)
    let U₀ := (S.scaling (physicalS j)).trans (base c).J
    let R := pullOp (S.scaling (physicalS j)) Q
    have hLeft := (congrArg (carry (chartUnitary r) V) (hAt v)).trans
      (carryAt (chartUnitary r) V (U₀ v))
    calc
      _ = ‖chartUnitary r (V (U₀ v)) - chartUnitary r (U₀ (R v))‖ :=
        congrArg norm (congrArg₂ Sub.sub hLeft (hAt (R v)))
      _ = ‖V (U₀ v) - U₀ (R v)‖ := by rw [← map_sub, (chartUnitary r).norm_map]
      _ ≤ _ := hOrdinary hv

/-- Fix the error sequence and dyad threshold before registration. -/
theorem uniform_programmeDifferences {c : Constants} {n m : ℕ}
    (E₀ : Equipment (baseField c) 1 n) (M : Canonical.Spares.Frame E₀.D m) :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop, ∀ r : Registration c,
      ∀ (E : Equipment r.field (physicalS j) n),
        E.D = ScaledSpares.stageOrdinary (r.equipment E₀) E →
        ∀ {ε : ℝ} (U : Canonical.Timing.StockBand E.modes j ε) {F : Canonical.Spares.Frame U.D m} {order : ℕ}
          (P : Frame U F order),
          P.q = dilate (physicalS j) ∘ referenceQ r.x (physicalS j) M.q →
          P.p = dilate (physicalS j) ∘ referenceP r.x (physicalS j) M.q M.p →
          ∀ G : Unitary r.x.H r.x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes G →
            ∀ Q ∈ E.ordinaryRows,
              RowTests r.x E₀.B j (meterDepth (StageIndex n)) (δ j) (carry G Q) Q := by
  obtain ⟨δ, hRapid, hCompare⟩ := eventually_programmeDifferences E₀ M (baseField c)
  refine ⟨δ, hRapid, hCompare.mono ?_⟩
  intro j hStage r E hD ε U F order P hPq hPp G hG Q hQ
  let U₀ := r.baseBand (A₀ := (r.before E).modes) rfl rfl U
  obtain ⟨F₀, P₀, hRetainQ, hRetainP⟩ := r.baseFrame E U P
  have hPq₀ : P₀.q = dilate (physicalS j) ∘ referenceQ (base c) (physicalS j) M.q :=
    hRetainQ.trans hPq
  have hPp₀ : P₀.p = dilate (physicalS j) ∘ referenceP (base c) (physicalS j) M.q M.p :=
    hRetainP.trans hPp
  have hQ₀ : Q ∈ (r.before E).ordinaryRows := by rwa [r.before_rows E₀ E hD]
  obtain ⟨hForward, hAdjoint⟩ := hStage (r.before E) (r.before_ordinary E₀ E hD)
    U₀ P₀ hPq₀ hPp₀ _ (r.workingGauge E G hG) Q hQ₀
  have hCarry := carry_baseGauge r G Q
  have hCarryAdj := (carryAdj (chartUnitary r) _).trans (congrArg ContinuousLinearMap.adjoint hCarry)
  let test (R : Op r.x.H) := RowTest r.x E₀.B j (meterDepth (StageIndex n)) (δ j) R
  exact ⟨(congrArg (fun R => test R Q) hCarry).mp (carry_rowTest r E₀.B hForward),
    (congrArg (fun R => test R Q.adjoint) hCarryAdj).mp (carry_rowTest r E₀.B hAdjoint)⟩

end QG.Scalar.Measurements.Laboratory
