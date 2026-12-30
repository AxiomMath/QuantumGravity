import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageSaturation

/-! Physical stage Wick operators with the two lower edges, each between
the original free-energy cuts. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)

local notation "P" => x.F.energy.P (Iic (c.mass * (4*a*r)))
local notation "U" => x.F.scaling r
local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "W[" L "," hL "," β "," ps "]" =>
  trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps

/-- The same dilation acts on every unchanged occupation in both copies. -/
def trialStagePhysicalTaylorWick (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) : Op x.H :=
  P * carry U (W[L,hL,β,ps]) * P

theorem trialStagePhysicalTaylorWick_spec (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) (ϑ : Canonical.LogMass.Cutoff) :
    let T := trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps
    IsSelfAdjoint T ∧
      (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
      decaysOnFree x T := by
  let N := carry U (W[L,hL,β,ps])
  obtain ⟨hs₀, hq₀, hd₀⟩ := trialStageTaylorWickAtLowerEdge_spec x F j hj ha hq hr L hL β ps ϑ
  obtain ⟨hs, hCharge, hd⟩ := trialFockDilation_operator x (zero_lt_one.trans_le hr) hs₀ hq₀ hd₀
  change IsSelfAdjoint N at hs
  have hP := x.F.energy.symm (Iic (c.mass * (4*a*r))) measurableSet_Iic
  have hc (t : ℝ) : Commute P (x.F.free t : Op x.H) :=
    QG.Scalar.Fields.bounded_commutes_of_events x.F.energy P
      (fun V hV => projectionsCommute x.F.energy measurableSet_Iic hV) (forwardBB c.hbar t)
  refine ⟨?_, ?_, ?_⟩
  · show star (P * N * P) = P * N * P
    rw [star_mul, star_mul, hP.star_eq, hs.star_eq, ← mul_assoc]
  · intro B hB
    have hPC : Commute P (x.F.charge.P (Prod.snd ⁻¹' B)) := by
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact projectionsCommute x.F.charge (measurable_fst measurableSet_Iic) (measurable_snd hB)
    exact (hPC.mul_left (hCharge B hB)).mul_left hPC
  · intro out v
    have h := (P).continuous.tendsto 0 |>.comp (hd out (P v))
    rw [map_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    change P (N (x.F.free t (P v))) = P (N (P (x.F.free t v)))
    have he := DFunLike.congr_fun (hc t).eq v
    change P (x.F.free t v) = x.F.free t (P v) at he
    rw [he]

/-- The first copy of the fixed-stage construction recovers the earlier
dyadic interaction using its original bias coefficient. -/
theorem trialStagePhysicalTaylorWick_one {M : UpperMesh} (d : Design c M) {m : ℕ}
    (A : Data x d.windows a m) (i : ℕ) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm) :
    trialStagePhysicalTaylorWick x A.profiles (d.windows.stage (scale i))
      (A.stage_min _ (by unfold scale; positivity)) A.a_pos (q := 1) le_rfl
      (show 1 ≤ scale i from one_le_pow₀ (by norm_num)) L hL
      (Real.sqrt a * Real.exp (-(d.windows.stage (scale i) : ℝ)/2)) ps =
        trialDyadicTaylorWick x d A i L hL ps := by
  unfold trialStagePhysicalTaylorWick trialDyadicTaylorWick
  rw [trialStageTaylorWickAtLowerEdge_one, trialNormalizedTaylorWick_eq_stage]

/-- On a lower-energy column the exact word can be evaluated without
any internal (4ar) cuts. This holds for either copy and either insertion. -/
theorem trialStagePhysicalTaylorWick_saturation (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N)
    (b : ℝ) (p : ℝ[X])
    (hb : b + (p.natDegree : ℝ) * (c.hbar * ((N+3 : ℕ) : ℝ) * R / r) ≤ c.mass*(4*a*r)) :
    Polynomial.aeval (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps) p *
      x.F.energy.P (Iic b) =
      Polynomial.aeval (carry U (W[L,hL,β,ps])) p * x.F.energy.P (Iic b) := by
  unfold trialStagePhysicalTaylorWick
  have h := trialFockDilation_transfer x (zero_lt_one.trans_le hr)
    (trialStageTaylorWickAtLowerEdge_transfer x F j hj ha hq hr L hL β ps N hN)
  apply h.compressed_aeval ?_ b _ p hb
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hR : 0 ≤ R := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg c.quantum.le (Nat.cast_nonneg _)) hR)
    (zero_le_one.trans hr)

end QG.Scalar.Scattering
