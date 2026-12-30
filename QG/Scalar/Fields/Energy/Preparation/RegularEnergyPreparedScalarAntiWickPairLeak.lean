import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairCoherent
import QG.Spectral.Continuous

/-! Spatial leakage of the original wide plateau on a normalized coherent column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel BH Boson Recognition Removal QG.Spectral
open private boundedAdd from QG.Spectral.Continuous

variable {H : Hilbert} {ι : Type*}

/-- A fixed scalar spatial profile multiplies the original Fock vector. -/
def regularPairScalarColumn (b : Lp ℂ 2 (volume : Measure Space3)) (v : H.E) :
    Lp H.E 2 (volume : Measure Space3) :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLp b

private theorem regularPairScalarColumn_ae (b : Lp ℂ 2 (volume : Measure Space3)) (v : H.E) :
    regularPairScalarColumn b v =ᵐ[volume] fun y => b y • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp b

private theorem regularPairScalarColumn_norm (b : Lp ℂ 2 (volume : Measure Space3)) (v : H.E) :
    ‖regularPairScalarColumn b v‖ ≤ ‖b‖ * ‖v‖ := by
  rw [mul_comm]
  simpa [regularPairScalarColumn] using
    (ContinuousLinearMap.toSpanSingleton ℂ v).norm_compLp_le b

private theorem regularPairCut_split (D : Spectrum H) (d : ℝ) (v : H.E) :
    D.P (Iic d) v + D.P (Ioi d) v = v := by
  have h : ind (Iic d) + ind (Ioi d) = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ≤ d
    · simp [ind, he, not_lt_of_ge he]
    · simp [ind, he, lt_of_not_ge he]
  rw [← boundedInd D measurableSet_Iic, ← boundedInd D measurableSet_Ioi,
    ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Ioi), h, boundedOne]

private theorem regularPairCut_projection_norm (D : Spectrum H) (d : ℝ) :
    ‖D.P (Ioi d)‖ ≤ 1 := by
  rw [← boundedInd D measurableSet_Ioi]
  exact boundedNorm D (indBB measurableSet_Ioi) zero_le_one (fun l => by
    by_cases hl : l ∈ Ioi d <;> simp [ind, hl])

private theorem regularPairCut_ae (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (probe : ι → Amp) (A : RegularCutPairAnalysis H ι)
    (hA : RegularCutPairRealizes S c s j wide probe A) (i k : ι) (v : H.E) :
    ∀ᵐ y : Space3 ∂volume, ∀ n,
      S.wave n (A i k v y) =ᵐ[volume] regularCutPairSector S c s j n wide (probe i) (probe k) v y := by
  filter_upwards [hA i k v] with y hy
  intro n
  exact (hy n).mono fun _ hq => funext hq

/-- The wide-cut spatial column and the coherent removal eigenvalue
differ only on the strict outgoing active-energy tail. The incoming
cost is the actual tail at the edge lowered by the two removed legs. -/
theorem regularCutPairAnalysis_coherent_wide_leak (S : Sectors H) (c : Constants)
    (s : Schedule) (j : ℕ) (h : ℝ) (wide : Plateau) (probe : ι → Amp)
    (A : RegularCutPairAnalysis H ι) (hA : RegularCutPairRealizes S c s j wide probe A)
    (i k : ι) (L : ℝ)
    (hi : ∀ q p, q ∉ regularRemovalAnnulus c s j L → probe i q p = 0)
    (hk : ∀ q p, q ∉ regularRemovalAnnulus c s j L → probe k q p = 0)
    {f : Amp} (hf : Amplitude f)
    (hb : MemLp (regularCoherentPairValue j (probe i) (probe k) f) 2 volume) :
    let D := (activeObservable c (s.band j) (r j)).spectral S
    let cap := wide.edge j - 2 * ((s.band j) ^ 2 / (r j) ^ 2)
    let u := (S.fock h).D f (S.fock h).o
    let b := hb.toLp (regularCoherentPairValue j (probe i) (probe k) f)
    ‖A i k u - regularPairScalarColumn b u‖ ≤
      (‖A i k‖ + ‖b‖) * Real.sqrt ((D.law u).real (Ioi cap)) := by
  intro D cap u b
  let E := activeObservable c (s.band j) (r j)
  let P := D.P (Ioi cap)
  let Q := P.compLpL 2 (volume : Measure Space3)
  let low := D.P (Iic cap) u
  let high := P u
  let B := fun v : H.E => regularPairScalarColumn b v
  have hSplit : low + high = u := regularPairCut_split D cap u
  have hQ (v : Lp H.E 2 (volume : Measure Space3)) :
      Q v =ᵐ[volume] fun y => P (v y) := P.coeFn_compLpL v
  have hB (v : H.E) : B v =ᵐ[volume] fun y =>
      regularCoherentPairValue j (probe i) (probe k) f y • v := by
    filter_upwards [regularPairScalarColumn_ae b v, hb.coeFn_toLp] with y h₁ h₂
    rw [h₁]
    exact congrArg (· • v) h₂
  have hProjB : Q (B u) = B high := by
    apply Lp.ext
    filter_upwards [hQ (B u), hB u, hB high] with y hq hb₁ hb₂
    rw [hq, hb₁, hb₂, map_smul]
  have hProjLow : Q (A i k low) = 0 := by
    apply Lp.ext
    filter_upwards [hQ (A i k low), regularPairCut_ae S c s j wide probe A hA i k low,
      Lp.coeFn_zero H.E 2 (volume : Measure Space3)] with y hq hAlo hzero
    rw [hq, hzero]
    apply S.ext
    intro n
    have hs := E.spectral_event S (Ioi cap) measurableSet_Ioi n (A i k low y)
    have hLo := regularCutPairSector_sharp_input_zero_above S c s j n wide (probe i) (probe k) cap u y
    have hZero : S.wave n (0 : H.E) =ᵐ[volume] 0 := by
      simpa using S.wave_smul n (0 : ℂ) (0 : H.E)
    filter_upwards [hs, hLo, hAlo n, hZero] with q h₁ h₂ h₃ h₄
    change S.wave n (P (A i k low y)) q =
      (if E.value n q ∈ Ioi cap then S.wave n (A i k low y) q else 0) at h₁
    change S.wave n (P (A i k low y)) q = S.wave n (0 : H.E) q
    rw [h₁, h₄]
    by_cases hcap : E.value n q ∈ Ioi cap
    · rw [ite_eq_left hcap, h₃]
      exact h₂ hcap
    · rw [ite_eq_right hcap]
      rfl
  have hProjA : Q (A i k u) = Q (A i k high) := by
    rw [← hSplit, map_add, map_add, hProjLow, zero_add]
  have hFix : Q (A i k u - B u) = A i k u - B u := by
    apply Lp.ext
    filter_upwards [hQ (A i k u - B u), Lp.coeFn_sub (A i k u) (B u),
      regularPairCut_ae S c s j wide probe A hA i k u, hB u] with y hq hd hAu hBu
    rw [hq, hd, Pi.sub_apply]
    apply S.ext
    intro n
    let w := A i k u y - B u y
    have hs := E.spectral_event S (Ioi cap) measurableSet_Ioi n w
    have hBelow := regularCutPairSector_eq_uncut_below S c s j n wide L (probe i) (probe k) hi hk u y
    have hUncut := regularUncutPairSector_coherent S h j n (probe i) (probe k) hf y
    have hWaveB := S.wave_smul n (regularCoherentPairValue j (probe i) (probe k) f y) u
    have hWaveW : S.wave n w =ᵐ[volume] S.wave n (A i k u y) - S.wave n (B u y) := by
      have h₁ := S.wave_add n (A i k u y) ((-1 : ℂ) • B u y)
      have h₂ := S.wave_smul n (-1 : ℂ) (B u y)
      filter_upwards [h₁, h₂] with q h₁ h₂
      change S.wave n (A i k u y + (-1 : ℂ) • B u y) q =
        S.wave n (A i k u y) q + S.wave n ((-1 : ℂ) • B u y) q at h₁
      rw [h₂] at h₁
      simpa [w, sub_eq_add_neg] using h₁
    filter_upwards [hs, hBelow, hUncut, hWaveB, hAu n, hWaveW] with q hspec hlow huncut hscalar ha hw
    change S.wave n (P w) q =
      (if E.value n q ∈ Ioi cap then S.wave n w q else 0) at hspec
    change S.wave n (P w) q = S.wave n w q
    rw [hspec]
    by_cases hcap : E.value n q ∈ Ioi cap
    · rw [ite_eq_left hcap]
    · have he : E.value n q ≤ cap := le_of_not_gt hcap
      have hBa : S.wave n (B u y) q =
          (regularCoherentPairValue j (probe i) (probe k) f y • S.wave n u) q := by
        rw [hBu]
        exact hscalar
      rw [ite_eq_right hcap, hw, Pi.sub_apply, ha, hlow he, huncut, hBa, sub_self]
  have hNormQ : ‖Q‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := (volume : Measure Space3)) P).trans
      (regularPairCut_projection_norm D cap)
  have hMass : ‖high‖ = Real.sqrt ((D.law u).real (Ioi cap)) := by
    rw [D.mass u (Ioi cap) measurableSet_Ioi, Real.sqrt_sq (norm_nonneg _)]
  calc
    ‖A i k u - B u‖ = ‖Q (A i k high) - B high‖ := by
      rw [← hFix, map_sub, hProjA, hProjB]
    _ ≤ ‖Q (A i k high)‖ + ‖B high‖ := norm_sub_le _ _
    _ ≤ ‖A i k‖ * ‖high‖ + ‖b‖ * ‖high‖ := by
      have hLift := Q.le_of_opNorm_le hNormQ (A i k high)
      rw [one_mul] at hLift
      exact add_le_add (hLift.trans ((A i k).le_opNorm high)) (regularPairScalarColumn_norm b high)
    _ = _ := by rw [← add_mul, hMass]

end QG.Scalar.Fields
