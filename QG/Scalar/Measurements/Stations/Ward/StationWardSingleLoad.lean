import QG.Scalar.Measurements.Stations.Ward.StationWardSignalList
import QG.Scalar.Measurements.Stations.Ward.StationWardMasterLoad
import QG.Scalar.Measurements.Stations.Waves.StationWaveProbePair
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialPair

/-! A single loaded master mode paired against the radial Fourier datum. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators Classical ContDiff InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}

theorem StationRankCone.MasterRead.singleLoad {C : StationRankCone D B θ u v H}
    {f : Amp} {Z : ModeIndex → QuotientPoint → ℝ} (read : C.MasterRead f Z)
    {T : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ))
    (w : ModeIndex → QuotientPoint → ℂ)
    (hw : ∀ j t, ⇑(stationWavePolynomial T (stationWaveFrequencies {i} j)
      (fun _ => y) t) =ᵐ[volume] fun r => w j (t,r))
    (P : ℂ → ℝ) (hp : P ∈ ({Complex.re,Complex.im} : Set (ℂ → ℝ))) :
    P (stationWaveSignal T ψ (Z i.1) i.2 y) =
      ∑ j ∈ ({i} : Finset (ModeIndex × ℤ)).image Prod.fst, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
        Z j (t,r) * stationWaveLoad ψ (P ∘ w j) (t,r) := by
  obtain ⟨W, hPositive, hAxis, hMatch⟩ := read.regularRepresentative i.1
  have hRegular (q : QuotientPoint) (ht₀ : 0 ≤ q.1) (hCone : q.1+q.2 ≤ b)
      (hr : 0 ≤ q.2) : ContDiffAt ℝ 1 W q := by
    rcases q with ⟨t,r⟩
    rcases hr.eq_or_lt with hZero | hPos
    · change 0 = r at hZero
      subst r
      exact (hAxis t ⟨ht₀, by simpa only [add_zero] using hCone⟩).1
    · exact hPositive (t,r) ht₀ hCone hPos
  obtain ⟨path, _, hPath, _, _, _, _, hLoad, _, _⟩ :=
    stationWardLoad hb cut hRegular (fun t h => (hAxis t h).2) hMatch
  let G := stationWavePolynomial T (stationWaveFrequencies {i} i.1) (fun _ => y)
  let A (t : ℝ) := ⟪stationWaveComplex (path t), G t⟫_ℂ
  have hPair :
      ⟪stationWaveCoeff ht (fun _ => path) i,y⟫_ℂ = ∫ t in (0:ℝ)..T, A t := by
    simpa only [Finset.sum_singleton, Finset.image_singleton, sub_zero, A, G] using
      stationWavePolynomialPair ht (fun _ => path) (fun _ => hPath) {i} (fun _ => y)
  have hSignal : stationWaveSignal T ψ (Z i.1) i.2 y = ∫ t in (0:ℝ)..T, A t :=
    (stationWaveCoeff_signal ht ψ (Z i.1) (fun _ => path) i hPath hLoad
      (x := y) EventuallyEq.rfl).symm.trans hPair
  have hG : Continuous G := by
    unfold G stationWavePolynomial
    exact continuous_const.smul (continuous_finsetSum _ fun n _ =>
      ((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).smul continuous_const)
  have hA : IntervalIntegrable A volume 0 T :=
    ((stationWaveComplex.continuous.comp hPath).inner (𝕜 := ℂ) hG).intervalIntegrable 0 T
  have hPoint (t : ℝ) (ht' : t ∈ uIcc 0 T) :
      (A t).re = (∫ r in (0:ℝ)..b, Z i.1 (t,r) * stationWaveLoad ψ (Complex.re ∘ w i.1) (t,r)) ∧
      (A t).im = (∫ r in (0:ℝ)..b, Z i.1 (t,r) * stationWaveLoad ψ (Complex.im ∘ w i.1) (t,r)) := by
    have htIcc : t ∈ Icc 0 T := by simpa only [uIcc_of_le ht.le] using ht'
    simpa only [A, sub_zero] using
      stationWaveProbePair ht hb htIcc cut (Z i.1) (w i.1) (hLoad t) (hw i.1 t)
  simp only [Finset.image_singleton, Finset.sum_singleton, hSignal]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hA]
    exact intervalIntegral.integral_congr fun t ht' => (hPoint t ht').1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hA]
    exact intervalIntegral.integral_congr fun t ht' => (hPoint t ht').2

end QG.Scalar.Measurements.Stations
