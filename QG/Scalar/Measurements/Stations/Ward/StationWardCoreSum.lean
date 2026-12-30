import QG.Scalar.Measurements.Stations.Ward.StationWardHalf
import QG.Scalar.Measurements.Stations.Ward.StationWardReflect
import QG.Scalar.Measurements.Stations.Ward.StationWardTimeSum
import QG.Scalar.Measurements.Stations.Ward.StationWardWeights

/-! Synthesis of windowed sources on the smooth annular core, before the face inverses. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The two reading quadratures are complexified after forming the real
physical labels. Only the smooth annular radial inputs will be used. -/
abbrev StationWardColumns :=
  ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ) → RealFrameAmbient

/-- Outside the comparable band use only the positive half weight.
The sign test also covers the zero temporal frequency. -/
structure StationWardExclusion (R A : ℝ) (K : StationWardColumns) : Prop where
  domain : ∀ i x, StationWaveAnnular x → StationWardDomain (K i x)
  sign : ∀ i : ModeIndex × ℤ, 0 ≤ i.2 → ∀ x, StationWaveAnnular x →
    ‖K i x‖ ≤ A * ‖x‖ / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13
  tail : ∀ (i : ModeIndex × ℤ) x, StationWaveAnnular x →
    let k := 1+|(i.2:ℝ)|
    let z := stationWardUp (K i x)
    ‖z - stationWardBand (k/R) (R*k) z‖ ≤
      A * ‖x‖ / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^14

/-- The finite-list advanced response. The derivative estimate is summed
over the active harmonics so it also covers the coupled polar components. -/
def StationWardResponse (T B : ℝ) (K : StationWardColumns) : Prop :=
  ∀ S : Finset (ModeIndex × ℤ), (∀ i ∈ S, i.2 < 0) →
    ∀ x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ), (∀ i, StationWaveAnnular (x i)) →
    ∃ Z V : ModeIndex → ℝ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ m ∈ S.image Prod.fst, ContinuousOn (V m) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt (Z m) (V m t) t) ∧ Z m 0 = 0 ∧ Z m T = 0) ∧
      (∑ m ∈ S.image Prod.fst, ∫ t in (0:ℝ)..T, ‖V m t‖^2) ≤
        B^2 * ∑ i ∈ S, ‖x i‖^2 ∧
      ‖∑ i ∈ S, K i (x i)‖^2 - ‖∑ i ∈ S, K (i.1,-i.2) (stationWaveConj (x i))‖^2 =
        2 * ∑ m ∈ S.image Prod.fst, ∫ t in (0:ℝ)..T,
          (⟪Z m t, stationWavePolynomial T (stationWaveFrequencies S m) (fun n => x (m,n)) t⟫_ℂ).im

theorem stationWardCoreSum {T R A B : ℝ}
    (hT : 0 < T) (hR : 1 < R) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ D > (0:ℝ), ∀ {K : StationWardColumns}, StationWardExclusion R A K →
      StationWardResponse T B K → ∀ (S : Finset (ModeIndex × ℤ))
      (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)), (∀ i, StationWaveAnnular (x i)) →
      ‖∑ i ∈ S, stationWardUp (K i (x i))‖^2 ≤ D * ∑ i ∈ S, ‖x i‖^2 ∧
      ‖∑ i ∈ S, stationWardDown (K i (x i))‖^2 ≤ D * ∑ i ∈ S, (‖x i‖/(1+|(i.2:ℝ)|))^2 := by
  obtain ⟨D,hD,synth⟩ := stationWardWeights hR hA
    (show 0 ≤ 2 * (B*T/Real.pi) by positivity)
  refine ⟨D,hD,?_⟩
  intro K exclude response S x hx
  let v (i : ModeIndex × ℤ) := K (i.1,-i.2) (stationWaveConj (x i))
  refine synth S (fun i => ‖x i‖) (fun i => K i (x i)) v
    (fun i => stationWardUp (K i (x i))) (fun i => stationWardDown (K i (x i)))
    (fun _ _ => norm_nonneg _) (fun i _ => stationWardUp_apply (exclude.domain i _ (hx i)))
    (fun i _ => stationWardDown_apply _) (fun i _ hi => exclude.sign i hi _ (hx i))
    ?_ (fun i _ => exclude.tail i _ (hx i)) ?_
  · intro i _ hi
    simpa only [v,Int.cast_neg,abs_neg,LinearIsometry.norm_map] using
      exclude.sign (i.1,-i.2) (neg_nonneg.mpr hi.le) _ (hx i).conj
  · intro H hH L _ hL
    obtain ⟨Z,V,path,cost,signed⟩ := response L (fun i hi => (hL i hi).1) x hx
    have h := stationWardTimeSum hT hH hB L hL x Z V path cost
    rw [add_comm,← sub_le_iff_le_add,signed,
      mul_div_assoc (2:ℝ) (B*T/Real.pi) H,mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h) (by norm_num)

end QG.Scalar.Measurements.Stations
