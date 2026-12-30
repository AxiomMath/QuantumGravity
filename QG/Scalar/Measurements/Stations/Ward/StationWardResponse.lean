import QG.Scalar.Measurements.Stations.Ward.StationWardPaths
import QG.Scalar.Measurements.Stations.Ward.StationWardDriveSum
import QG.Scalar.Measurements.Stations.Ward.StationWardCutCurrent
import QG.Scalar.Measurements.Stations.Ward.StationWardCutRead
import QG.Scalar.Measurements.Stations.Ward.StationWardLoadedForce
import QG.Scalar.Measurements.Stations.Ward.StationWardPhysical

/-! The finite-list advanced comparison from physical quadratures of
the actual Green fields, before using the positive inverse. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open scoped Classical InnerProductSpace
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)

/-- The constant is chosen before the mark, the frame, the angular
list and the test inputs. The two advanced fields use the same high
pairs as the two skew readings at the equator. -/
theorem stationWardResponse {T h b N M : ℝ} (ht : 0 < T) (hT : T < h) (hb : h < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    (hN : 1 ≤ N) (hM : N ≤ M) :
    ∃ U > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {τ a : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B}
      (R : StationRankBox D B), θ ∈ closedBall p B.r →
    ∀ (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
    C.Bounds M →
    StationWaveControl b 0 N 0 (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) →
    ∀ {L : ℝ}, 1 ≤ L → C.CanonicalBound L →
    ∀ (E : StationaryEnergy c), e.lift = E.lift → e.radius ≤ E.radius →
    ∀ {δ : ℝ}, δ ∈ Ioc 0 e.small → τ ≤ e.time/δ →
    StationProbeBox B δ → FlightWardOn (B.D θ) hχ θ τ H →
    ∀ {F : Tangent} {K : StationWardColumns},
    C.WardSignals T ψ F K → StationWardPhysical F K → StationWardResponse T U K := by
  have htb := hT.trans hb
  have wide : StationWaveWindow 0 T b ψ :=
    ⟨cut.smooth,cut.compact,cut.bound,fun q hq =>
      let ⟨ha,hl,hr⟩ := cut.support q hq
      ⟨ha,hl,hr.trans hb⟩⟩
  obtain ⟨D₀,hD,drive⟩ := stationWardDriveSum (ht.trans htb) hN hM
  obtain ⟨V,hV,paths⟩ := stationWardPaths ht htb wide
  refine ⟨Real.sqrt (2*V*D₀),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro c x e χ hχ τ a p θ D B H R hθ C bounds control L hL canonical E hLift hRadius
    δ hδ htime A hH F K sig physical I _ y hy
  let J := I.image Prod.fst
  obtain ⟨S,P,ho,_,_,split⟩ := stationModePairs J
  obtain ⟨w,hw,off,cost⟩ := stationWardPolynomial ht htb hb cut I y hy
  have make := R.loadedForce hθ C (ht.trans hT) hb cut J w (fun j => (hw j).1)
    (fun j => (hw j).2.1) off
  have hre : Complex.re ∈ ({Complex.re,Complex.im} : Set (ℂ → ℝ)) := mem_insert ..
  have him : Complex.im ∈ ({Complex.re,Complex.im} : Set (ℂ → ℝ)) :=
    mem_insert_of_mem _ (mem_singleton _)
  obtain ⟨⟨Y⟩,hf,hs,hf₀⟩ := make Complex.re hre
  obtain ⟨⟨Z⟩,hg,hu,hg₀⟩ := make Complex.im him
  have rep := fun j => (hw j).2.2
  let G j := stationWavePolynomial T (stationWaveFrequencies I j) (fun n => y (j,n))
  obtain ⟨Q,W,reg,price,pair⟩ := paths hb J Y.component Z.component w G
    (fun j => (hw j).1.continuous) rep Y.driven Z.driven
  refine ⟨Q,W,fun j _ => ⟨(reg j).1.continuousOn,fun t _ => (reg j).2.1 t,(reg j).2.2⟩,?_,?_⟩
  · have dy := drive C bounds control hb Y J (fun j => (hf j).continuous) hf₀
    have dz := drive C bounds control hb Z J (fun j => (hg j).continuous) hg₀
    have hy' := dy.trans (mul_le_mul_of_nonneg_left (cost Complex.re hre) hD.le)
    have hz' := dz.trans (mul_le_mul_of_nonneg_left (cost Complex.im him) hD.le)
    rw [Real.sq_sqrt (by positivity)]
    exact (price.trans (mul_le_mul_of_nonneg_left (add_le_add hy' hz') hV.le)).trans_eq (by ring)
  · have matchCut := R.advancedRead hθ C ht htb hb wide sig I y hy w rep S P ho split
      Y Z hf hs hf₀ hg hu hg₀
    obtain ⟨α,β,hα,hβ,smooth,signals,norm⟩ := physical.list I y hy
    have skew := R.wardCurrent hθ C hL canonical E hLift hRadius hδ htime A hH S P ho
      (R.advancedClosure hθ C Y hb S P ho) (R.advancedClosure hθ C Z hb S P ho)
      hα hβ smooth (by
        intro u h
        obtain ⟨X,hX,hY,hZ⟩ := matchCut u h
        exact ⟨X,hX,hY.trans (signals u h.1).1,hZ.trans (signals u h.1).2⟩)
    have flux := R.forcedList hθ C ht htb hb Y J S P ho split hf hs hf₀ Z hg hu hg₀
    calc
      _ = -4 * (pairAmp α β).im := norm
      _ = 2 * (Y.cut S P).form (Z.cut S P) := by rw [skew]; ring
      _ = _ := by rw [flux]; exact congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => (pair j).symm)

end QG.Scalar.Measurements.Stations
