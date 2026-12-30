import QG.Scalar.Measurements.Stations.Variation.StationVaryGenerator
import QG.Scalar.Measurements.Stations.Variation.StationVaryMatched
import QG.Scalar.Measurements.Stations.Variation.StationVaryVelocity
import QG.Scalar.Measurements.Stations.Variation.StationVaryInitial
import QG.Scalar.Measurements.Stations.Variation.StationVaryExtend
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayCoefficients

/-! The relative singleton flow on the actual first amplitude graph. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (mapValid)
open private boundedReal_comp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}

def stationVaryReturn (S : History → Tangent) (z w : Label) (s : ℝ) : Amp → Amp :=
  (S [(w,s)]).inverse ∘ (S [(z,s)]).direct

theorem stationVaryReturn.bounded (S : History → Tangent) (z w : Label) (s : ℝ) :
    BoundedReal (stationVaryReturn S z w s) :=
  boundedReal_comp (S [(w,s)]).continuous.2 (S [(z,s)]).continuous.1

/-- One order-six cap suffices before choosing the strength, radii,
or band. For the resulting box the same generator bound works for
every pair of marks and every input of finite first graph norm. -/
theorem stationVary_transport (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
      ∃ L > (0:ℝ), ∀ θ ∈ closedBall p B.r, ∀ φ ∈ closedBall p B.r,
        let U := stationVaryReturn S (B.z θ) (B.z φ)
        (∀ a, Amplitude a → U 0 a =ᵐ[volume] a) ∧
        ∀ a, Amplitude a → Amplitude (weightedAmp a (fun k => 1+b*‖k‖)) →
          ∀ s ∈ Icc 0 (τ/2), ∃ v : RealFrameAmbient,
            HasDerivAt (fun t => ampLp (U t a)) v s ∧
            ‖v‖ ≤ L*‖θ-φ‖ * normAmp (weightedAmp a (fun k => 1+b*‖k‖)) := by
  let r := 3*τ/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨d₀,h₀,he,M,_,K,hK,hMatch⟩ := stationVary_matched hF hr
  obtain ⟨d₁,h₁,_,hGenerator⟩ := stationVary_generator F hr
  refine ⟨min d₀ d₁,lt_min h₀ h₁,?_⟩
  intro χ hχ b p B hSize
  have hb := B.spans.1
  have hSeed (θ) (hθ : θ ∈ closedBall p B.r) :
      xNorm 6 (energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)) ≤ d₁ := by
    rw [← B.label θ (B.covers hθ)]
    exact ((lt_min_iff.mp (hSize θ hθ)).2).le
  obtain ⟨C,hC,hGen⟩ := hGenerator χ (closedBall p B.r) (isCompact_closedBall _ _)
    (convex_closedBall ..) (fun _ hθ => SeedBox.pilot_positive (B := B) hθ) hSeed hb
  have hSmall (θ) (hθ : θ ∈ closedBall p B.r) : xNorm 6 (energyData c (B.z θ)) < d₀ :=
    (lt_min_iff.mp (hSize θ hθ)).1
  have hReg (θ : Param) (s : ℝ) (hs : |s| = r) : Canonical.Regular e [(B.z θ,s)] := by
    apply (B.D θ).regular.2.2.2.2.2.2.2
    rw [B.slab]
    exact abs_lt.mp (hs.trans_lt (by unfold r; linarith only [hτ]))
  have hDate (θ) (hθ : θ ∈ closedBall p B.r) :=
    hMatch (hSmall θ hθ).le (hReg θ (-r) (by rw [abs_neg,abs_of_pos hr]))
      (hReg θ r (abs_of_pos hr))
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨K*C,mul_pos hK₀ hC,?_⟩
  intro θ hθ φ hφ U
  constructor
  · intro a ha
    have hDirect := (stationVary_initial hS ((hSmall θ hθ).trans_le he) ha).1
    have hImage := mapValid (S [(B.z θ,0)]).continuous.1 ha
    exact (stationVary_initial hS ((hSmall φ hφ).trans_le he) hImage).2.trans hDirect
  have hD := stationVary_extend c hb.le (mul_nonneg (mul_pos hK₀ hC).le (norm_nonneg (θ-φ)))
    (isOpen_Ioo (a := -r) (b := r)) U (stationVaryReturn.bounded S _ _)
  have hOpen : Icc 0 (τ/2) ⊆ Ioo (-r) r := by
    intro s hs
    unfold r
    constructor <;> linarith only [hs.1,hs.2,hτ]
  suffices hd : ∀ v, Geometry.AmpCore c v →
      Amplitude (weightedAmp (toAmp c v) (fun k => 1+b*‖k‖)) →
      ∀ s ∈ Ioo (-r) r, ∃ w : RealFrameAmbient,
        HasDerivAt (fun t => ampLp (U t (toAmp c v))) w s ∧
        ‖w‖ ≤ K*C*‖θ-φ‖ * normAmp (weightedAmp (toAmp c v) (fun k => 1+b*‖k‖)) from
    fun a ha hg s hs => hD hd a ha hg s (hOpen hs)
  intro v hv hg s hs
  obtain ⟨T,_,hT,_,I,_,_,_,_,hR⟩ := hDate θ hθ s hs
  obtain ⟨T',T'',hT',hT'',I',I'',hBack,hBound,hc,hR'⟩ := hDate φ hφ s hs
  have hVelocity := stationVary_relative (fun t => S [(B.z θ,t)]) (fun t => S [(B.z φ,t)])
    hBound hc I hT hR I' I'' hT' hT'' hBack hR' hv
  have hPrice := hGen θ hθ φ hφ s (abs_lt.mpr hs).le (M := M) (T := T)
  rw [← B.label θ (B.covers hθ), ← B.label φ (B.covers hφ)] at hPrice
  obtain ⟨hAmp,hNorm⟩ := hPrice I hT v hv hg
  refine ⟨_,hVelocity,?_⟩
  rw [ampLp_norm (mapValid (S [(B.z φ,s)]).continuous.2 hAmp)]
  refine ((hBound.self_of_nhds.2 _ hAmp).2.trans (mul_le_mul_of_nonneg_left hNorm hK₀.le)).trans ?_
  exact le_of_eq (by ring)

end QG.Scalar.Measurements.Stations
