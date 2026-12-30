import QG.Scalar.Fields.Flight.Optics.FlightWaveEdge
import QG.Scalar.Fields.Flight.Optics.FlightWaveForce
import QG.Scalar.Fields.Flight.Optics.FlightWaveRead
import QG.Scalar.Fields.Flight.Optics.FlightWaveLinear
import QG.Scalar.Fields.Flight.Optics.FlightWaveTests
import QG.Scalar.Fields.Flight.Optics.FlightTestLoad

/-! The actual monochromatic tests on the two cones. The upper reading on
the larger cone gives both real quadratures of every odd time character.
The complex combination then extends to all radial L² vectors. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_wave_columns {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {q C : ℝ} {z : Label} {D : Canonical.Null.Diamond e q z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) {R : ℝ} (hR : 1 ≤ R)
    {l d : ℝ} (hl : 0 < l) (hd : l < d)
    {X : ℝ → ℝ} {u v χ : ℝ × ℝ → ℝ}
    (hCone : StationWaveCone 0 d D.B X u v)
    (hBox : StationWaveControl d 0 R 0 u v)
    (hχ : StationWaveWindow 0 l d χ)
    {W : Label → ModeIndex → ℝ × ℝ → ℝ} (hW : StationWaveWard d 0 u v W)
    (hRead : StationWaveReading V (stationWaveFace d X W))
    {I : Band} {X₀ g : ℝ → ℝ} {b t : ℝ} {u₀ v₀ : ℝ × ℝ → ℝ}
    (P : StationWaveProbes I X₀ b t 0 l u₀ v₀ g)
    (hPath : ∀ p m, m.type = .odd → ∀ s,
      ⇑(P.path p m s) =ᵐ[volume] fun r => stationWaveLoad χ (W p m) (s,r))
    (T : Tangent) :
    ∃ K : StationWaveColumns, P.tests c T hl K ∧
      ∀ i (y : flightRadialCore), ∃ U V,
        FlightWavePair c T (fun p => ⟪stationWaveCoeff hl (P.path p) i,y.val⟫_ℂ) U V ∧
        K i y.val = U + Complex.I • V := by
  obtain ⟨A,hA,hEdge⟩ := flight_wave_edge V T
  obtain ⟨M,hM,hForce⟩ := flight_wave_force hR hl hd hCone hBox hχ
  let coeff (i : ModeIndex × ℤ) (p : Label) := stationWaveCoeff hl (P.path p) i
  have hColumns (i : ModeIndex × ℤ) (y : flightRadialCore) :
      ∃ U V, FlightWavePair c T (fun p => ⟪coeff i p,y.val⟫_ℂ) U V ∧
        ‖U‖ ≤ A*M * ‖y‖ ∧ ‖V‖ ≤ A*M * ‖y‖ := by
    rcases i with ⟨m,n⟩
    by_cases hm : m.type = .odd
    · obtain ⟨hF,w,hw,hAxis,hRep,h₁,h₂⟩ := flight_test_load hl hd hχ n (y := y.val) y.property
      obtain ⟨Y,U,k,hY,hU,hk,hk'⟩ := hForce m (Complex.re ∘ w)
        (Complex.reCLM.contDiff.comp hw)
        (fun s h => hAxis s (tsupport_comp_subset Complex.zero_re w h)) _ (norm_nonneg _) h₁
      obtain ⟨Z,B,j,hZ,hB,hj,hj'⟩ := hForce m (Complex.im ∘ w)
        (Complex.imCLM.contDiff.comp hw)
        (fun s h => hAxis s (tsupport_comp_subset Complex.zero_im w h)) _ (norm_nonneg _) h₂
      refine ⟨flightWaveEdge V T m hk,flightWaveEdge V T m hj,?_,?_,?_⟩
      · intro p
        rw [(hEdge m hk).2 p,(hEdge m hj).2 p]
        exact flight_wave_read V hl hd hCone hχ hW hRead P.continuous hPath hm n y.val hw
          hAxis hF hRep hY hU hk hZ hB hj p
      · rw [mul_assoc]
        exact (hEdge m hk).1.trans (mul_le_mul_of_nonneg_left hk' hA)
      · rw [mul_assoc]
        exact (hEdge m hj).1.trans (mul_le_mul_of_nonneg_left hj' hA)
    · have hPos : 0 ≤ A*M * ‖y‖ := by positivity
      refine ⟨0,0,?_,(norm_zero.trans_le hPos),(norm_zero.trans_le hPos)⟩
      intro p
      simp [coeff,stationWaveCoeff,Records.clockColumnCoeffOn,
        fourierCoeffOn_eq_integral,Function.comp_def,P.odd p m hm]
  choose U Z hPair hSize using hColumns
  choose K hK using fun i => flight_wave_linear c T (coeff i) (U i) (Z i) (hPair i)
    (M := A*M) (hSize i)
  have hCore (i : ModeIndex × ℤ) (y : flightRadialCore) :
      ∃ A B, FlightWavePair c T (fun p => ⟪stationWaveCoeff hl (P.path p) i,y.val⟫_ℂ) A B ∧
        K i y.val = A + Complex.I • B :=
    ⟨U i y,Z i y,hPair i y,hK i y⟩
  exact ⟨K,flight_wave_tests P c T hl K hCore,hCore⟩

end QG.Scalar.Fields
