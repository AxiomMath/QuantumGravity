import QG.Scalar.Fields.Flight.Optics.FlightWaveBase
import QG.Scalar.Fields.Flight.Optics.FlightRetardedEnergy
import QG.Scalar.Fields.Flight.Optics.FlightAffineDirichlet
import QG.Scalar.Fields.Flight.Optics.FlightEdgeHalf

/-! A simultaneous bound for every harmonic of the forced physical outer cone.
The same retarded solution gives the reading and the half norm. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Fields

open ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_wave_force {R : ℝ} (hR : 1 ≤ R)
    {l d B : ℝ} (hl : 0 < l) (hd : l < d)
    {X : ℝ → ℝ} {u v χ : ℝ × ℝ → ℝ}
    (hCone : StationWaveCone 0 d B X u v)
    (hBox : StationWaveControl d 0 R 0 u v)
    (hχ : StationWaveWindow 0 l d χ) :
    ∃ M ≥ (0:ℝ), ∀ (m : ModeIndex) (f : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ f → (∀ s, (s,(0:ℝ)) ∉ tsupport f) →
      ∀ z ≥ (0:ℝ),
        (∫ t in (0:ℝ)..d, ∫ r in (0:ℝ)..d, (stationWaveLoad χ f (t,r))^2) ≤ z^2 →
      ∃ (Y U : ℝ × ℝ → ℝ) (k : ℝ → ℝ),
        StationWaveAdvancedField 0 d (stationWavePotential id u v m) Y (stationWaveLoad χ f) ∧
        StationWaveBase 0 d (stationWavePotential id u v m) Y U k ∧
        StationWaveEdge B (k ∘ X) ∧ halfNorm (stationWaveSingle m B (k ∘ X)) ≤ M * z := by
  have hD := hl.trans hd
  obtain ⟨C,hC,hEnergy⟩ := flight_retarded_energy hR
  obtain ⟨A,hA,hAffine⟩ := flight_affine_dirichlet hD hCone
  let M := (QG.Scalar.Laboratory.halfEnergyConstant B).toReal * A * C
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hA) hC.le
  refine ⟨Real.sqrt M,Real.sqrt_nonneg _,?_⟩
  intro m f hf hAxis z hz hCost
  obtain ⟨Ω,ho,hΩ,hu,hv⟩ := hCone.patch
  obtain ⟨Y,hY⟩ := hχ.advanced hD ho hΩ hu hv m hf hAxis
  obtain ⟨hReg,hSupp,hLoc⟩ := hχ.load hf hAxis
  obtain ⟨P,hP,hPAxis,hPBase⟩ := stationWaveRetarded hD ho hΩ hu hv m (stationWaveLoad χ f)
    (hReg.of_le (by simp)) hSupp (fun p hp => ⟨(hLoc p hp).1,(hLoc p hp).2.2⟩)
  let k := fun r => P (d-r,r)
  have hBase := flight_wave_base hY hP hPAxis hPBase
  obtain ⟨hk,h₀,h₁,hE⟩ := hEnergy hD hBox m P _ hP hPAxis
    (by simpa only [sub_zero] using hPBase) (hReg.of_le (by simp))
  have hMaps : MapsTo X (Icc 0 B) (Icc 0 d) := by simpa only [sub_zero] using hCone.maps
  have hEdge : StationWaveEdge B (k ∘ X) := by
    refine ⟨fun s hs => (hk _ (hMaps hs)).comp s (hCone.smooth s hs),?_,?_⟩
    · rw [Function.comp_apply,hCone.tip]
      exact h₀
    · rw [Function.comp_apply,hCone.rim,sub_zero]
      exact h₁
  refine ⟨Y,_,k,hY,hBase,hEdge,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hz)
  rw [mul_pow,Real.sq_sqrt hM]
  have hK : (∫ r in (0:ℝ)..d, (deriv k r)^2) ≤ C * z^2 :=
    hE.trans (mul_le_mul_of_nonneg_left hCost hC.le)
  rw [show M * z^2 = (QG.Scalar.Laboratory.halfEnergyConstant B).toReal * (A * (C * z^2)) by
    simp only [M,mul_assoc] ]
  exact (flight_edge_half hCone.length m hEdge).trans
    (mul_le_mul_of_nonneg_left ((hAffine k hk).trans
      (mul_le_mul_of_nonneg_left hK hA)) ENNReal.toReal_nonneg)

end QG.Scalar.Fields
