import QG.Scalar.Measurements.Stations.Ward.StationWardSignals
import QG.Scalar.Measurements.Stations.Ward.StationWardFrame
import QG.Scalar.Measurements.Stations.Ward.StationWardInfrared
import QG.Scalar.Measurements.Stations.Ward.StationWardCutoff

/-! From the excluded time signs, the advanced comparison and the infrared bound to the strip. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open QG.Scalar.Geometry (tangentInv)
open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-- The window, frame estimates, sign and tail constants and the
infrared order all precede the mark and the angular list. -/
theorem StationWardStrip.spectral (c : Constants) {b s l t r d T R A N : ℝ}
    (U : StationWardStrip s l t r d b) (hl : l ≤ T) (hb : T < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    (one : ∀ q ∈ Icc s l ×ˢ Icc (0:ℝ) d, ψ =ᶠ[𝓝 q] (fun _ => 1))
    (hR : 1 < R) (hA : 0 < A) (hN : 0 < N) (m : ℕ) :
    ∃ L > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {τ a : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      (C : StationRankCone D B θ u v H) (F : Tangent) (K : StationWardColumns),
      StationWaveFrame b A F → StationWaveFrame b A (tangentInv F) →
      C.WardSignals T ψ F K → StationWardExclusion R A K → StationWardResponse T N K →
      C.WardLow ψ m A → C.StripTests s l r d L := by
  have hT := U.geometry.1.trans_le hl
  obtain ⟨M,hM,frame⟩ := stationWardFrame c (hT.trans hb) hA
  obtain ⟨D₀,_,split⟩ := stationWardInfrared c m
  obtain ⟨Q,hQ,lowLoad⟩ := stationWardLowLoad hT hb cut
  obtain ⟨P,hP,spectrum⟩ := stationWardSpectrum hT hR hA.le hN
  let E := 2*(Q*A*D₀^2 + P*(M*D₀)^2)
  let G := P*M^2
  have hG : 0 < G := by unfold G; positivity
  refine ⟨max E G,hG.trans_le (le_max_right ..),?_⟩
  intro x e χ hχ τ a p θ D B H u v C F K forward inverse signals off response infrared
  have price := spectrum off response
  apply C.strip_of_master U
  · intro f hf Z hZ J
    obtain ⟨g,h,hg,hh,sum,small,_,hInfra,hHigh⟩ := split f hf
    obtain ⟨Z₀,hZ₀,hLow⟩ := infrared g hg small
    obtain ⟨Y,V,hY,hV,hDer,hEnd,hLoad,full⟩ := hZ.loaded U hl hb cut one
    obtain ⟨Y₀,V₀,hY₀,hV₀,hDer₀,hEnd₀,hLoad₀,_⟩ := hZ₀.loaded U hl hb cut one
    have aux := signals.coefficients hT hf hZ hY hLoad
    have aux₀ := signals.coefficients hT hg hZ₀ hY₀ hLoad₀
    have sub := StationWardCoefficientRead.sub hY hY₀ hf.1 hg.1 sum aux aux₀
    have der (j : ModeIndex) (q : ℝ) :
        HasDerivAt ((Y-Y₀) j) ((V-V₀) j q) q := (hDer j q).sub (hDer₀ j q)
    have ends (j : ModeIndex) : (Y-Y₀) j 0 = 0 ∧ (Y-Y₀) j T = 0 := by
      simp only [Pi.sub_apply,(hEnd j).1,(hEnd j).2,(hEnd₀ j).1,(hEnd₀ j).2,sub_self,and_self]
    obtain ⟨domain,graph,_⟩ := frame F forward inverse h hh
    have high := (price _ (Y-Y₀) (V-V₀) (fun j => (hV j).sub (hV₀ j)) der ends sub J).1 domain
    have low := lowLoad hZ₀ Y₀ V₀ hY₀ hV₀ hDer₀ hLoad₀ J _ (mul_nonneg hA.le (sq_nonneg _)) (hLow J)
    have hEnergy := graph.trans (mul_le_mul_of_nonneg_left hHigh hM.le)
    refine (Finset.sum_le_sum (fun j _ => (full j).1)).trans ((stationWardPathSub hT hY hY₀
      hV hV₀ J).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left E G) (sq_nonneg _))
    calc
      _ ≤ 2 * (Q * (A * (D₀ * normAmp (toEnergy c f))^2) +
          P * (M * (D₀ * normAmp (toEnergy c f)))^2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (low.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hInfra 2) hA.le) hQ.le))
          (high.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hEnergy 2) hP.le))
      _ = _ := by unfold E; ring
  · intro f hf Z hZ J
    obtain ⟨Y,V,hY,hV,hDer,hEnd,hLoad,full⟩ := hZ.loaded U hl hb cut one
    have read := signals.coefficients hT (stationAnnularEnergy c hf) hZ hY hLoad
    have value := (price _ Y V hV hDer hEnd read J).2
    have down := (frame F forward inverse f hf).2.2
    refine (Finset.sum_le_sum (fun j _ => (full j).2)).trans (value.trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) down 2) hP.le) ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right E G) (sq_nonneg _)

end QG.Scalar.Measurements.Stations
