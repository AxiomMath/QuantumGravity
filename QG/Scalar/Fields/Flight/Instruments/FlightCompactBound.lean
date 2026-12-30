import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource

/-! A bound on compact source pairings passes to every positive energy trace. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Barriers (modes)
open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem facePosition_eq_of_profile_eq {B : ℝ} (hb : 0 < B)
    {F G : Profile} (hF : energyDomain true B F) (hG : energyDomain true B G)
    (he : F = G) : facePosition hb hF = facePosition hb hG := by
  subst G
  rfl

theorem flight_compact_bound {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b C : ℝ} {D : Diamond e b z}
    (W : StationEnergyFamily D true) (V : Inverse modes D true C) (hV : V.read = W.read modes)
    {F : Profile} (hF : energyDomain true D.B F) (w : Label) (a L X : ℝ)
    (h : ∀ J : StationCompactSource D,
      |(pairAmp (amplitude c.hbar w) (W.incident J)).im| ≤
        L * (a + dist (facePosition D.regular.2.2.2.2.2.2.1 (W.read_energy modes J))
          (facePosition D.regular.2.2.2.2.2.2.1 hF)) * X) :
    |(pairAmp (amplitude c.hbar w) (V.f F)).im| ≤ L * a * X := by
  have hb := D.regular.2.2.2.2.2.2.1
  have hd (J : StationCompactSource D) := (V.trace J.val J.property).1
  have ha (G : Profile) (hG : energyDomain true D.B G) (ε : ℝ) (hε : 0 < ε) :
      ∃ J : StationCompactSource D, energyForm true D.B (V.read J.val-G) < ENNReal.ofReal ε := by
    obtain ⟨J,hJ,hG'⟩ := V.dense G hG ε hε
    exact ⟨⟨J,hJ⟩,hG'⟩
  obtain ⟨J,hE⟩ := faceEnergy_approx hb hd ha hF
  let T := fun n => V.read (J n).val
  have hT (n : ℕ) : energyDomain true D.B (T n) := hd (J n)
  have hHalf := faceHalf_of_energy_tendsto hb hF hT hE
  have hFAmp := (V.norm F hF.1).1
  have hTAmp (n : ℕ) := (V.norm (T n) (hT n).1).1
  have hAmp : Tendsto (fun n => ampLp (V.f (T n))) atTop (𝓝 (ampLp (V.f F))) := by
    rw [tendsto_iff_dist_tendsto_zero] at hHalf ⊢
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (by
      simpa only [mul_zero] using hHalf.const_mul C)
    intro n
    have hSub := V.norm _ (completed_sub_profiles (hT n).1 hF.1)
    have hLin : V.f (T n - F) =ᵐ[volume] V.f (T n) - V.f F := by
      simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using
        V.realLinear F (T n) hF.1 (hT n).1 (-1)
    rw [faceHalf_dist, dist_eq_norm, ← ampLp_sub (hTAmp n) hFAmp,
      ← ampLp_congr hSub.1 (amplitude_sub (hTAmp n) hFAmp) hLin, ampLp_norm hSub.1]
    exact hSub.2.2
  have hw := amplitude_valid c.quantum w
  have hPair := (tendsto_const_nhds (x := ampLp (amplitude c.hbar w))).inner (𝕜 := ℂ) hAmp
  have hLim : Tendsto (fun n => (pairAmp (amplitude c.hbar w) (V.f (T n))).im)
      atTop (𝓝 (pairAmp (amplitude c.hbar w) (V.f F)).im) := by
    simp_rw [← ampLp_inner hw hFAmp, ← ampLp_inner hw (hTAmp _)]
    exact (Complex.continuous_im.tendsto _).comp hPair
  have hDist := tendsto_iff_dist_tendsto_zero.mp (facePosition_tendsto hb hF hT hE)
  have hRight : Tendsto (fun n => L * (a + dist (facePosition hb (hT n)) (facePosition hb hF)) * X)
      atTop (𝓝 (L * a * X)) := by
    simpa only [add_zero] using ((hDist.const_add a).const_mul L).mul_const X
  refine le_of_tendsto_of_tendsto' hLim.abs hRight ?_
  intro n
  have hDual := (W.dual (J n).slab w).symm.trans ((V.trace _ (J n).property).2.2 w)
  have hIncident : (pairAmp (amplitude c.hbar w) (W.incident (J n))).im =
      (pairAmp (amplitude c.hbar w) (V.f (T n))).im :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero c.quantum.ne') hDual
  have hPosition : facePosition hb (W.read_energy modes (J n)) = facePosition hb (hT n) :=
    facePosition_eq_of_profile_eq hb _ _ (congrFun hV (J n).val).symm
  simpa only [hIncident,hPosition] using h (J n)

end QG.Scalar.Fields
