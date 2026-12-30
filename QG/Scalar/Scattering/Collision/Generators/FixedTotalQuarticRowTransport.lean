import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorTransport

/-! The two-particle angular rows keep their phase normalization when the
whole spectator configuration is carried to a different four-total. -/

noncomputable section
open Filter MeasureTheory Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private lintegral_occupationFibre_transform mapShell measurable_mapShell
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorTransport
open private shellAt_eq_momentumMap
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic

/-- Unlike the higher arities, the active two-particle phase measure has
degree zero under a common dilation. -/
theorem measurePreserving_quartic_shellAt (Q : Four) {P : Four} (hP : P ∈ futureCone) :
    MeasurePreserving (fun p : Shell 2 => shellAt p (invariantMass P) P)
      (occupationFibreMeasure 0 Q)
      (occupationFibreMeasure 0 ((pairBoost P hP).L (invariantMass P • Q))) := by
  let L := pairBoost P hP
  let m := invariantMass P
  have hm := invariantMass_pos_of_future P hP
  have he : (fun p : Shell 2 => shellAt p m P) = mapShell L m := by
    funext p
    exact shellAt_eq_momentumMap p hP
  rw [he]
  refine ⟨measurable_mapShell L m _, ?_⟩
  ext S hS
  change Measure.map (mapShell L m) (occupationFibreMeasure 0 Q) S =
    occupationFibreMeasure 0 (L.L (m • Q)) S
  have hx := lintegral_occupationFibre_transform L hm 0 Q (measurable_one.indicator hS)
  simp only [Nat.mul_zero, pow_zero, ENNReal.ofReal_one, one_mul] at hx
  calc
    _ = ∫⁻ p, S.indicator (1 : Shell 2 → ℝ≥0∞) (mapShell L m p) ∂occupationFibreMeasure 0 Q :=
      (lintegral_indicator_one hS).symm.trans
        (lintegral_map (measurable_one.indicator hS) (measurable_mapShell L m _))
    _ = _ := hx.symm.trans (lintegral_indicator_one hS)

/-- Transport both Schur rows to the common active rest shapes with their
original degree-zero angular measure. -/
theorem quartic_schur_rows_shellAt (Q : Four) {P : Four} (hP : P ∈ futureCone)
    {K : Shell 2 × Shell 2 → ℝ≥0∞} (hK : Measurable K) (C : ℝ≥0∞)
    (hin : ∀ᵐ p ∂occupationFibreMeasure 0 ((pairBoost P hP).L (invariantMass P • Q)),
      (∫⁻ q, K (p,q) ∂occupationFibreMeasure 0 ((pairBoost P hP).L (invariantMass P • Q))) ≤ C)
    (hout : ∀ᵐ q ∂occupationFibreMeasure 0 ((pairBoost P hP).L (invariantMass P • Q)),
      (∫⁻ p, K (p,q) ∂occupationFibreMeasure 0 ((pairBoost P hP).L (invariantMass P • Q))) ≤ C) :
    let e (p : Shell 2) := shellAt p (invariantMass P) P
    (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, K (e p,e q) ∂occupationFibreMeasure 0 Q) ≤ C) ∧
    (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, K (e p,e q) ∂occupationFibreMeasure 0 Q) ≤ C) := by
  let e (p : Shell 2) := shellAt p (invariantMass P) P
  have he := measurePreserving_quartic_shellAt Q hP
  refine ⟨(he.quasiMeasurePreserving.ae hin).mono fun p hp => ?_,
    (he.quasiMeasurePreserving.ae hout).mono fun q hq => ?_⟩
  · have hk : Measurable (fun q => K (e p,q)) := hK.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map hk he.measurable, he.map_eq]
    exact hp
  · have hk : Measurable (fun p => K (p,e q)) := hK.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_map hk he.measurable, he.map_eq]
    exact hq

/-- All active submasses scale by the invariant mass of the full total,
independently of its boost. -/
theorem quartic_shellAt_total_scale (p : Shell 2) {P : Four} (hP : P ∈ futureCone) :
    invariantMass (total (shellAt p (invariantMass P) P)) =
      invariantMass P * invariantMass (total p) := by
  have hm := invariantMass_pos_of_future P hP
  let L := pairBoost P hP
  rw [shellAt_eq_momentumMap p hP, ordinary_total_momentumMap, total_smul _ hm.le]
  change invariantMass (L.L (invariantMass P • total p)) = _
  rw [show invariantMass (L.L (invariantMass P • total p)) =
      invariantMass (invariantMass P • total p) from by
        unfold invariantMass
        rw [L.metric],
    invariantMass_smul _ hm.le]

end QG.Scalar.Scattering
