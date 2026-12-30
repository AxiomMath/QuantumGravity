import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfiles

/-! Expand the two fixed-anchor Fourier profiles of the installed matrix. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal Fields
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

variable {c : Constants} {j : ℕ} (B : Assignment j) {L : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

private theorem installedAnchorFourier_product (f g : Space3 → ℂ) (δ y : Space3) :
    conj (responseCalibrationInstalledInverseFourier f y) *
        (cis ⟪δ,y⟫_ℝ * responseCalibrationInstalledInverseFourier g y) =
      ∫ kl : Space3 × Space3, (fourierNormalization : ℂ)^2 *
        cis ⟪y,(kl.2-kl.1)+δ⟫_ℝ * conj (f kl.1) * g kl.2 := by
  unfold responseCalibrationInstalledInverseFourier regularRemovedFourier
  simp only [inner_neg_right, neg_neg, map_mul, Complex.conj_ofReal, ← integral_conj]
  rw [show (fourierNormalization : ℂ) * (∫ k : Space3, conj (cis ⟪k,y⟫_ℝ) * conj (f k)) *
      (cis ⟪δ,y⟫_ℝ * ((fourierNormalization : ℂ) * (∫ l : Space3, cis ⟪l,y⟫_ℝ * g l))) =
    ((fourierNormalization : ℂ)^2 * cis ⟪δ,y⟫_ℝ) *
      ((∫ k : Space3, conj (cis ⟪k,y⟫_ℝ) * conj (f k)) * (∫ l : Space3, cis ⟪l,y⟫_ℝ * g l)) by ring]
  rw [← integral_prod_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun kl => ?_
  have hConj : conj (cis ⟪kl.1,y⟫_ℝ) = cis (-⟪kl.1,y⟫_ℝ) := by
    simp [cis, ← Complex.exp_conj]
  beta_reduce
  rw [hConj, inner_add_right, inner_sub_right, sub_eq_add_neg, cis_add_delay,
    cis_add_delay, real_inner_comm y kl.1, real_inner_comm y kl.2, real_inner_comm y δ]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- At each anchor and frozen interior and spectator label, the product
of the two normalized exterior Fourier profiles equals the integral of the
full Cartesian position coefficient against the two original waves. -/
theorem einsteinOutside_anchorProfiles (hL : 0 < L) (x : Realized c) (s q : ℕ)
    (v w : x.H.E) (a : Spins (o+2)) (b : Spins (i+2))
    (z : InteriorChart s q o i) (y : Space3) :
    conj (responseCalibrationInstalledInverseFourier
      (fun k => einsteinOutsideOutgoing B e x w a (z,k)) y) *
      (cis ⟪einsteinInteriorShift z,y⟫_ℝ * responseCalibrationInstalledInverseFourier
        (fun k => einsteinOutsideIncoming B (L := L) e x v a b (z,k)) y) =
    ∫ kl : Space3 × Space3,
      let u : Shell (o+2) := Fin.cons kl.1 z.1.2
      let t : Shell (i+2) := Fin.cons kl.2 z.2
      einsteinPositionCoefficient c B (L := L) e y a b u t *
        conj (inputWave x.F (unitBand j) w (z.1.1,u) a) *
        inputWave x.F (unitBand j) v (z.1.1,t) b := by
  rw [installedAnchorFourier_product]
  apply integral_congr_ae
  refine ae_of_all _ fun kl => ?_
  let u : Shell (o+2) := Fin.cons kl.1 z.1.2
  let t : Shell (i+2) := Fin.cons kl.2 z.2
  let P := einsteinKernel c B hL e
  have hSum : (kl.2-kl.1) + einsteinInteriorShift z = (∑ x, t x) - ∑ x, u x := by
    simp only [einsteinInteriorShift, u, t, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel
  simp only [hSum, einsteinPositionCoefficient_eq c B e hL]
  change _ = ((fourierNormalization : ℂ)^2 * cis ⟪y,(∑ x, t x) - ∑ x, u x⟫_ℝ *
    P.K a b (u,t)) * conj (inputWave x.F (unitBand j) w (z.1.1,u) a) *
      inputWave x.F (unitBand j) v (z.1.1,t) b
  by_cases hz : z.2 ∈ trialLegSet (unitBand j) (i+1)
  · rw [einsteinOutsideOutgoing, ite_eq_left hz, einsteinOutsideIncoming]
    change _ = _ * P.K a b (Fin.cons kl.1 z.1.2,Fin.cons kl.2 z.2) * _ * _
    rw [show P.K a b (Fin.cons kl.1 z.1.2,Fin.cons kl.2 z.2) = _ from
      einsteinKernel_outsideFactor B e hL a b z.1.2 z.2 kl.1 kl.2]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · have hZero : P.K a b (u,t) = 0 := by
      by_contra hk
      exact hz fun l => (P.support a b hk).2 l.succ
    rw [hZero, einsteinOutsideOutgoing, ite_eq_right hz, map_zero]
    simp

end QG.Scalar.Scattering.ParticleCalibration
