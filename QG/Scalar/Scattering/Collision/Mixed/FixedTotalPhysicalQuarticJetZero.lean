import QG.Scalar.Scattering.Collision.Generators.AdjustedQuarticLogJet

/-! The zeroth measured quartic jet is the exact transported trial quartic. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_trialPairBlock from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
open private spectatorActiveShell_energy_le from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeCut

local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

set_option maxHeartbeats 700000 in
theorem fixedTotalLifted_quartic_rest_eq_measuredJet_zero
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hmProfile : Measurable profile) (hCharge : OrderedChargeEquation c A)
    {X x : ℝ} (hProfile : ContDiffOn ℝ 0 (fun y => profile (Real.exp y)) (Iio X))
    (hx : x < X) (hxE : Real.exp x < min 1 (A.edge/2)) (n : ℕ) (u v : Fibre) :
    let m := Real.exp (logMassOfLogCollision c x)
    ∀ hP : ((m,0) : Four) ∈ futureCone,
    let a := fixedTotalOccupationSumUnitary (m,0) hP u
    let b := fixedTotalOccupationSumUnitary (m,0) hP v
    let a₀ := fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future u
    let b₀ := fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future v
    let J := pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c profile 0 X x i j p q)
    fixedTotalLifted (trialPrescribedBlock A c profile) (m,0) 0 0 n
      (fixedTotalOccupationSumWave a) (fixedTotalOccupationSumWave b) =
    fixedTotalLifted J (1,0) 0 0 n (fixedTotalOccupationSumWave a₀) (fixedTotalOccupationSumWave b₀) := by
  intro m hP a b a₀ b₀ J
  let M := trialPrescribedBlock A c profile
  let L := pairOnlyBlock (fun p q i j => M 2 2 (m • p) (m • q) i j)
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j) :=
    measurable_trialPairBlock A c profile hmProfile i j
  have hL (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => L 2 2 z.1 z.2 i j) := by
    simp only [L, pairOnlyBlock_two_two]
    have hp : Measurable (fun z : Shell 2 × Shell 2 => m • z.1) := by fun_prop
    have hq : Measurable (fun z : Shell 2 × Shell 2 => m • z.2) := by fun_prop
    change Measurable ((fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j) ∘
      (fun z : Shell 2 × Shell 2 => (m • z.1,m • z.2)))
    exact (hm i j).comp (hp.prodMk hq)
  rw [fixedTotalLifted_quartic_rest_dilate M L (m := m) (Real.exp_pos _) hP hm hL
    (fun p q i j => by simp only [L, pairOnlyBlock_two_two]) n u v]
  simp only [fixedTotalLifted]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_total 0 0 n (1,0)] with z hp he hz
  let p := spectatorActiveShell 0 n z.1
  let q := spectatorActiveShell 0 n z.2
  let Q := total p
  have hpE : Q.1 ≤ 1 := (spectatorActiveShell_energy_le 0 n z.1).trans_eq (congrArg Prod.fst hz.1)
  obtain ⟨s,hs⟩ := pair_has_restAngle p hp
  obtain ⟨r,hr⟩ := pair_has_restAngle q (he ▸ hp)
  have heP : p = boostedRestPair Q s := hs
  have heQ : q = boostedRestPair Q r := hr.trans (congrArg (fun T => boostedRestPair T r) he.symm)
  have hK : L 2 2 p q i j = J 2 2 p q i j := by
    rw [heP, heQ]
    simp only [L, J, pairOnlyBlock_two_two]
    simpa only [iteratedDeriv_zero, M, m] using
      (measuredAdjustedQuarticLogJet_eq A c hCharge profile 0 hProfile hx hxE i j Q hp hpE s r).symm
  simp only [fixedTotalEntry]
  exact Finset.sum_congr rfl (fun k _ => by rw [show spectatorActiveShell 0 n z.1 = p from rfl,
    show spectatorActiveShell 0 n z.2 = q from rfl, hK])

end QG.Scalar.Scattering
