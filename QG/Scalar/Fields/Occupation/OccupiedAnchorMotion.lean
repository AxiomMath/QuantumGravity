import QG.Scalar.Fields.Occupation.OccupiedAnchorRows
import QG.Scalar.Fields.Occupation.OccupiedClipMotion
import QG.Scalar.Integration.Splitting.RegisteredSplittingPhases

/-! Signed motion of the full occupied average from motion of the
unclipped cubic. The time reversal acts on the phase and the factor i. -/

noncomputable section

open Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)
open private energy_multiplier_motion from QG.Scalar.Integration.Splitting.RegisteredRowMotion
open private realEnergy_selfAdjoint from QG.Scalar.Fields.Occupation.OccupiedAnchorSandwich
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem occupiedProjection_motion (c : Constants) (W : Windows) (Ec : ℝ) (M : RadialMotion) :
    Function.Commute (occupiedProjection c W Ec) (M.act (base c)) := by
  unfold occupiedProjection
  refine M.op_commute (shellMask_spatiallyEquivariant (base c) _ _ _ ?_)
  intro R n k
  have hNorm (i : Fin n) : ‖(R ∘ k) i‖ = ‖k i‖ := R.norm_map (k i)
  simp only [mem_ofPred_eq, Canonical.CellRegion.carrier, energy, freeTotal_time, legEnergy, hNorm]
  exact Iff.rfl

private theorem anchorClip_odd {b : ℝ} (hb : 0 ≤ b) : Function.Odd (anchorClip b) := by
  intro y
  let d := b ^ (1/4 : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg hb _
  change max (-d) (min (-y) d) = -max (-d) (min y d)
  simp only [max_def, min_def]
  split_ifs <;> linarith

private theorem signed_sandwich {c : Constants} {x : Realized c} (M : RadialMotion)
    {P K : Op x.H} (hP : Function.Commute P (M.act x))
    (hK : Function.Commute (Complex.I • K : Op x.H) (M.act x)) :
    Function.Commute (Complex.I • (P * K * P) : Op x.H) (M.act x) := by
  rw [← smul_mul_assoc, ← mul_smul_comm]
  exact (hP.comp_left hK).comp_left hP

private theorem clipped_average_motion {c : Constants} (x : Realized c) (M : RadialMotion)
    (P N L G K : Op x.H) (b δ : ℝ) (hb : 0 ≤ b)
    (hPs : IsSelfAdjoint P) (hNs : IsSelfAdjoint N) (hKs : IsSelfAdjoint K)
    (hP : Function.Commute P (M.act x)) (hN : Function.Commute N (M.act x))
    (hL : Function.Commute L (M.act x)) (hG : Function.Commute G (M.act x))
    (hK : Function.Commute (Complex.I • K : Op x.H) (M.act x)) :
    let B := L * P * G * P * L
    let T := P * N * K * N * P
    Function.Commute (Complex.I • relativeEntry_countAverage x.F.energy δ
      (B * cfc (anchorClip b) T * B) wickVertexPlateauWindow_integrable : Op x.H) (M.act x) := by
  intro B T
  have hB : Function.Commute B (M.act x) :=
    (((hL.comp_left hP).comp_left hG).comp_left hP).comp_left hL
  have hT : Function.Commute (Complex.I • T : Op x.H) (M.act x) := by
    have h := signed_sandwich M hP (signed_sandwich M hN hK)
    simpa only [T, mul_assoc] using h
  have hTs : IsSelfAdjoint T := by
    simp only [T, IsSelfAdjoint, star_mul, hPs.star_eq, hNs.star_eq, hKs.star_eq, mul_assoc]
  have hClip := anchor_odd_motion (x := x) M T hTs hT (anchorClip b)
    (by unfold anchorClip; fun_prop) (anchorClip_odd hb)
  exact average_motion (x := x) M x.F.energy (fun _ h => M.energy_commute h)
    δ (B * cfc (anchorClip b) T * B) (signed_sandwich M hB hClip)

theorem occupiedAnchorRow_block (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump)
    (D : ℕ → ℝ) (cut : ShearCut) (j : ℕ)
    (motion : ∀ M : RadialMotion, Function.Commute
      (Complex.I • occupiedAnchorCubic c cut j : Op completedHilbert) (M.act (base c))) :
    OccupiedBlock c W Ec (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j)))
      (occupiedAnchorRow c W Ec g D cut j) := by
  refine ⟨occupiedAnchorRow_self c W Ec g D cut j, occupiedAnchorRow_window c W Ec g D cut j,
    occupiedAnchorRow_carrier c W Ec g D cut j, ?_⟩
  intro M
  have hχ := anchorChi_borel c (anchorClass j) (j/3)
  have hπ := anchorPi_borel c (anchorClass j) (j/3)
  exact clipped_average_motion (base c) M (occupiedProjection c W Ec)
    ((base c).F.energy.bounded _) ((base c).F.energy.bounded _)
    (nearbyFull (base c) g (D j)) (occupiedAnchorCubic c cut j)
    (r j) (c.mass * r j ^ (-(1/2 : ℝ))) (by unfold r; positivity)
    (occupiedProjection_project c W Ec).1
    (realEnergy_selfAdjoint (base c).F.energy hχ (fun _ => Complex.conj_ofReal _))
    (occupiedAnchorCubic_self c cut j) (occupiedProjection_motion c W Ec M)
    (energy_multiplier_motion (c := c) M hχ (fun _ => rfl))
    (energy_multiplier_motion (c := c) M hπ (fun _ => rfl))
    (nearbyFull_motion (base c) g (D j) M) (motion M)

end QG.Scalar.Fields.OccupiedSandwich
