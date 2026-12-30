import QG.Scalar.Laboratory.Communication.Probes.ProbeLine

/-! The pairing of two quadratic Wick directions on a complex amplitude line. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def leg (P : WickForm) (u : realFrameSpace) : realFrameSpace :=
  riesz (P.B u)

def double (P : WickForm) (a b : Amp) (z : ℂ) : ℂ :=
  let u := leg P (shift a)
  let v := leg P (shift b)
  (⟪u,u⟫_ℝ : ℂ) + 2 * z * (⟪u,v⟫_ℝ : ℂ) + z^2 * (⟪v,v⟫_ℝ : ℂ)

private theorem velocity_configuration (P : WickForm) (a : Amp) :
    P.quadraticVelocity a = configuration ((-2 : ℝ) • leg P (shift a)) := by
  unfold WickForm.quadraticVelocity
  apply congrArg configuration
  apply ext_inner_right ℝ
  intro v
  let L : realFrameSpace →L[ℝ] ℝ := (P.quadraticPart.translated (shift a)).L
  let u : realFrameSpace := riesz L
  have hu : ⟪u, v⟫_ℝ = L v := riesz_apply L v
  have hleg : ⟪leg P (shift a), v⟫_ℝ = P.B (shift a) v := riesz_apply (P.B (shift a)) v
  change ⟪(-1 : ℝ) • u, v⟫_ℝ = ⟪(-2 : ℝ) • leg P (shift a), v⟫_ℝ
  calc
    _ = (-1 : ℝ) * ⟪u, v⟫_ℝ := real_inner_smul_left u v (-1)
    _ = (-2 : ℝ) * P.B (shift a) v := by
      rw [hu]
      simp [L, WickForm.translated, WickForm.quadraticPart]
    _ = _ := ((real_inner_smul_left (leg P (shift a)) v (-2)).trans
      (congrArg ((-2 : ℝ) * ·) hleg)).symm

private theorem velocity_pair (P : WickForm) (a b : Amp) :
    pairAmp (P.quadraticVelocity a) (P.quadraticVelocity b) =
      4 * (⟪leg P (shift a), leg P (shift b)⟫_ℝ : ℂ) := by
  rw [velocity_configuration P a, velocity_configuration P b, config_pair]
  let u := leg P (shift a)
  let v := leg P (shift b)
  have h : ⟪(-2 : ℝ) • u, (-2 : ℝ) • v⟫_ℝ = 4 * ⟪u, v⟫_ℝ := calc
    _ = (-2 : ℝ) * ⟪u, (-2 : ℝ) • v⟫_ℝ := real_inner_smul_left u _ (-2)
    _ = (-2 : ℝ) * ((-2 : ℝ) * ⟪u, v⟫_ℝ) :=
      congrArg ((-2 : ℝ) * ·) (real_inner_smul_right u v (-2))
    _ = _ := by ring
  change (⟪(-2 : ℝ) • u, (-2 : ℝ) • v⟫_ℝ : ℂ) = 4 * (⟪u, v⟫_ℝ : ℂ)
  rw [h]
  norm_num [Complex.ofReal_mul]

theorem square (P : WickForm) (a b : Amp) (z : ℂ) :
    (wick P).coefficient (wick P) a b z =
      4 * double P a b z + (quadratic_amount P a b z)^2 := by
  have ha := P.quadraticVelocity_valid a
  have hb := P.quadraticVelocity_valid b
  simp only [coefficient, velocity, direction, step, scalar]
  rw [pair_add_left ha (amplitude_smul _ hb) (amplitude_add ha (amplitude_smul _ hb)),
    pair_smul_left, pair_add_right ha (amplitude_smul _ hb) ha,
    pair_add_right ha (amplitude_smul _ hb) hb, pair_smul_right, pair_smul_right,
    starRingEnd_apply, starRingEnd_apply, star_star]
  simp only [velocity_pair, double, real_inner_comm (leg P (shift b)) (leg P (shift a))]
  ring

end QG.Scalar.Measurements.Laboratory.ProbeTerm
