import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangent

/-! The marked amplitude tangent implemented by a pure quadratic Wick action. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudePoint amplitudePoint_inner)
open private quadraticTangentMap quadraticTangentMap_cancel quadraticTangent_point
  quadraticTangent_symplectic quadratic_point_add quadratic_point_smul quadratic_point_ae
  from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangent

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A pure Wick quadratic implements its bounded amplitude tangent and
transports the Weyl displacement along the inverse tangent. -/
theorem quadratic_mark_tangent (P : WickForm) (hLin : P.L = 0) (hScalar : P.r = 0) (t : ℝ) :
    ∃ R : ScalarModel.Tangent,
      (∀ f, Amplitude f → R.direct f = P.quadraticShearLabel t f ∧
        R.inverse f = P.quadraticShearLabel (-t) f) ∧
      ∀ {H : Hilbert} (S : Sectors H) (B : WhiteBasis) f, Amplitude f → ∀ (s : ℝ) v,
        S.displacement (s • f) (P.action S B t v) =
          P.action S B t (S.displacement (s • R.inverse f) v) := by
  have hBound (q : ℝ) : BoundedReal (P.quadraticShearLabel q) := by
    refine ⟨‖quadraticTangentMap P q‖, fun f hf => ⟨P.quadraticShearLabel_valid q hf, ?_, ?_⟩⟩
    · rw [← ampLp_norm (P.quadraticShearLabel_valid q hf), ← ampLp_norm hf]
      change ‖amplitudePoint (P.quadraticShearLabel_valid q hf)‖ ≤
        ‖quadraticTangentMap P q‖ * ‖amplitudePoint hf‖
      rw [← quadraticTangent_point P hLin q hf]
      exact (quadraticTangentMap P q).le_opNorm (amplitudePoint hf)
    · intro g hg s
      have hsf : Amplitude (s • f) := amplitude_smul (s : ℂ) hf
      have hqf := P.quadraticShearLabel_valid q hf
      have hqg := P.quadraticShearLabel_valid q hg
      apply quadratic_point_ae (P.quadraticShearLabel_valid q (amplitude_add hsf hg))
        (amplitude_add (amplitude_smul (s : ℂ) hqf) hqg)
      rw [← quadraticTangent_point P hLin q (amplitude_add hsf hg), quadratic_point_add hsf hg,
        quadratic_point_smul hf s, quadratic_point_add (amplitude_smul (s : ℂ) hqf) hqg,
        quadratic_point_smul hqf s, map_add, map_smul]
      exact congrArg₂ (fun x y => s • x + y)
        (quadraticTangent_point P hLin q hf) (quadraticTangent_point P hLin q hg)
  have hCancel (q : ℝ) {f : Amp} (hf : Amplitude f) :
      P.quadraticShearLabel (-q) (P.quadraticShearLabel q f) =ᵐ[volume] f := by
    have hqf := P.quadraticShearLabel_valid q hf
    apply quadratic_point_ae (P.quadraticShearLabel_valid (-q) hqf) hf
    calc
      _ = quadraticTangentMap P (-q) (amplitudePoint hqf) :=
        (quadraticTangent_point P hLin (-q) hqf).symm
      _ = quadraticTangentMap P (-q) (quadraticTangentMap P q (amplitudePoint hf)) :=
        congrArg (quadraticTangentMap P (-q)) (quadraticTangent_point P hLin q hf).symm
      _ = _ := quadraticTangentMap_cancel P q (amplitudePoint hf)
  let R : ScalarModel.Tangent :=
    { direct := P.quadraticShearLabel t
      inverse := P.quadraticShearLabel (-t)
      continuous := ⟨hBound t, hBound (-t)⟩
      onto := fun f hf => ⟨by simpa only [neg_neg] using hCancel (-t) hf, hCancel t hf⟩
      symplectic := fun f g hf hg => by
        rw [← amplitudePoint_inner (P.quadraticShearLabel_valid t hf)
          (P.quadraticShearLabel_valid t hg),
          ← quadraticTangent_point P hLin t hf, ← quadraticTangent_point P hLin t hg,
          quadraticTangent_symplectic P t, amplitudePoint_inner hf hg] }
  refine ⟨R, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro H S B f hf s v
  have hi := P.quadraticShearLabel_valid (-t) hf
  have hsi := amplitude_smul (s : ℂ) hi
  have hRound : P.quadraticShearLabel t (P.quadraticShearLabel (-t) f) =ᵐ[volume] f := by
    simpa only [neg_neg] using hCancel (-t) hf
  have hLabel : P.quadraticShearLabel t ((s : ℂ) • P.quadraticShearLabel (-t) f)
      =ᵐ[volume] (s : ℂ) • f := by
    refine (P.quadraticShearLabel_line hLin t s hi).trans ?_
    filter_upwards [hRound] with x hx
    change s • (P.quadraticShearLabel t (P.quadraticShearLabel (-t) f)) x = s • f x
    rw [hx]
  change S.displacement ((s : ℂ) • f) (P.action S B t v) =
    P.action S B t (S.displacement ((s : ℂ) • P.quadraticShearLabel (-t) f) v)
  rw [P.quadratic_action_displacement S B hLin hScalar t hsi,
    S.displacement_congr (P.quadraticShearLabel_valid t hsi) (amplitude_smul (s : ℂ) hf) hLabel]

end QG.Scalar.Dynamics.Einstein
