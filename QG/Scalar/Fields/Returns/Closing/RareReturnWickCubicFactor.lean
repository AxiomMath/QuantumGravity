import QG.Scalar.Fields.Returns.Closing.RareReturnWickTranslation

/-! The exact scaled form of the scalar, ordinary and cubic factors. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Boson.Shear

open ScalarModel

private theorem flight_smul (t : ℝ) (a : ℂ) (g : Amp) :
    freeFlight t (a • g) = a • freeFlight t g := by
  funext k i
  simp only [freeFlight, Pi.smul_apply, smul_eq_mul]
  ring

private theorem flight_congr (t : ℝ) {f g : Amp} (h : f =ᵐ[volume] g) :
    freeFlight t f =ᵐ[volume] freeFlight t g := by
  filter_upwards [h] with k hk
  funext i
  simp only [freeFlight, hk]

/-- The exact freely transported scaled word, after removing the common
scalar and the ordinary quadratic-strength displacement, has the
cubic-strength displacement followed by the two linear-strength
quadratics with the intervening signed free wait. -/
theorem closing_free_wait_cubic_factor {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (t : ℝ) {g : Amp} (hg : Amplitude g)
    (b : ℝ) (v : H.E) :
    let q := freeFlight t g
    let P := A.form (shift g)
    let Q := A.form (shift q)
    let τ := -1 / c.hbar
    let D := configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))
    let d := (Q.quadraticPart.translated (shift D)).drift 1
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      A.W S B (-((b : ℂ) • q)) ((S.fock c.hbar).free t (A.W S B ((b : ℂ) • g) v)) =
        phase • S.displacement (((b^2 : ℝ) : ℂ) • D)
          (S.M (((-τ)*b^3) • d)
            (Q.quadraticPart.action S B ((-τ)*b)
              ((S.fock c.hbar).free t (P.quadraticPart.action S B (τ*b) v)))) := by
  let q := freeFlight t g
  let P := A.form (shift g)
  let Q := A.form (shift q)
  let τ := -1 / c.hbar
  let D := configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))
  let d := (Q.quadraticPart.translated (shift D)).drift 1
  let Pb := A.form (shift ((b : ℂ) • g))
  let Qb := A.form (shift ((b : ℂ) • q))
  let Db := configuration (Qb.drift (-τ)) + freeFlight t (configuration (Pb.drift τ))
  have hg' : Amplitude ((b : ℂ) • g) := amplitude_smul _ hg
  have hq : Amplitude q := freeFlight_valid t hg
  have hDb : Amplitude Db := amplitude_add (config_valid _) (freeFlight_valid t (config_valid _))
  have hD : Amplitude D := amplitude_add (config_valid _) (freeFlight_valid t (config_valid _))
  obtain ⟨hphase, hEq⟩ := A.closing_free_wait_centered S B t hg' v
  rw [flight_smul] at hphase hEq
  refine ⟨_, hphase, ?_⟩
  have ha : configuration (Qb.drift (-τ)) =ᵐ[volume]
      ((b^2 : ℝ) : ℂ) • configuration (Q.drift (-τ)) := by
    simpa only [Qb, Q, A.wick_drift_smul hq] using
      (config_smul (b^2) (Q.drift (-τ)))
  have hb : freeFlight t (configuration (Pb.drift τ)) =ᵐ[volume]
      ((b^2 : ℝ) : ℂ) • freeFlight t (configuration (P.drift τ)) := by
    rw [← flight_smul]
    apply flight_congr
    simpa only [Pb, P, A.wick_drift_smul hg] using
      (config_smul (b^2) (P.drift τ))
  have hDbD : Db =ᵐ[volume] ((b^2 : ℝ) : ℂ) • D := by
    simpa only [Db, D, smul_add] using ha.add hb
  have hShift : shift Db = b^2 • shift D := by
    rw [← shift_smul (b^2) hD]
    apply ext_inner_left ℝ
    intro u
    rw [shift_inner u hDb, shift_inner u (amplitude_smul _ hD),
      realFrame_pair_congr EventuallyEq.rfl hDbD]
  have hCubic (y : H.E) :
      (Qb.quadraticPart.translated (shift Db)).withoutScalar.action S B (-τ) y =
        S.M (((-τ)*b^3) • d) (Q.quadraticPart.action S B ((-τ)*b) y) := by
    rw [hShift]
    exact A.centered_quadratic_translate_smul S B hq (shift D) b (-τ) y
  have hQuad (y : H.E) : Pb.quadraticPart.action S B τ y =
      P.quadraticPart.action S B (τ*b) y := A.wick_quadratic_smul S B hg b τ y
  have hDispl (y : H.E) : S.displacement Db y = S.displacement (((b^2 : ℝ) : ℂ) • D) y :=
    DFunLike.congr_fun (S.displacement_congr hDb (amplitude_smul _ hD) hDbD) y
  change _ = _ • S.displacement Db
      ((Qb.quadraticPart.translated (shift Db)).withoutScalar.action S B (-τ)
        ((S.fock c.hbar).free t (Pb.quadraticPart.action S B τ v))) at hEq
  rwa [hDispl, hCubic, hQuad] at hEq

end QG.Boson.Shear
