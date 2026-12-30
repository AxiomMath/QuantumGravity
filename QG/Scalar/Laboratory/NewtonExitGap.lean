import QG.Scalar.Fields.Newton.Cubic.NewtonCenterMargin
import QG.Scalar.Laboratory.NewtonExitFrequency

/-! The protected square margin passes to the fitted centre at a singleton exit. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields
open private newton_center_eq_of_annular_means from QG.Scalar.Fields.Newton.Cubic.NewtonCenterMargin
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- One tolerance works for the fitted energy data at the final mark of every
singleton in a good family. The normalized square retains the same additive
margin as at the opening, uniformly at all sufficiently large dilations. -/
theorem newton_exit_gap {c : Constants} {x : Realized c} {F : Factors x}
    (hF : Assigned x F) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J) :
    ∃ ε > (0 : ℝ), ∀ D : Set (Label × ℝ),
      Canonical.GoodFamily e ((fun p : Label × ℝ => [p]) '' D) →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) p, p ∈ D →
        ∀ Y : Amp, X 6 Y → Amplitude (toAmp c Y) →
          xNorm 6 (Y - e.flow (energyData c p.1) p.2) ≤ ε^2 →
          responseCoherentSquareCenter (responseLargeKickCenterLabel A hL (toAmp c Y)) +
            (c.length ^ 2)⁻¹ ≤ (J / 2) / c.length ^ 2 := by
  obtain ⟨b, hb, hJ, hFamily⟩ := hProtect.bound
  have hLength : 0 < c.length ^ 2 :=
    pow_pos (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) 2
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hF
  have hr : 0 ≤ e.bound * e.small :=
    mul_nonneg (zero_le_one.trans e.positive.2.2.2.1) e.positive.2.1.le
  obtain ⟨K, hK, hFrequency⟩ := newton_exit_frequency A hr
  have hRoom : Real.sqrt b < Real.sqrt (J / 2 - 1) :=
    Real.sqrt_lt_sqrt hb (by linarith)
  let ε : ℝ := min 1 ((Real.sqrt (J / 2 - 1) - Real.sqrt b) / (K + 1))
  have hK₁ : 0 < K + 1 := by linarith
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hRoom) hK₁)
  have hStep : K * ε ≤ Real.sqrt (J / 2 - 1) - Real.sqrt b := by
    calc
      K * ε ≤ (K + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ ≤ _ := by
        rw [mul_comm]
        exact (le_div_iff₀ hK₁).mp (min_le_right _ _)
  refine ⟨ε, hε, fun D hGood => ?_⟩
  filter_upwards [hFamily _ hGood] with L hProtected
  rintro hL ⟨z, t⟩ hp Y hY hAY hClose
  let d : History := [(z, t)]
  have hd : d ∈ (fun p : Label × ℝ => [p]) '' D := ⟨(z, t), hp, rfl⟩
  have hMark : Mark d d := by
    right
    refine ⟨0, by simp [d], 1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp [d, prefixAt]
  let y := Canonical.follow e d
  have hAY₀ : Amplitude (toAmp c y) := mark_toAmp e hGood hd hMark
  obtain ⟨hy, hyBound⟩ := mark_bound e hGood hd hMark
  have hyFlow : y = e.flow (energyData c z) t := by
    simp [y, d, Canonical.follow]
  let u := L • dilate L (toAmp c y)
  have hu : Amplitude u := line_valid (dilate_valid hL hAY₀) L
  obtain ⟨g, hg, hMean, _, hBound⟩ := hProtected d hd d hMark
  have hCut : x.J.symm (w.W u x.o) = A.W S B u S.vac := by
    rw [← hJVac, field_action x A S B hx w hu, x.J.symm_apply_apply]
  have hCentre : g =ᵐ[volume] centre A u := by
    apply newton_center_eq_of_annular_means hg (centre_valid A hu)
    intro a ha
    have hActual := (hMean a ha).2
    change rawMean (w.freeΦ a) (x.J.symm (w.W u x.o)) = _ at hActual
    rw [hCut] at hActual
    have hOrdinary := (centre_mean A S B hu ha.1 (field_ordinary x A S B hx w ha.1)).2
    linarith [hActual.symm.trans hOrdinary]
  let ω := ScalarModel.BH.frequency c
  have hWeighted : weightedAmp g ω =ᵐ[volume] weightedAmp (centre A u) ω :=
    hCentre.mono fun k hk => by simp only [weightedAmp, hk]
  change normAmp (weightedAmp g ω) ^ 2 ≤ b at hBound
  rw [normAmp_congr hWeighted] at hBound
  have hTrue : normAmp (weightedAmp (centre A u) ω) ≤ Real.sqrt b :=
    (Real.le_sqrt (Real.sqrt_nonneg _) hb).2 hBound
  have hClose' : xNorm 6 (Y - y) ≤ ε^2 := by
    rw [hyFlow]
    exact hClose
  have hFit := hFrequency (hy 6) hY hAY₀ hAY hyBound hε (min_le_left _ _) hClose' hL
  have hFitNorm : normAmp (weightedAmp (centre A (L • dilate L (toAmp c Y))) ω) ≤
      Real.sqrt (J / 2 - 1) :=
    hFit.trans (by linarith)
  have hFitSquare :
      normAmp (weightedAmp (centre A (L • dilate L (toAmp c Y))) ω) ^ 2 ≤ J / 2 - 1 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hFitNorm 2).trans_eq
      (Real.sq_sqrt (by linarith))
  apply (le_div_iff₀ hLength).2
  rw [add_mul, inv_mul_cancel₀ hLength.ne', mul_comm (responseCoherentSquareCenter _),
    ← newton_center_frequency_identity A hL]
  linarith

end QG.Scalar.Laboratory
