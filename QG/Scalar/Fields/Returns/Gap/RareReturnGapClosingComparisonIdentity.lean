import QG.Scalar.Fields.Returns.Closing.RareReturnQuadraticColumn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearFreeWord

/-! Subtract the exact registered first derivative before comparing the words. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c}

/-- Compare the registered physical word with the free word followed by the
same final identification. After removing the exact difference of the two
first derivatives, only the signed wait defect on the nonvacuum part of
the first kicked state and its exact first column remain. The last kick
acts at the original strength and carries the same arbitrary phase. -/
theorem rareReturn_closing_compensated_wait_identity {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let V := U.trans D
    let W₁ (b : ℝ) := A.W S B ((b : ℂ) • g)
    let W₂ (b : ℝ) := A.W S B (-((b : ℂ) • q))
    let Δ (u : x.H.E) := D (x.F.free t (U u) - U (x.F.free t u))
    let τ := -1 / c.hbar
    ∃ opening pair : x.H.E,
      HasDerivAt (fun b => W₁ b S.vac) opening 0 ∧
      (∀ n, n ≠ 2 → S.wave n pair =ᵐ[volume] 0) ∧
      HasDerivAt (fun b : ℝ => D
        ((A.form (shift q)).quadraticPart.action S B ((-τ)*b)
          (x.F.free t ((A.form (shift g)).quadraticPart.action S B (τ*b) S.vac)))) (D pair) 0 ∧
      rareReturn_exitDerivative w (closingPulse c T z hz) L = V pair + Δ opening ∧
      ∀ (b : ℝ) (phase : ℂ),
        let Y := W₂ b (x.F.free t (W₁ b S.vac))
        let exit := D (x.energyMap (exitRun w (closingPulse c T z hz) L b x.o))
        phase⁻¹ • exit - V (phase⁻¹ • Y) -
          (b : ℂ) • (rareReturn_exitDerivative w (closingPulse c T z hz) L - V pair) =
          phase⁻¹ • V (W₂ b (V.symm (Δ (W₁ b S.vac - S.vac)))) - (b : ℂ) • Δ opening := by
  intro t g q U D V W₁ W₂ Δ τ
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum, hF]; rfl
  have hJ : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  have hU : U S.vac = S.vac := by
    have hP := (f.symmetries f.particle (by simp)).1
    have hR := (f.symmetries f.radial (by simp)).1
    change x.energyMap (x.J S.vac) = S.vac
    rw [hJ, hAssigned.1, show x.o = x.F.o from x.Q.vacuum,
      LinearIsometryEquiv.trans_apply, f.particle.symm_apply_eq.mpr hP.symm, hR]
    rw [hx]
    rfl
  have hFVac : x.F.free t S.vac = S.vac := by
    rw [← translations_time x.F, ← ho, show x.o = x.F.o from x.Q.vacuum]
    exact vacuum_character x.F (-t,0)
  obtain ⟨a₁, q₁, q₂, ha₁, ha₁₀, hq₁, _, _, _, hPair, hPure, hDer⟩ :=
    rareReturn_registered_quadratic_column hAssigned w A S B hx z hz T hL
  let opening := a₁ + (((-1 / c.hbar : ℝ) : ℂ) * Complex.I) • q₁
  let pair := (((-1 / c.hbar : ℝ) : ℂ) * Complex.I) • (x.F.free t q₁ + q₂)
  have hG : Amplitude g := line_valid (dilate_valid hL hz.1) L
  have hOpening : HasDerivAt (fun b => W₁ b S.vac) opening 0 := by
    obtain ⟨a, q', ha, ha₀, hq', _, hGraph⟩ := rareReturn_opening_stone_column hAssigned w A S B hx hG
    have hA : a = a₁ := by
      apply S.ext
      intro n
      by_cases hn : n = 1
      · subst n
        exact ha.trans ha₁.symm
      · exact (ha₀ n hn).trans (ha₁₀ n hn).symm
    have hQ : q' = q₁ := graphUnique hq' hq₁
    subst a
    subst q'
    have hd := ((w.physical g hG).2 _ _).mpr hGraph
    have hPull := Cutoffs.fixedDerivative (unitaryOp x.J.symm) hd
    have hCurve (b : ℝ) : x.J.symm (w.W (b • g) x.o) = W₁ b S.vac := by
      rw [← hJ, field_action x A S B hx w (line_valid hG b),
        LinearIsometryEquiv.symm_apply_apply]
      simp only [W₁, ← Complex.coe_smul]
    change HasDerivAt (fun b => x.J.symm (w.W (b • g) x.o))
      (x.J.symm (Complex.I • x.J ((-Complex.I) • a₁ + ((-1 / c.hbar : ℝ) : ℂ) • q₁))) 0 at hPull
    convert hPull using 1
    · exact funext fun b => (hCurve b).symm
    · simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, opening, smul_add, smul_smul,
        mul_comm Complex.I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hMap (u : x.H.E) : x.F.free T (V u) - V (x.F.free t u) = Δ u := by
    change x.F.free T (D (U u)) - D (U (x.F.free t u)) = _
    dsimp only [Δ]
    rw [map_sub]
    exact congrArg (fun v => v - D (U (x.F.free t u))) (undilate_free S hF hL T (U u)).symm
  have hD : rareReturn_exitDerivative w (closingPulse c T z hz) L = V pair + Δ opening := by
    change rareReturn_exitDerivative w (closingPulse c T z hz) L =
      V pair + (x.F.free T (V opening) - V (x.F.free t opening)) at hDer
    simpa only [hMap] using hDer
  refine ⟨opening, pair, hOpening, hPair, ?_, hD, ?_⟩
  · have hScaling : x.F.scaling L = S.scaling L := by rw [hF]; rfl
    simpa only [D, pair, hScaling, g, q, t, τ, neg_div, neg_neg] using hPure
  intro b phase Y exit
  have hCut (u : x.H.E) : V.symm (Δ u) = U.symm (x.F.free t (U u)) - x.F.free t u := by
    change U.symm (D.symm (D (x.F.free t (U u) - U (x.F.free t u)))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, map_sub, LinearIsometryEquiv.symm_apply_apply]
  have hCut' : V.symm (Δ (W₁ b S.vac - S.vac)) =
      U.symm (x.F.free t (U (W₁ b S.vac))) - x.F.free t (W₁ b S.vac) := by
    simp only [hCut, map_sub, hU, hFVac, U.symm_apply_eq.mpr hU.symm]
    abel
  have hScale : (L*b) • dilate L (amplitude c.hbar z) = (b : ℂ) • g := by
    simp only [← Complex.coe_smul, g, smul_smul, mul_comm L b, Complex.ofReal_mul]
  have hFlight : freeFlight t ((b : ℂ) • g) = (b : ℂ) • q := flight_smul t _ _
  have hg : Amplitude ((b : ℂ) • g) := amplitude_smul _ hG
  have hFree := A.closing_free_wait S B t hg S.vac
  rw [hFlight] at hFree
  have h := rareReturn_closing_installed_wait_defect w A S B hx z hz T hL b S.vac
  dsimp only at h
  rw [hScale, hFlight, hJ, ← hFree, ← hF] at h
  have he : exit = V (Y + W₂ b (U.symm (x.F.free t (U (W₁ b S.vac))) -
      x.F.free t (W₁ b S.vac))) := congrArg (fun u => D (x.energyMap u)) h
  rw [he, hD, hCut']
  simp only [map_add, map_smul, smul_add, add_sub_cancel_left]

end QG.Scalar.Fields
