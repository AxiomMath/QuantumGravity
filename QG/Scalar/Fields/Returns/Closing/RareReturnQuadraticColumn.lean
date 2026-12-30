import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCenteredEstimate
import QG.Scalar.Fields.Returns.Closing.RareReturnColumn

/-! The ordinary quadratic derivative and the effect of the installed wait. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn

/-- The linear coefficient in the centered free-word estimate is the sum
of the two quadratic Stone columns, transported at their signed dates. -/
theorem rareReturn_quadratic_column_derivative {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (L t : ℝ) {g : Amp} (hg : Amplitude g)
    {q₁ q₂ : H.E}
    (h₁ : Graph (((A.form (shift g)).quadraticPart).stoneSpectrum S B).operator S.vac q₁)
    (h₂ : Graph (((A.form (shift (-freeFlight t g))).quadraticPart).stoneSpectrum S B).operator S.vac q₂) :
    let F := S.fock c.hbar
    let P := (A.form (shift g)).quadraticPart
    let Q := (A.form (shift (freeFlight t g))).quadraticPart
    let τ := -1 / c.hbar
    HasDerivAt (fun b : ℝ => (S.scaling L).symm
      (Q.action S B ((-τ)*b) (F.free t (P.action S B (τ*b) S.vac))))
      ((S.scaling L).symm (((τ : ℂ) * Complex.I) • (F.free t q₁ + q₂))) 0 := by
  let F := S.fock c.hbar
  let P := (A.form (shift g)).quadraticPart
  let Q := (A.form (shift (freeFlight t g))).quadraticPart
  let Q' := (A.form (shift (-freeFlight t g))).quadraticPart
  let τ : ℝ := -1 / c.hbar
  have hQ (b : ℝ) (v : H.E) : Q'.action S B (τ*b) v = Q.action S B ((-τ)*b) v := by
    have h := A.wick_quadratic_smul S B (freeFlight_valid t hg) (-1) (τ*b) v
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
    rw [show τ*b*(-1) = (-τ)*b by ring] at h
    exact h
  have hScale : HasDerivAt (fun b : ℝ => τ*b) τ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul τ
  have hp := (stoneAlong (P.stone_action S B) h₁ 0).2
  have hq := (stoneAlong (Q'.stone_action S B) h₂ 0).2
  rw [P.action_zero] at hp
  rw [Q'.action_zero] at hq
  have hp' := hp.scomp_of_eq 0 hScale (mul_zero τ).symm
  have hq' := hq.scomp_of_eq 0 hScale (mul_zero τ).symm
  have hFree := Cutoffs.fixedDerivative (F.free t) hp'
  have hAt : F.free t (P.action S B (τ*0) S.vac) = S.vac := by
    rw [mul_zero, P.action_zero]
    change F.free t (S.expVec 0) = S.expVec 0
    rw [S.onFreeFlight c.quantum t zero_amplitude]
    congr 1
    funext k i
    simp [freeFlight]
  have hq'' : HasDerivAt (fun b : ℝ => Q'.action S B (τ*b) (F.free t (P.action S B (τ*0) S.vac)))
      (τ • Complex.I • q₂) 0 := by
    rw [hAt]
    exact hq'
  have hMove := moving_action_derivative (fun b : ℝ => Q'.action S B (τ*b))
    (fun v => ((Q'.continuous_action S B v).comp (continuous_const.mul continuous_id)).continuousAt)
    hFree hq''
  simp only [mul_zero, Q'.action_zero, ← Complex.coe_smul, smul_smul] at hMove
  rw [map_smul, ← smul_add, add_comm] at hMove
  have h := Cutoffs.fixedDerivative (unitaryOp (S.scaling L).symm) hMove
  change HasDerivAt (fun b : ℝ => (S.scaling L).symm
    (Q'.action S B (τ*b) (F.free t (P.action S B (τ*b) S.vac))))
    ((S.scaling L).symm (((τ : ℂ) * Complex.I) • (F.free t q₁ + q₂))) 0 at h
  simp_rw [hQ] at h
  exact h

/-- In the registered derivative the two cut single occupations cancel on
the ordinary carrier. The residual is the commutator between the signed
wait and the assigned identification, acting on the entire opening column. -/
theorem rareReturn_registered_quadratic_column {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let Q₁ := (A.form (shift g)).quadraticPart
    let Q₂ := (A.form (shift (-freeFlight t g))).quadraticPart
    let τ := ((-1 / c.hbar : ℝ) : ℂ) * Complex.I
    let V := (x.J.trans x.energyMap).trans (x.F.scaling L).symm
    ∃ a₁ q₁ q₂ : x.H.E,
      S.wave 1 a₁ =ᵐ[volume] rareSingleSector g ∧ (∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0) ∧
      Graph (Q₁.stoneSpectrum S B).operator S.vac q₁ ∧ (∀ n, n ≠ 2 → S.wave n q₁ =ᵐ[volume] 0) ∧
      Graph (Q₂.stoneSpectrum S B).operator S.vac q₂ ∧ (∀ n, n ≠ 2 → S.wave n q₂ =ᵐ[volume] 0) ∧
      let opening := a₁ + τ • q₁
      let pair := τ • (x.F.free t q₁ + q₂)
      let Q := (A.form (shift (freeFlight t g))).quadraticPart
      (∀ n, n ≠ 2 → S.wave n pair =ᵐ[volume] 0) ∧
      HasDerivAt (fun b : ℝ => (S.scaling L).symm
        (Q.action S B ((1 / c.hbar)*b) (x.F.free t (Q₁.action S B ((-1 / c.hbar)*b) S.vac))))
        ((S.scaling L).symm pair) 0 ∧
      rareReturn_exitDerivative w (closingPulse c T z hz) L =
        V pair + (x.F.free T (V opening) - V (x.F.free t opening)) := by
  intro t g Q₁ Q₂ τ V
  have hg : Amplitude g := line_valid (dilate_valid hL hz.1) L
  have hClose : L • dilate L (-freeFlight T (amplitude c.hbar z)) = -freeFlight t g := by
    funext k i
    simp only [t, g, freeFlight, dilate, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
      norm_smul, Real.norm_of_nonneg hL.le]
    rw [show T * (L * ‖k‖) = L * T * ‖k‖ by ring]
    ring
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨a₁, a₂, q₁, q₂, ha₁, ha₁₀, ha₂, ha₂₀, hq₁, hq₁₀, hq₂, hq₂₀, hDeriv⟩ :=
    rareReturn_exitDerivative_opening_columns hAssigned w A S B hx z hz T hL
  rw [hClose] at ha₂ hq₂
  refine ⟨a₁, q₁, q₂, ha₁, ha₁₀, hq₁, hq₁₀, hq₂, hq₂₀, ?_, ?_, ?_⟩
  · intro n hn
    rw [hF]
    filter_upwards [S.wave_smul n τ ((S.fock c.hbar).free t q₁ + q₂),
      S.wave_add n ((S.fock c.hbar).free t q₁) q₂, free_wave S c.hbar t n q₁,
      hq₁₀ n hn, hq₂₀ n hn] with k hsm hAdd hWait h₁ h₂
    simp only [hsm, hAdd, hWait, h₁, h₂, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
      smul_zero, add_zero]
  · simpa only [hF, Q₁, τ, neg_div, neg_neg] using
      rareReturn_quadratic_column_derivative A S B L t hg hq₁ hq₂
  have hCancel : x.F.free t a₁ + a₂ = 0 := by
    rw [hF]
    exact rareReturn_single_cancel S c.quantum t hg ha₁ ha₂ ha₁₀ ha₂₀
  change rareReturn_exitDerivative w (closingPulse c T z hz) L =
    V (τ • (x.F.free t q₁ + q₂)) + (x.F.free T (V (a₁ + τ • q₁)) - V (x.F.free t (a₁ + τ • q₁)))
  change rareReturn_exitDerivative w (closingPulse c T z hz) L =
    x.F.free T (V (a₁ + τ • q₁)) + V (a₂ + τ • q₂) at hDeriv
  rw [hDeriv]
  simp only [map_add, map_smul, smul_add]
  rw [eq_neg_of_add_eq_zero_right hCancel, map_neg]
  abel

end QG.Scalar.Fields
