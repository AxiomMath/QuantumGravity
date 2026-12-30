import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearDerivative
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCenteredEstimate

/-! Identify the zero jet of the centered freely transported word. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private quadratic_vacuum_graph_two from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

variable {c : Constants} {x : Realized c}

/-- The two quadratic parts in the free comparison have vacuum value and
the same bare shear derivative already identified in the actual closing
word. The negative second kick is run at the signed laboratory duration. -/
theorem rareReturn_gapNonlinear_free_jet (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let g := L • dilate L (amplitude c.hbar z)
    let t := L*T
    let q := freeFlight t g
    let τ := -1 / c.hbar
    let P := (A.form (shift g)).quadraticPart
    let Q := (A.form (shift q)).quadraticPart
    let F := S.fock c.hbar
    let v (b : ℝ) := (S.scaling L).symm
      (Q.action S B ((-τ)*b) (F.free t (P.action S B (τ*b) S.vac)))
    v 0 = S.vac ∧ ∃ a,
      HasDerivAt v a 0 ∧
      S.wave 2 a =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
        (rareShearFilter x.θ.boundary.cut.cut L) 0 ∧
      ∀ n, n ≠ 2 → S.wave n a =ᵐ[volume] 0 := by
  intro g t q τ P Q F v
  let g₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
  let Q₂ := (A.form (shift g₂)).quadraticPart
  have hg : Amplitude g := line_valid (dilate_valid hL hz.1) L
  have hq : Amplitude q := freeFlight_valid t hg
  have hclose : g₂ = (-1 : ℂ) • q := by
    funext k i
    simp only [g₂, q, g, t, freeFlight, dilate, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
      norm_smul, Real.norm_of_nonneg hL.le, smul_eq_mul]
    rw [show T * (L * ‖k‖) = L*T * ‖k‖ by ring]
    ring
  have hF : x.F = F := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  let W : Unitary x.H x.H := translations F.charge c.hbar (-t,0)
  have hW (u : x.H.E) : W u = F.free t u := translations_time F t u
  have hVac : W S.vac = S.vac := vacuum_character F (-t,0)
  have hv₀ : v 0 = S.vac := by
    simp only [v, mul_zero, P.action_zero, Q.action_zero, ← hW, hVac]
    exact (S.scaling L).symm_apply_eq.mpr (S.scaling_vac hL).symm
  refine ⟨hv₀, ?_⟩
  obtain ⟨q₁, h₁, _, _⟩ := quadratic_vacuum_graph_two S B P rfl rfl
  obtain ⟨q₂, h₂, _, _⟩ := quadratic_vacuum_graph_two S B Q₂ rfl rfl
  let U₁ (u : ℝ) := P.action S B (τ*u)
  let U₂ (u : ℝ) := Q₂.action S B (τ*u)
  let a := (S.scaling L).symm (((τ : ℂ) * Complex.I) • (W q₁ + q₂))
  have h₂action (u : ℝ) (y : x.H.E) : U₂ u y = Q.action S B ((-τ)*u) y := by
    simp only [U₂, Q₂, hclose, Q]
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, A.wick_quadratic_smul S B hq]
    rw [show τ * u * (-1) = -τ * u by ring]
  have hScale (u : ℝ) : HasDerivAt (fun s : ℝ => τ*s) τ u :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul τ
  have hVac₁ : HasDerivAt (fun s => U₁ s S.vac) (((τ : ℂ) * Complex.I) • q₁) 0 := by
    have h := ((P.stone_action S B).2 _ _).2 h₁
    have h' : HasDerivAt (fun t => P.action S B t S.vac) (Complex.I • q₁) (τ * 0) := by
      simpa only [mul_zero] using h
    have ht := h'.scomp 0 (hScale 0)
    simpa only [U₁, mul_zero, Function.comp_def, ← Complex.coe_smul, smul_smul] using ht
  have hVac₂ : HasDerivAt (fun s => U₂ s S.vac) (((τ : ℂ) * Complex.I) • q₂) 0 := by
    have h := ((Q₂.stone_action S B).2 _ _).2 h₂
    have h' : HasDerivAt (fun t => Q₂.action S B t S.vac) (Complex.I • q₂) (τ * 0) := by
      simpa only [mul_zero] using h
    have ht := h'.scomp 0 (hScale 0)
    simpa only [U₂, mul_zero, Function.comp_def, ← Complex.coe_smul, smul_smul] using ht
  have hInner := Cutoffs.fixedDerivative (unitaryOp W) hVac₁
  have hFix : W (U₁ 0 S.vac) = S.vac := by simp only [U₁, mul_zero, P.action_zero, hVac]
  have h₀₂ (y : x.H.E) : U₂ 0 y = y := by simp only [U₂, mul_zero, Q₂.action_zero]
  have hCont (y : x.H.E) : ContinuousAt (fun s => U₂ s y) 0 :=
    ((Q₂.continuous_action S B y).comp (continuous_const.mul continuous_id)).continuousAt
  have hd₂ : HasDerivAt (fun s => U₂ s (W (U₁ 0 S.vac))) (((τ : ℂ) * Complex.I) • q₂) 0 := by
    simpa only [hFix] using hVac₂
  have hProd := moving_action_derivative U₂ hCont hInner hd₂
  have hD := Cutoffs.fixedDerivative (unitaryOp (S.scaling L).symm) hProd
  change HasDerivAt (fun s => (S.scaling L).symm (U₂ s (W (U₁ s S.vac))))
    ((S.scaling L).symm ((((τ : ℂ) * Complex.I) • q₂) + U₂ 0 (W (((τ : ℂ) * Complex.I) • q₁)))) 0 at hD
  have hDeriv : HasDerivAt v a 0 := by
    simpa only [v, a, U₁, ← hW, h₀₂, h₂action, map_smul,
      ← smul_add, add_comm q₂ (W q₁)] using hD
  have hA : a = (x.F.scaling L).symm ((((-1 / c.hbar : ℝ) : ℂ) * Complex.I) •
      (x.F.free (L*T) q₁ + q₂)) := by simp only [a, hF, F, Sectors.fock, hW, t, τ]
  refine ⟨a, hDeriv, ?_⟩
  rw [hA]
  exact rareReturn_gapNonlinear_bare_closed A S B hx z hz hs T hL h₁ h₂

end QG.Scalar.Fields
