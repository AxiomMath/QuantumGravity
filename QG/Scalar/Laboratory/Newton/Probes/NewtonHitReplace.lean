import QG.Scalar.Laboratory.Newton.Probes.NewtonHitResidual
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPerturb
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalOrbit

/-! Transfer of the position tests to the two actual moving columns. -/

noncomputable section

open Filter Set ContinuousLinearMap

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- On both energy placements, the three operator-norm tests on the
selected occupation imply the position tests on the moving cut and on
its local difference row. -/
theorem newton_hit_replace {c : Constants} (s : Schedule) {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {C : ℝ} (hC : 0 ≤ C)
    (hidden : Hidden c visible K C) (pos : Position c first near)
    (D : Bool → NewtonLocalGroup c) (i : Bool) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℝ, ∀ j ≥ first, ∀ (t : ℝ)
      (P R : Op completedHilbert) (u : completedHilbert.E),
      let n := ⌈L^4⌉₊
      let δ := (L^8)⁻¹
      let y := (D i).flow t (if i then (D false).flow (-1/c.hbar) u else u)
      let A := newtonHitPath D i P t
      let F := (D i).row n
      let T := newtonColourVisible c visible stage K d n
      let E : Spectrum completedHilbert := (base c).F.energy
      let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
      let M (b : Bool) := (if b then N else 1) * E.P (newtonColourBand d 3)
      IsStarProjection P → IsStarProjection R → Commute R (newtonHitQ n) →
      ‖u‖ ≤ 1 → ‖u - P u‖ ≤ δ → ‖y - newtonHitQ n y‖ ≤ 3*δ →
      ‖(1-R) * (newtonHitQ n * A * newtonHitQ n)‖ ≤ 2*δ →
      (∀ b, let X := M b * (R * newtonHitQ n)
        ‖(1-near j)*X‖ ≤ δ ∧ ‖(1-near j)*(F*X)‖ ≤ δ ∧ ‖(1-near j)*(T*X)‖ ≤ δ) →
      let w := newtonLocalCut c d L y
      ∀ x, x = w ∨ x = N w →
        ‖near j x - x‖ ≤ (L^7)⁻¹ ∧ ‖near j ((F-T) x) - (F-T) x‖ ≤ L⁻¹/2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    newton_hit_perturb (stage := stage) hC hidden pos (D i)] with L hL perturb
  intro d j hj t P R u n δ y A F T E N M hP hR hRQ hu hInput hTail hNear hTests w x hx
  let Q := newtonHitQ n
  have hδ : 0 ≤ δ := by positivity
  have hδ₂ : δ ≤ (L^2)⁻¹ :=
    inv_anti₀ (pow_pos (zero_lt_one.trans_le hL) 2) (pow_le_pow_right₀ hL (by decide : 2 ≤ 8))
  have hPlace : ∃ b : Bool, x = M b (Q y) := by
    rcases hx with rfl | rfl
    · refine ⟨false, ?_⟩
      change E.P (newtonColourBand d 3) (Q y) =
        ((1 : Op completedHilbert) * E.P (newtonColourBand d 3)) (Q y)
      rw [one_mul]
    · exact ⟨true, rfl⟩
  obtain ⟨b, rfl⟩ := hPlace
  let X := M b * (R * Q)
  obtain ⟨hM, hMQ, _⟩ := newton_hit_residual_placements c s j n d b
  obtain ⟨_, hy, hResidual⟩ :=
    newton_hit_residual D i t n P R u hδ hP hR hu hInput hTail hNear
  have hQQ : Q * Q = Q := (newtonHitQ_mul (le_refl n)).1
  have hCountX : Q * X = X := by
    change Q * (M b * (R * Q)) = M b * (R * Q)
    rw [← mul_assoc Q, hMQ.symm.eq, mul_assoc (M b),
      ← mul_assoc Q R Q, hRQ.symm.eq, mul_assoc R Q Q, hQQ]
  have hCountActual : Q * (M b * Q) = M b * Q := by
    rw [← mul_assoc Q, hMQ.symm.eq, mul_assoc (M b), hQQ]
  have hAt (B : Op completedHilbert) (hB : ‖(1-near j)*B‖ ≤ δ) :
      ‖near j (B y) - B y‖ ≤ δ := by
    rw [norm_sub_rev]
    change ‖((1-near j)*B) y‖ ≤ δ
    exact (((1-near j)*B).le_of_opNorm_le hB y).trans
      (mul_le_of_le_one_right hδ hy)
  obtain ⟨hTestX, hTestF, hTestT⟩ := hTests b
  have hClose : ‖M b (Q y) - X y‖ ≤ 8*δ :=
    (hResidual (M b) hM).trans (mul_le_mul_of_nonneg_right (by norm_num) hδ)
  exact perturb d j hj (M b (Q y)) (X y)
    (DFunLike.congr_fun hCountActual y) (DFunLike.congr_fun hCountX y) hClose
    (hAt X hTestX) ((hAt (F*X) hTestF).trans hδ₂) ((hAt (T*X) hTestT).trans hδ₂)

end QG.Scalar.Laboratory
