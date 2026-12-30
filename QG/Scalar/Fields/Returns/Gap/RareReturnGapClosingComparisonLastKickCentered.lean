import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingCentreLastKick
import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand

/-! The actual last kick on an incident displaced column in ordinary comoving coordinates. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- Remove the ordinary incident centre before propagating any energy
graph. The scalar displayed here is the scalar of the actual last kick. -/
theorem rareReturn_closing_lastKick_centered {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {q : Amp} (hq : Amplitude q) (b : ℝ) (v : H.E) :
    let τ := -1 / c.hbar
    let Q := A.form (shift q)
    let P := Q.quadraticPart.pullback (dilationFrame hL)
    let D := (S.scaling L).symm
    D (A.W S B (-((b : ℂ) • q)) (S.displacement ((b : ℂ) • q) (S.scaling L v))) =
      wave (-τ) (b^3 * Q.r) • D
        (S.M (b^2 • Q.drift (-τ)) (S.scaling L (P.action S B ((-τ)*b) v))) := by
  intro τ Q P D
  have hq' : Amplitude (-((b : ℂ) • q)) := amplitude_neg (amplitude_smul _ hq)
  have hDisplacement : S.displacement (-((b : ℂ) • q))
      (S.displacement ((b : ℂ) • q) (S.scaling L v)) = S.scaling L v := by
    simpa only [neg_neg] using S.displacement_inv hq' (S.scaling L v)
  have hAction : Q.quadraticPart.action S B ((-τ)*b) (S.scaling L v) =
      S.scaling L (P.action S B ((-τ)*b) v) := by
    exact ((S.scaling L).symm_apply_eq.mp
      (Q.quadraticPart.action_pullback_dilation S B hL ((-τ)*b) v))
  rw [rareReturn_closing_lastKick_factors S A B hq, map_smul, hDisplacement, hAction]

set_option maxHeartbeats 900000 in
/-- After its ordinary displacement and its scalar are removed, the actual
last kick differs from identity by a linear-strength Wick term and a
count-scale drift term. Only one extra comoving energy order is needed.
The constants precede the scale, signed strength, and incident column. -/
theorem rareReturn_closing_lastKick_centered_move {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C W : ℕ → ℝ, (∀ m, 0 < C m) ∧ (∀ m, 0 < W m) ∧
      ∀ {L : ℝ} (_hL : 0 < L) (B : WhiteBasis) {q : Amp}, Amplitude q →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
        ∀ N ≥ (0 : ℝ), ‖shift q‖ ≤ L*N →
        let Hlog := rareReturn_annularLog δ L
        let r := δ / (2*Hlog)
        let R := 2*(1+M)*Hlog
        let τ := -1 / c.hbar
        let Q := A.form (shift q)
        let K (m : ℕ) := C m * ((1+R)^(m+1) * (1+r^(-1/2 : ℝ)))^2 *
          Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / Real.sqrt (r^3) * N
        let J (m : ℕ) := W m * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ))) * Hlog^4 * |τ| * N^2
        ∀ (m : ℕ) (b : ℝ) {v y : H.E},
          Graph ((S.fock c.hbar).energy.power (m+1 : ℕ)) v y →
          let t := |(-τ)*b|
          let s := L*b^2
          let a := wave (-τ) (b^3 * Q.r)
          (S.fock c.hbar).energy.graphBound m
            (a⁻¹ • (S.scaling L).symm
              (A.W S B (-((b : ℂ) • q)) (S.displacement ((b : ℂ) • q) (S.scaling L v))) - v)
            ((t * Real.exp (K m * t) * K m +
              s * Real.exp (s * J m) * J m * Real.exp (K (m+1) * t)) * ‖y‖) := by
  obtain ⟨C, hC, hQuad⟩ := rareReturn_annular_quadratic_graphControl A S hδ hM
  obtain ⟨F, hF, hDrift⟩ := rareReturn_annular_drift A hδ hM
  obtain ⟨W, hW, hMove⟩ := rareReturn_annular_comoving_displacement S c.quantum
  refine ⟨C, fun m => 3 * W m * F, hC, fun m => by positivity [hW m], ?_⟩
  intro L hL B q hq hBand N hN hSize Hlog r R τ Q K J m b v y hy t s a
  have hLog : 0 < Hlog := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let E := (S.fock c.hbar).energy
  let P := Q.quadraticPart.pullback (dilationFrame hL)
  let cost (j : ℕ) := C j * ((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / Real.sqrt (r^3)
  let A₀ (j : ℕ) := cost j / L * ‖shift q‖
  have hControl : P.GraphControl S B E A₀ := by
    convert hQuad hL (shift q) B hBand using 2
    dsimp only [A₀, cost, r, R, Hlog]
    ring
  have hCost (j : ℕ) : A₀ j ≤ K j := by
    calc
      _ ≤ cost j / L * (L*N) := mul_le_mul_of_nonneg_left hSize (by dsimp [cost]; positivity [hC j])
      _ = _ := by dsimp only [K, cost]; field_simp [hL.ne']
  let w := P.action S B ((-τ)*b) v
  let d := Q.drift (-τ)
  let W₀ := W m * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ)))
  let B₀ := W₀ * ‖d‖
  obtain ⟨hD, hDNorm⟩ := (hDrift hL (shift q) B hBand (-τ) 0).1
  have hD' : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0 := by
    simpa only [d, Q, show r/L = δ / (2*L*Hlog) by dsimp [r]; ring, R, Hlog] using hD
  have hDSize : ‖d‖ ≤ 3*F*Hlog^4*|τ| * L*N^2 := by
    change ‖d‖ ≤ 3 * (F * Hlog^4 / L) * |-τ| * ‖shift q‖^2 at hDNorm
    rw [abs_neg] at hDNorm
    refine hDNorm.trans ?_
    calc
      _ ≤ 3 * (F * Hlog^4 / L) * |τ| * (L*N)^2 := by gcongr
      _ = _ := by field_simp [hL.ne']
  have hB : b^2*B₀ ≤ s*J m := by
    calc
      _ ≤ b^2 * (W₀ * (3*F*Hlog^4*|τ| * L*N^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDSize (by dsimp [W₀]; positivity [hW m]))
          (sq_nonneg b)
      _ = _ := by dsimp only [W₀, s, J]; ring
  let D := (S.scaling L).symm
  let U := D (S.M (b^2 • d) (S.scaling L w))
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨y₁, hy₁, hy₁N⟩ := hControl.action_sub_bound hE m ((-τ)*b) hy
  obtain ⟨y₂, hy₂, hy₂N⟩ := hControl.action_bound hE (m+1) ((-τ)*b) hy
  obtain ⟨y₃, hy₃, hy₃N⟩ := hMove B hL hr hR d hD' m (b^2) hy₂
  change Graph (E.power m) (w-v) y₁ at hy₁
  change Graph (E.power m) (U-w) y₃ at hy₃
  have hEq : D (A.W S B (-((b : ℂ) • q)) (S.displacement ((b : ℂ) • q) (S.scaling L v))) =
      a • U := rareReturn_closing_lastKick_centered A S B hL hq b v
  have ha : a ≠ 0 := by dsimp [a, wave]; exact Complex.exp_ne_zero _
  rw [hEq, smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨y₁+y₃, ?_, ?_⟩
  · have he : w-v + (U-w) = U-v := by abel
    rw [← he]
    exact graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hy₁) (graphMem.mp hy₃))
  · change ‖y₁‖ ≤ t * Real.exp (A₀ m * t) * A₀ m * ‖y‖ at hy₁N
    change ‖y₂‖ ≤ Real.exp (A₀ (m+1) * t) * ‖y‖ at hy₂N
    change ‖y₃‖ ≤ |b^2| * Real.exp (B₀ * |b^2|) * B₀ * ‖y₂‖ at hy₃N
    rw [abs_of_nonneg (sq_nonneg b), show b^2 * Real.exp (B₀ * b^2) * B₀ =
      (b^2*B₀) * Real.exp (b^2*B₀) by rw [mul_comm B₀ (b^2)]; ring] at hy₃N
    have hPos (j : ℕ) : 0 ≤ A₀ j := hControl.nonneg j
    have hPosB : 0 ≤ b^2*B₀ := by dsimp [B₀, W₀]; positivity [hW m]
    have hPosT : 0 ≤ t := abs_nonneg _
    have hExp (j : ℕ) : Real.exp (A₀ j * t) ≤ Real.exp (K j * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hCost j) hPosT)
    have h₁ : ‖y₁‖ ≤ t * Real.exp (K m * t) * K m * ‖y‖ := hy₁N.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (hExp m) hPosT) (hCost m) (hPos m) (by positivity))
        (norm_nonneg _))
    have h₂ : ‖y₂‖ ≤ Real.exp (K (m+1) * t) * ‖y‖ := hy₂N.trans
      (mul_le_mul_of_nonneg_right (hExp (m+1)) (norm_nonneg _))
    have h₃ : ‖y₃‖ ≤ (s*J m) * Real.exp (s*J m) * (Real.exp (K (m+1) * t) * ‖y‖) :=
      hy₃N.trans (mul_le_mul
        (mul_le_mul hB (Real.exp_le_exp.mpr hB) (Real.exp_nonneg _) (hPosB.trans hB))
        h₂ (norm_nonneg _) (mul_nonneg (hPosB.trans hB) (Real.exp_nonneg _)))
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

end QG.Scalar.Fields
