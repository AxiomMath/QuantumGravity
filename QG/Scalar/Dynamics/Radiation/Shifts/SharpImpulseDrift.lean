import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseScaled
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseQuadratic
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice

/-! The affine part of the cut kick has a shifted graph price on its enlarged annulus. -/

noncomputable section

open Filter MeasureTheory Set
namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private scaled_annular_label from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private configuration_support normAmp_configuration undilated_configuration_support
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {H : Hilbert} {c : Constants}

private theorem impulse_weyl_annulus_price {δ M K C : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C) (m : ℕ) :
    ∃ D ≥ (1 : ℝ), ∀ u ≥ (1 : ℝ),
      let R := 2*(1+M)*u
      let r := δ/(2*u)
      let W := (1+R)^m*(1+r^(-3/4 : ℝ))
      let N := K*u^4
      (1+C*(c.hbar*R*W*N)+c.hbar*R*N^2)^m ≤ D*u^((m+9)*m) := by
  let A := 2*(1+M)
  let B := (δ/2)^(-3/4 : ℝ)
  let F := (1+A)^m*(1+B)
  let G := 1 + C*(c.hbar*A*F*K) + c.hbar*A*K^2
  have hG : 1 ≤ G := by
    have h₁ : 0 ≤ C*(c.hbar*A*F*K) := by dsimp [A, F, B]; positivity [c.quantum]
    have h₂ : 0 ≤ c.hbar*A*K^2 := by dsimp [A]; positivity [c.quantum]
    dsimp [G]
    linarith
  refine ⟨G^m,one_le_pow₀ hG,?_⟩
  intro u hu R r W N
  have hu₀ := zero_lt_one.trans_le hu
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : r = (δ/2)*u⁻¹ := by dsimp [r]; field_simp
  have hInv : r^(-3/4 : ℝ) = B*u^(3/4 : ℝ) := by
    rw [hr, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hu₀.le,
      ← Real.rpow_neg hu₀.le]
    congr 1
    ring
  have hR : 1+R ≤ (1+A)*u := by
    change 1+A*u ≤ (1+A)*u
    nlinarith
  have hW : W ≤ F*u^(m+1) := by
    dsimp only [W, F]
    rw [hInv]
    have hR₀ : 0 ≤ 1+R := by dsimp [R]; positivity
    have hU : u^(3/4 : ℝ) ≤ u := by
      nth_rw 2 [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
    calc
      _ ≤ ((1+A)*u)^m*((1+B)*u) :=
        mul_le_mul (pow_le_pow_left₀ hR₀ hR _)
          (by rw [add_mul, one_mul]; exact add_le_add hu (mul_le_mul_of_nonneg_left hU hB))
          (by positivity) (by dsimp [A]; positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have hF : 0 ≤ F := by dsimp [F, A]; positivity
  have hLin :
      C*(c.hbar*R*W*N) ≤ (C*(c.hbar*A*F*K))*u^(m+9) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW (by dsimp [R]; positivity [c.quantum]))
        (by dsimp [N]; positivity)) hC).trans ?_
    calc
      _ = (C*(c.hbar*A*F*K))*u^(m+6) := by
        dsimp only [R, N, A]
        have hPow : u^(m+6) = u^(m+1)*u^4*u := by
          rw [← pow_add, ← pow_succ]
        rw [hPow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega))
        (by dsimp [A]; positivity [c.quantum])
  have hMean : c.hbar*R*N^2 ≤ (c.hbar*A*K^2)*u^(m+9) := by
    calc
      _ = (c.hbar*A*K^2)*u^9 := by dsimp only [N, R, A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega))
        (by dsimp [A]; positivity [c.quantum])
  calc
    _ ≤ (G*u^(m+9))^m := by
      apply pow_le_pow_left₀ (by dsimp [R, W, N]; positivity [c.quantum]) _ _
      calc
        _ ≤ u^(m+9) + (C*(c.hbar*A*F*K))*u^(m+9) + (c.hbar*A*K^2)*u^(m+9) :=
          add_le_add (add_le_add (one_le_pow₀ hu) hLin) hMean
        _ = _ := by dsimp [G]; ring
    _ = _ := by rw [mul_pow, ← pow_mul]

set_option maxHeartbeats 850000 in
theorem shifted_cut_drift_comoving (a : Shear c) (S : Sectors H)
    {f : Amp} (hf : Annular f) (m : ℕ) {K M ε : ℝ}
    (_hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∀ {L b t : ℝ} (hL : 1 ≤ L) (_B : WhiteBasis),
      |b| ≤ M → |t| ≤ K* |b| →
      let D := dilationFrame (zero_lt_one.trans_le hL)
      let P := a.form (shift (dilate L (L • f)))
      let s := L*(1+L*b^2)-1
      ∀ {v z : H.E},
        Graph ((impulseShiftedEnergy (S.fock c.hbar).energy s).power m) v z →
        (impulseShiftedEnergy (S.fock c.hbar).energy s).graphBound m
          (S.M (D.symm (t^2 • P.drift (-1/c.hbar))) v) (C*L^ε*‖z‖) := by
  obtain ⟨δ,R,hδ,hR,hSupport⟩ := hf.2.2
  have hR₀ := (hδ.trans hR).le
  obtain ⟨A,hA,hDrift⟩ := rareReturn_annular_drift a hδ hR₀
  obtain ⟨J,hJ,hWeyl⟩ := shifted_displacement_annular_integer (c := c) S m
  let N := 1+2*normAmp f
  let τ := -1/c.hbar
  let F := 3*A* |τ| * N^2*(K^2*M)
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨G,hG,hPrice⟩ := impulse_weyl_annulus_price (c := c) hδ hR₀ hF hJ.le m
  obtain ⟨I,hI,hLog⟩ := impulse_annular_log_bound hδ ((m+9)*m) hε
  refine ⟨G*I,one_le_mul_of_one_le_of_one_le hG hI,?_⟩
  intro L b t hL B hb ht D P s v z hz
  have hLp := zero_lt_one.trans_le hL
  have hs : 0 ≤ s := by dsimp [s]; nlinarith [mul_nonneg hLp.le (mul_nonneg hLp.le (sq_nonneg b))]
  let g := dilate L (L • f)
  let ℓ := rareReturn_annularLog δ L
  let r := δ/(2*ℓ)
  let R' := 2*(1+R)*ℓ
  let d := D.symm (t^2 • P.drift τ)
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hr : 0 < r := by dsimp [r]; positivity
  have hR' : 0 ≤ R' := by dsimp [R']; positivity
  have hgn₀ : normAmp f ≤ normAmp f := le_rfl
  obtain ⟨hg₀,hg₀Band,hg₀N⟩ := scaled_annular_label hLp hf.1 hSupport hgn₀
  have hScale : g = L • dilate L f := by
    change dilate L ((L : ℂ) • f) = (L : ℂ) • dilate L f
    exact dilate_smul_amp _ _ _
  have hg : Amplitude g := hScale ▸ hg₀
  have hgBand := shift_support hg (by rw [hScale]; exact hg₀Band)
  have hgN : ‖shift g‖ ≤ L*N := by
    refine (shift_bound hg).trans ?_
    rw [hScale]
    exact (mul_le_mul_of_nonneg_left hg₀N (by norm_num)).trans (by
      dsimp [N]; nlinarith)
  obtain ⟨hBand,hNorm⟩ := (hDrift hLp (shift g) B hgBand τ 0).1
  let d₀ : realFrameSpace := t^2 • P.drift τ
  have hBand' : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R'/L) →
      frameRep d₀ k = 0 := by
    have hrEq : r/L = δ/(2*L*ℓ) := by dsimp [r]; ring
    filter_upwards [hBand, frameRep_smul (t^2 : ℝ) (P.drift τ)] with k hk hsc hOut
    change frameRep (((t^2 : ℝ) : ℂ) • (P.drift τ : RealFrameAmbient)) k = 0
    rw [hsc]
    change ((t^2 : ℝ) : ℂ) • frameRep (P.drift τ) k = 0
    rw [hk (by simpa only [R', hrEq, ℓ] using hOut), smul_zero]
  have hSupport' := configuration_support (undilated_configuration_support hLp (u := d₀) hBand')
  have ht₂ : t^2 ≤ (K^2*M)* |b| := by
    calc
      _ = |t|^2 := (sq_abs t).symm
      _ ≤ (K* |b|)^2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      _ = K^2*(|b| * |b|) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (by positivity)
  have hDriftN : ‖P.drift τ‖ ≤ 3*A*ℓ^4* |τ| * N^2*L := by
    refine hNorm.trans ?_
    calc
      _ ≤ 3*(A*ℓ^4/L)* |τ| * (L*N)^2 := by gcongr
      _ = _ := by field_simp
  have hSize : normAmp (configuration d) ≤ (F*ℓ^4)*Real.sqrt (1+s) := by
    rw [normAmp_configuration]
    change ‖D.symm (t^2 • P.drift τ)‖ ≤ _
    rw [D.symm.norm_map, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      show 1+s = L*(1+L*b^2) by dsimp [s]; ring]
    calc
      _ ≤ ((K^2*M)* |b|)*(3*A*ℓ^4* |τ| * N^2*L) :=
        mul_le_mul ht₂ hDriftN (norm_nonneg _) (by positivity)
      _ = (F*ℓ^4)*(L* |b|) := by dsimp [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (impulse_strength_le_shift_sqrt hL) (by positivity)
  obtain ⟨y,hy,hyN⟩ := hWeyl hs hr hR' (show 0 ≤ F*ℓ^4 by positivity)
    (config_valid d) hSupport' hSize hz
  refine ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact (hPrice ℓ hℓ).trans ((mul_le_mul_of_nonneg_left (hLog L hL)
    (zero_le_one.trans hG)).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation
