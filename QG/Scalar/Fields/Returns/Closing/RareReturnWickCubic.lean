import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
import QG.Scalar.Fields.Returns.Closing.RareReturnWickTranslation

/-! The cubic translation in the exact centered closing factorization. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option maxHeartbeats 1000000 in
/-- The closing drift induces a further displacement after it passes the
second quadratic. The price in the ordinary comoving graph is the product
of the absolute strength, the count scale, and the annular graph weights.
The input bound is in the graph one order higher. -/
theorem rareReturn_closing_cubic_graph {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ {L : ℝ} (_hL : 0 < L) (_B : WhiteBasis)
      (g q : Amp) (t τ N : ℝ), 0 ≤ N →
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
      ‖shift g‖ ≤ L * N → ‖shift q‖ ≤ L * N →
      ∀ (m : ℕ) (b : ℝ) {v u : H.E},
        Graph ((S.fock c.hbar).energy.power ((m+1 : ℕ) : ℝ)) v u →
        let H := rareReturn_annularLog δ L
        let r := δ / (2*H)
        let R := 2*(1+M)*H
        let P := A.form (shift g)
        let Q := A.form (shift q)
        let D := configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))
        let d := (Q.quadraticPart.translated (shift D)).drift 1
        let K := C m * ((1+R)^(m+1) * (1 + r ^ (-3/4 : ℝ))) * H^8 * |τ|^2 * N^3
        let s := L*b^2
        (S.fock c.hbar).energy.graphBound m
          ((S.scaling L).symm (S.M (((-τ)*b^3) • d) (S.scaling L v)) - v)
          (|b| * s * K * Real.exp (|b| * s * K) * ‖u‖) := by
  obtain ⟨C, hC, hDrift⟩ := rareReturn_annular_drift A hδ hM
  obtain ⟨W, hW, hDispl⟩ := rareReturn_annular_comoving_displacement S c.quantum
  refine ⟨fun m => 36 * W m * C^2, fun m => by positivity [hW m], ?_⟩
  intro L hL B g q t τ N hN hg hq hNg hNq m b v u hvu
  dsimp only
  let H := rareReturn_annularLog δ L
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  let r := δ / (2*H)
  let R := 2*(1+M)*H
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let P := A.form (shift g)
  let Q := A.form (shift q)
  let a := configuration (Q.drift (-τ))
  let f := freeFlight t (configuration (P.drift τ))
  let D := a + f
  let d := (Q.quadraticPart.translated (shift D)).drift 1
  let J := C * H^4 / L
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let V := (1+R)^(m+1) * (1 + r ^ (-3/4 : ℝ))
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hSize : ‖shift D‖ ≤ 6 * J * |τ| * ‖shift g‖^2 := by
    have ha : Amplitude a := config_valid _
    have hf : Amplitude f := freeFlight_valid t (config_valid _)
    have he : shift D = shift f := by
      rw [show D = a + f from rfl, shift_add ha hf, show shift a = 0 from shift_config _, zero_add]
    have h := shift_bound hf
    rw [show normAmp f = ‖P.drift τ‖ by rw [show f = freeFlight t (configuration (P.drift τ)) from rfl,
      normAmp_flight, normAmp_configuration]] at h
    have hP := ((hDrift hL (shift g) B hg τ 0).1).2
    rw [he]
    exact h.trans ((mul_le_mul_of_nonneg_left hP (by norm_num)).trans_eq (by dsimp [J, H]; ring))
  obtain ⟨hSupport, hNorm⟩ := (hDrift hL (shift q) B hq 1 (shift D)).2
  have hSupport' : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0 := by
    simpa only [d, Q, show r/L = δ / (2*L*H) by dsimp [r]; ring,
      show R/L = 2*(1+M)*H/L from rfl, H] using hSupport
  have hD : ‖d‖ ≤ 36 * C^2 * H^8 * |τ| * L * N^3 := by
    have hNorm' : ‖d‖ ≤ 6 * J * ‖shift q‖ * ‖shift D‖ := by
      simpa only [d, Q, J, H, abs_one, mul_one] using hNorm
    calc
      _ ≤ 6 * J * ‖shift q‖ * ‖shift D‖ := hNorm'
      _ ≤ 6 * J * (L*N) * (6 * J * |τ| * (L*N)^2) := by
        gcongr
        exact hSize.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hNg 2) (by positivity))
      _ = _ := by dsimp only [J]; field_simp [hL.ne']; ring
  let k := W m * V * ‖d‖
  let a₀ := (-τ)*b^3
  have ha₀ : |a₀| = |τ| * (|b| * b^2) := by
    rw [show a₀ = (-τ) * (b * b^2) by dsimp only [a₀]; ring,
      abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg b)]
  let K := 36 * W m * C^2 * V * H^8 * |τ|^2 * N^3
  let G := |b| * (L*b^2) * K
  have hG : |a₀| * k ≤ G := by
    rw [ha₀]
    calc
      _ ≤ (|τ| * (|b| * b^2)) * (W m * V * (36 * C^2 * H^8 * |τ| * L * N^3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (mul_nonneg (hW m).le hV))
          (by positivity)
      _ = _ := by dsimp only [G, K]; ring
  obtain ⟨p, hp, hpn⟩ := hDispl B hL hr hR d hSupport' m a₀ hvu
  refine ⟨p, hp, ?_⟩
  change ‖p‖ ≤ G * Real.exp G * ‖u‖
  have hExp := Real.exp_le_exp.mpr hG
  change ‖p‖ ≤ |a₀| * Real.exp (k * |a₀|) * k * ‖u‖ at hpn
  refine hpn.trans ?_
  rw [show |a₀| * Real.exp (k * |a₀|) * k = (|a₀| * k) * Real.exp (|a₀| * k) by
    rw [mul_comm k |a₀|]; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hG hExp (Real.exp_nonneg _) (show 0 ≤ G from (by dsimp only [G, K]; positivity [hW m])))
    (norm_nonneg _)

end QG.Scalar.Fields
