import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Fields.Operators.Translate

/-! A displaced column tested against a low-energy vector in comoving coordinates. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert} {c : Constants}

/-- Move the ordinary quadrature from the displaced column to the test
vector. Both undifferentiated columns have norm at most one, so the
price uses the sum of their two incident half graphs. -/
theorem newton_escape_overlap (S : Sectors H) (g : Label) :
    ∃ C ≥ (0 : ℝ), ∀ {L b : ℝ}, 0 < L → ∀ {f : Amp}, Amplitude f →
      2 * (pairAmp f (amplitude c.hbar g)).im = b →
      ∀ {u v : H.E}, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ {M N : ℝ},
        (S.fock c.hbar).energy.graphBound (1/2) u M →
        (S.fock c.hbar).energy.graphBound (1/2) v N →
        L * |b| * ‖⟪u, S.displacement (L • f) v⟫_ℂ‖ ≤ C * (M + N) := by
  let a := amplitude c.hbar g
  have ha : Amplitude a := amplitude_valid c.quantum g
  have haw := weighted_amplitude_valid 0 c.quantum g
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S ha) (ordinary_continuous S ha)
  obtain ⟨C, hC, hPrice⟩ := response_ordinary_half_energy_lift (c := c) S 0
  let K := C * normAmp (weightAmp (labelWeight 0) a)
  have hK : 0 ≤ K := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hLine (u y : H.E) (hy : Graph ((S.fock c.hbar).energy.power (1/2)) u y) :
      Graph ((S.fock c.hbar).energy.power (0 + 1/2)) u y := by rwa [zero_add]
  have hCost {u : H.E} {M : ℝ} (hu : (S.fock c.hbar).energy.graphBound (1/2) u M) :
      ∃ r, Graph X.operator u r ∧ ‖r‖ ≤ K * M := by
    obtain ⟨y, hy, hyN⟩ := hu
    obtain ⟨r, hr, s, hs, hsN⟩ := hPrice 0 le_rfl (by norm_num) ha haw hX
      (hLine u y hy)
    rw [← (powerZero _ _ _).mp hs] at hsN
    exact ⟨r, hr, hsN.trans (mul_le_mul_of_nonneg_left hyN hK)⟩
  refine ⟨K, hK, ?_⟩
  intro L b hL f hf hb u v hu hv M N hM hN
  obtain ⟨r, hr, hrN⟩ := hCost hM
  obtain ⟨s, hs, hsN⟩ := hCost hN
  let D := S.displacement (L • f)
  have hScale : 2 * (pairAmp (L • f) a).im = L * b := by
    change 2 * (pairAmp ((L : ℂ) • f) a).im = _
    rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← hb]
    dsimp only [a]
    ring
  have hShift : Graph X.operator (D v) (D (s + (L * b) • v)) := by
    have hGraph := weyl_graph (W := S.displacement) S.displacement_mul S.displacement_zero
      hX ha (line_valid hf L) hs
    rw [hScale] at hGraph
    exact hGraph
  have hEq : ((L*b : ℝ) : ℂ) * ⟪u, D v⟫_ℂ = ⟪r, D v⟫_ℂ - ⟪u, D s⟫_ℂ := by
    rw [symmetricPair (realSymmetric X (f := id) measurable_id) hr hShift,
      map_add, ← Complex.coe_smul, map_smul, inner_add_right, inner_smul_right, add_sub_cancel_left]
  calc
    _ = ‖((L*b : ℝ) : ℂ) * ⟪u, D v⟫_ℂ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
    _ ≤ ‖r‖ * ‖D v‖ + ‖u‖ * ‖D s‖ := by
      rw [hEq]
      exact (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ K * M + K * N := by
      rw [D.norm_map, D.norm_map]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg r) hv).trans hrN)
        ((mul_le_of_le_one_left (norm_nonneg s) hu).trans hsN)
    _ = _ := (mul_add K M N).symm

end QG.Scalar.Laboratory
