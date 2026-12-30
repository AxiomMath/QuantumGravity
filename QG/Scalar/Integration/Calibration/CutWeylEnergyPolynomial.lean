import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-! Polynomial composition in the exact normal form of the physical cut Weyl. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants}

/-- The ordinary label left after extracting the centered quadratic Wick action
from the cut Weyl. Its coherent drift is the one used by `action_split`. -/
def cutWeylOrdinaryLabel (E : Shear c) (g : Amp) : Amp :=
  g + configuration ((E.form (shift g)).drift (-1 / c.hbar))

private theorem cutWeyl_split_norm (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    {g : Amp} (hg : Amplitude g) (v : H.E) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ E.W S B g v =
      γ • S.displacement (cutWeylOrdinaryLabel E g)
        ((E.form (shift g)).quadraticPart.action S B (-1 / c.hbar) v) := by
  let P := E.form (shift g)
  let τ : ℝ := -1 / c.hbar
  let a := configuration (P.drift τ)
  refine ⟨wave τ P.r * ordinaryPhase g a, ?_, ?_⟩
  · simp [waveNorm, ordinaryPhase, Complex.norm_exp, Complex.mul_re]
  · rw [E.W_apply, Shear.twist, P.action_split S B, map_smul]
    change wave τ P.r • S.displacement g (S.displacement a (P.quadraticPart.action S B τ v)) = _
    rw [S.displacement_mul hg (config_valid _), smul_smul]
    rfl

/-- At any fixed integer order, a polynomial weighted bound on the ordinary
label and a polynomial bound on the actual quadratic Wick action yield a
polynomial bound for the physical cut Weyl on every vector on that graph. -/
theorem cutWeyl_powerPolynomial_of_quadratic (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    (m : ℕ) :
    ∃ D > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight (m + 2)) (cutWeylOrdinaryLabel E g)) →
      ∀ {R L K : ℝ}, 1 ≤ R → 0 ≤ L → 0 ≤ K → ∀ (e q : ℕ),
      normAmp (weightAmp (labelWeight (m + 2)) (cutWeylOrdinaryLabel E g)) ≤ L * R ^ e →
      (∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
        (S.fock c.hbar).energy.graphBound m
          ((E.form (shift g)).quadraticPart.action S B (-1 / c.hbar) v) (K * R ^ q * ‖w‖)) →
      ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
        (S.fock c.hbar).energy.graphBound m (E.W S B g v)
          (((1 + D * L + c.hbar * L ^ 2) ^ m * K) * R ^ (2 * e * m + q) * ‖w‖) := by
  obtain ⟨D, hD, hOrdinary⟩ := ordinaryDisplacement_powerPolynomial c.quantum S m
  refine ⟨D, hD, ?_⟩
  intro g hg hWeight R L K hR hL hK e q hSize hQuad v w hv
  let A := (S.fock c.hbar).energy
  let N := normAmp (weightAmp (labelWeight (m + 2)) (cutWeylOrdinaryLabel E g))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨u, hu, huNorm⟩ := hQuad hv
  obtain ⟨z, hz, hzNorm⟩ := hOrdinary (amplitude_add hg (config_valid _)) hWeight hu
  obtain ⟨γ, hγ, hW⟩ := cutWeyl_split_norm E S B hg v
  rw [hW]
  refine ⟨γ • z, graphMem.mpr ((A.power m).graph.smul_mem γ (graphMem.mp hz)), ?_⟩
  rw [norm_smul, hγ, one_mul]
  have hQuantum := c.quantum
  have hSq : 1 ≤ R ^ (2 * e) := one_le_pow₀ hR
  have hGrow : R ^ e ≤ R ^ (2 * e) := pow_le_pow_right₀ hR (by omega)
  have hPoly : 1 + D * N + c.hbar * N ^ 2 ≤ (1 + D * L + c.hbar * L ^ 2) * R ^ (2 * e) := by
    calc
      _ ≤ 1 + D * (L * R ^ e) + c.hbar * (L * R ^ e) ^ 2 := by gcongr
      _ ≤ R ^ (2 * e) + D * (L * R ^ (2 * e)) + c.hbar * (L ^ 2 * R ^ (2 * e)) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]
        gcongr
      _ = _ := by ring
  calc
    ‖z‖ ≤ (1 + D * N + c.hbar * N ^ 2) ^ m * ‖u‖ := hzNorm
    _ ≤ ((1 + D * L + c.hbar * L ^ 2) * R ^ (2 * e)) ^ m * (K * R ^ q * ‖w‖) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring

end QG.Scalar.Integration
