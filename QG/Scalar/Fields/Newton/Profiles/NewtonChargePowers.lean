import QG.Scalar.Fields.Newton.Profiles.NewtonChargeColumns
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

/-! Exact ordered powers of the centered Newton charge on displaced Fock columns. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private graph_power from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The centered physical charge has all its powers on the displaced and
dilated smooth energy domain. Each factor costs two energy orders and gains
one inverse power of the dilation scale. -/
theorem newton_charge_powers {H : Hilbert} (S : Sectors H) (c : Constants) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ B t : ℝ, ∀ {f : Amp},
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      let E := (S.fock c.hbar).energy
      let a := (pairAmp f (weightAmp (newtonChargeWeight c L B t) f)).re
      let U := (S.displacement (L • f)).trans (S.scaling L)
      let d (q : ℝ) := ((q - a : ℝ) : ℂ)
      ∃ (A : Module.End ℂ (movingEnergyCore E)) (X : Spectrum H)
          (R : Module.End ℂ (movingEnergyCore E)),
        Stone X (fun s => S.displacement (s • (Complex.I • weightAmp (newtonChargeWeight c L B t) f))) ∧
        (∀ v, Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) v.1 (A v).1) ∧
        (∀ v, Graph X.operator v.1 (R v).1) ∧
        (∀ m ≤ N, movingCoreBound A m (m+2) C ∧
          movingCoreBound R m (m+2) (C * normAmp (weightAmp (labelWeight (N+3)) f))) ∧
        let K := ((L⁻¹ : ℝ) : ℂ) • R + ((L⁻¹ : ℝ) : ℂ)^2 • A
        (∀ (n : ℕ) (v : movingEnergyCore E),
          Graph (((newtonColourCharge c B t).spectral S).mult (d^n)) (U v.1) (U ((K^n) v).1)) ∧
        ∀ m n, m+2*n ≤ N →
          movingCoreBound (K^n) m (m+2*n)
            ((C * (1 + normAmp (weightAmp (labelWeight (N+3)) f)) / L)^n) := by
  obtain ⟨C, hC₁, hColumns⟩ := newton_charge_columns S c N
  have hC := zero_le_one.trans hC₁
  refine ⟨C, hC₁, ?_⟩
  intro L hL B t f hf hfW E a U d
  obtain ⟨A, X, R, hX, hA, hR, hCost⟩ := hColumns hL B t hf hfW
  let ε : ℝ := L⁻¹
  let K := (ε : ℂ) • R + (ε : ℂ)^2 • A
  let M := normAmp (weightAmp (labelWeight (N+3)) f)
  let price := C * (1 + M) / L
  have hL₀ := zero_lt_one.trans_le hL
  have hε : 0 ≤ ε := inv_nonneg.mpr hL₀.le
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ hL
  have hε₂ : ε^2 ≤ ε := by
    rw [pow_two]
    exact mul_le_of_le_one_right hε hε₁
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hPrice : 0 ≤ price := div_nonneg (mul_nonneg hC (by linarith)) hL₀.le
  have hd : Measurable d := (measurable_id.sub_const a).complex_ofReal
  have hOne (v : movingEnergyCore E) :
      Graph (((newtonColourCharge c B t).spectral S).mult d) (U v.1) (U (K v).1) := by
    have hOutput : (K v).1 = ε^2 • (A v).1 + ε • (R v).1 := by
      change (ε : ℂ) • (R v).1 + (ε : ℂ)^2 • (A v).1 = _
      rw [← Complex.ofReal_pow, Complex.coe_smul, Complex.coe_smul, add_comm]
    rw [hOutput]
    exact newton_charge_centered_graph S c hL₀ B t hf hfW hX
      (by simpa only [Nat.cast_one] using movingCorePower_graph E 1 v) (hA v) (hR v)
  have hStep (m : ℕ) (hm : m ≤ N) : movingCoreBound K m (m+2) price := by
    have h := movingCoreBound_add (movingCoreBound_smul (ε : ℂ) (hCost m hm).2)
      (movingCoreBound_smul ((ε : ℂ)^2) (hCost m hm).1)
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε] at h
    refine movingCoreBound_mono ?_ h
    calc
      _ ≤ ε * (C * M) + ε * C := add_le_add le_rfl (mul_le_mul_of_nonneg_right hε₂ hC)
      _ = price := by dsimp only [price, ε]; rw [div_eq_inv_mul]; ring
  refine ⟨A, X, R, hX, hA, hR, hCost, graph_power K U hd hOne, ?_⟩
  intro m n
  change m+2*n ≤ N → movingCoreBound (K^n) m (m+2*n) (price^n)
  induction n generalizing m with
  | zero =>
    intro _
    simp [movingCoreBound]
  | succ n ih =>
    intro hmn
    have hm : m+2*n ≤ N := by omega
    rw [pow_succ, pow_succ, show m+2*(n+1) = (m+2*n)+2 by omega]
    exact movingCoreBound_mul (pow_nonneg hPrice _) (ih m hm) (hStep (m+2*n) hm)

end QG.Scalar.Fields
