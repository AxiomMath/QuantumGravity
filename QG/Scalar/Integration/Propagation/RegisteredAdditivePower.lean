import QG.Scalar.Fields.Transfers.MovingAdditiveWeights
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale
import QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

/-! Powers of the normalized additive observable on the physically displaced column. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Recognition Removal QG.Spectral QG.Scalar.Fields

open private weightAmp_budget labelWeight_nonneg frequency_labelWeight_le
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
open private movingCorePower_zero bound_power graph_power from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale
open private moving_additive_normalized_action from QG.Scalar.Fields.Transfers.MovingAdditiveCenter

set_option autoImplicit false

variable {H : Hilbert} {c : Constants}

private theorem additive_weight_budget {w : Space3 → ℝ} (hw : Measurable w) {κ : ℝ}
    (hκ : 0 ≤ κ) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {f : Amp} (hf : Amplitude f) {j m : ℕ} (hjm : j + 1 ≤ m)
    (hfm : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp w (weightAmp (labelWeight j) f)) ∧
      normAmp (weightAmp w (weightAmp (labelWeight j) f)) ≤
        (κ * c.hbar) * normAmp (weightAmp (labelWeight m) f) := by
  have hEq : weightAmp w (weightAmp (labelWeight j) f) =
      weightAmp (fun k => w k * labelWeight j k) f := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rw [hEq]
  apply weightAmp_budget hf (hw.mul (LabelBounds.measurable_labelWeight j)) hfm
    (mul_nonneg hκ c.quantum.le)
  intro k
  change |w k * labelWeight j k| ≤ (κ * c.hbar) * |labelWeight m k|
  rw [abs_mul, abs_of_nonneg (labelWeight_nonneg j k), abs_of_nonneg (labelWeight_nonneg m k)]
  calc
    _ ≤ κ * ((c.hbar * ‖k‖) * labelWeight j k) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hW k) (labelWeight_nonneg j k)
    _ ≤ κ * (c.hbar * labelWeight m k) :=
      mul_le_mul_of_nonneg_left (frequency_labelWeight_le c.quantum.le hjm k) hκ
    _ = _ := (mul_assoc _ _ _).symm

private theorem additive_linear_budget {w : Space3 → ℝ} (hw : Measurable w) {κ : ℝ}
    (hκ : 0 ≤ κ) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {f : Amp} (hf : Amplitude f) {j m : ℕ} (hjm : j + 1 ≤ m)
    (hfm : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight j) (Complex.I • weightAmp w f)) ∧
      normAmp (weightAmp (labelWeight j) (Complex.I • weightAmp w f)) ≤
        (κ * c.hbar) * normAmp (weightAmp (labelWeight m) f) := by
  obtain ⟨hg, hN⟩ := additive_weight_budget hw hκ hW hf hjm hfm
  have hEq : weightAmp (labelWeight j) (Complex.I • weightAmp w f) =
      Complex.I • weightAmp w (weightAmp (labelWeight j) f) := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq]
  have hi := amplitude_smul Complex.I hg
  refine ⟨hi, ?_⟩
  rw [← ampLp_norm hi, ampLp_smul _ hg, norm_smul, Complex.norm_I, one_mul, ampLp_norm hg]
  exact hN

private theorem additive_stone_budget (S : Sectors H) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space3 → ℝ}, Measurable w →
      (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      let u := Complex.I • weightAmp w f
      let E := (S.fock c.hbar).energy
      ∃ (X : Spectrum H) (B : Module.End ℂ (movingEnergyCore E)),
        Stone X (fun t => S.displacement (t • u)) ∧
        (∀ v, Graph X.operator v.1 (B v).1) ∧
        ∀ m < n, movingCoreBound B m (m+1) (C * normAmp (weightAmp (labelWeight (n+1)) f)) := by
  choose C hC hReal using fun m => ordinary_linear_energy_graph S c.quantum m
  let K := ∑ m ∈ Finset.range n, C m
  have hK : 0 ≤ K := Finset.sum_nonneg fun m _ => (hC m).le
  refine ⟨K * (κ * c.hbar), mul_nonneg hK (mul_nonneg hκ c.quantum.le), ?_⟩
  intro w hw hW f hf hfW u E
  have hfw := (moving_amplitude_energy_domination hw hκ hW hf
    (selectedReceiver_freeLabel hf (hfW 1))).1
  have hu : Amplitude u := amplitude_smul _ hfw
  have huW (m : ℕ) : Amplitude (weightAmp (labelWeight (m+1)) u) :=
    (additive_linear_budget hw hκ hW hf (Nat.le_refl ((m+1)+1)) (hfW ((m+1)+1))).1
  obtain ⟨X, B, _, hX, hB, _, _⟩ := movingCore_ordinaryStone S c.quantum hu huW
  refine ⟨X, B, hX, hB, ?_⟩
  intro m hm v
  obtain ⟨P, Y, _, _, hY, _, hP, hComm, _⟩ := hReal m hu (huW m) hX
  let z := movingCorePower E (m+1) v
  have hE := (S.energyScale c.quantum).nonnegative
  have hv : v.1 = graphInverse E 1 (graphInverse E m z) := by
    rw [← graphInverse_add hE, Nat.add_comm 1 m]
    exact (graphInverse_iff hE (m+1) _ _).mp (movingCorePower_graph E (m+1) v)
  have hv' : (B v).1 = P (graphInverse E m z) :=
    graphUnique (hB v) (hv ▸ hP (graphInverse E m z))
  have hGraph : Graph (E.power m) (B v).1 (Y z) := by
    rw [hv']
    exact (graphInverse_iff hE m _ _).mpr (hComm z)
  rw [graphUnique (movingCorePower_graph E m (B v)) hGraph]
  have hLabel := (additive_linear_budget hw hκ hW hf
    (by omega : (m+1)+1 ≤ n+1) (hfW (n+1))).2
  have hCK : C m ≤ K := Finset.single_le_sum (f := C) (fun i _ => (hC i).le)
    (Finset.mem_range.mpr hm)
  have hYN : ‖Y‖ ≤ (K * (κ * c.hbar)) * normAmp (weightAmp (labelWeight (n+1)) f) := by
    calc
      _ ≤ C m * normAmp (weightAmp (labelWeight (m+1)) u) := hY
      _ ≤ C m * ((κ * c.hbar) * normAmp (weightAmp (labelWeight (n+1)) f)) :=
        mul_le_mul_of_nonneg_left hLabel (hC m).le
      _ ≤ K * ((κ * c.hbar) * normAmp (weightAmp (labelWeight (n+1)) f)) :=
        mul_le_mul_of_nonneg_right hCK (mul_nonneg (mul_nonneg hκ c.quantum.le) (Real.sqrt_nonneg _))
      _ = _ := (mul_assoc _ _ _).symm
  exact (Y.le_opNorm z).trans (mul_le_mul_of_nonneg_right hYN (norm_nonneg z))

/-- The exact centered additive power on the displaced column has a uniform
order-`n` graph bound from the undilated input. -/
theorem additive_power {c : Constants} {H : Hilbert} (S : Sectors H) {κ : ℝ} (hκ : 0 ≤ κ)
    (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space3 → ℝ} (hw : Measurable w),
      (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, v ∈ movingEnergyCore (S.fock c.hbar).energy →
      Graph ((S.fock c.hbar).energy.power n) v z →
      let a := (pairAmp f (weightAmp w f)).re
      let A := (Fields.sharpAdditiveObservable w hw).spectral S
      ∃ u, Graph (A.mult (fun t => ((t/L - L*a : ℝ) : ℂ)^n)) (S.displacement (L • f) v) u ∧
        ‖u‖ ≤ (κ + C * normAmp (weightAmp (labelWeight (n+1)) f))^n * ‖z‖ := by
  obtain ⟨C, hC, hStone⟩ := additive_stone_budget (c := c) S hκ n
  refine ⟨C, hC, ?_⟩
  intro w hw hW L hL f hf hfW v z hv hz a A
  let E := (S.fock c.hbar).energy
  let e : ℝ := L⁻¹
  let D := S.displacement (L • f)
  let d (t : ℝ) := ((t / L - L * a : ℝ) : ℂ)
  let V : movingEnergyCore E := ⟨v, hv⟩
  let M := normAmp (weightAmp (labelWeight (n+1)) f)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have he : 0 < e := inv_pos.mpr hLpos
  have he₁ : e ≤ 1 := inv_le_one_of_one_le₀ hL
  have hLe : L * e = 1 := mul_inv_cancel₀ hLpos.ne'
  have hLe₂ : L * e^2 = e := by rw [pow_two, ← mul_assoc, hLe, one_mul]
  have hd : Measurable d := ((measurable_id.div_const L).sub_const _).complex_ofReal
  have hf₀ := (moving_amplitude_energy_domination hw hκ hW hf
    (selectedReceiver_freeLabel hf (hfW 1))).1
  have hf₁ := (additive_weight_budget hw hκ hW hf (show 1+1 ≤ 2 by decide) (hfW 2)).1
  obtain ⟨G, hG, hGcost⟩ := movingCore_additive S c.quantum hw hκ hW
  obtain ⟨X, B, hX, hB, hBcost⟩ := hStone hw hW hf hfW
  let K := (e : ℂ) • G + B
  have hSymbol : (fun t : ℝ => ((L * (e^2 * t) - L * a : ℝ) : ℂ)) = d := by
    funext t
    change (↑(L * (e^2 * t) - L * a) : ℂ) = ↑(t / L - L * a)
    rw [← mul_assoc, hLe₂, div_eq_inv_mul]
  have hOne (x : movingEnergyCore E) : Graph (A.mult d) (D x.1) (D (K x).1) := by
    have h := moving_additive_normalized_action S c.quantum hw hf (hfW 1) hf₀ hf₁
      (β := L) hX he (by exact_mod_cast movingCorePower_graph E 1 x) (hG x) (hB x)
    change Graph (A.mult (fun t => ((L * (e^2 * t) - L * a : ℝ) : ℂ)))
      (S.displacement (e⁻¹ • f) x.1) (S.displacement (e⁻¹ • f)
        (L • (e^2 • (G x).1 + e • (B x).1))) at h
    have hImage : L • (e^2 • (G x).1 + e • (B x).1) = (K x).1 := by
      change _ = (e : ℂ) • (G x).1 + (B x).1
      rw [smul_add, smul_smul, smul_smul, hLe₂, hLe, one_smul, Complex.coe_smul]
    have hInv : e⁻¹ = L := inv_inv L
    rwa [hInv, hSymbol, hImage] at h
  have hStep (m : ℕ) (hm : m < n) : movingCoreBound K m (m+1) (κ + C * M) := by
    have h := movingCoreBound_add (movingCoreBound_smul (e : ℂ) (hGcost m)) (hBcost m hm)
    rw [Complex.norm_real, Real.norm_of_nonneg he.le] at h
    exact movingCoreBound_mono (add_le_add (mul_le_of_le_one_left hκ he₁) le_rfl) h
  have hN := bound_power K (add_nonneg hκ (mul_nonneg hC (Real.sqrt_nonneg _))) hStep V
  rw [movingCorePower_zero, graphUnique (movingCorePower_graph E n V) hz] at hN
  refine ⟨D ((K^n) V).1, graph_power K D hd hOne n V, ?_⟩
  rw [D.norm_map]
  exact hN

end QG.Scalar.Integration.RegisteredQuiet
