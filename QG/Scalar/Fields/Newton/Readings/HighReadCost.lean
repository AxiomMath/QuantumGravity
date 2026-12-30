import QG.Scalar.Fields.Newton.Readings.HighReadPrice
import QG.Scalar.Fields.Newton.Readings.HighReadCentre
import QG.Scalar.Fields.Newton.Readings.HighReadQuadratic
import QG.Scalar.Fields.Newton.Readings.HighReadTail
import QG.Scalar.Fields.Newton.Readings.HighReadTaylor

/-! A uniform scalar, jet, and remainder price for the physical reading on a curve. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable (c : Constants)

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

section Cost

variable {d : ℕ} (g : (Fin d → ℝ) → ℝ) (L r : ℝ)
variable (w : Fin d → Space3 → ℝ) (f : Amp)
variable (A U : Fin d → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))

set_option quotPrecheck false in
local notation "x" => (fun j => newtonReading f L r (w j))
set_option quotPrecheck false in
local notation "u" => (fun j => Complex.I • weightAmp (newtonPulledWeight L r (w j)) f)
set_option quotPrecheck false in
local notation "F" => newtonReadLayer g x U 1
set_option quotPrecheck false in
local notation "Q" => (newtonReadLayer g x A 1 + newtonReadLayer g x U 2)
set_option quotPrecheck false in
local notation "T" => (fun j => ((L⁻¹ : ℝ) : ℂ) • U j + ((L⁻¹ : ℝ) : ℂ)^2 • A j)
set_option quotPrecheck false in
local notation "V" => (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)

/-- The fixed-order reading estimates used for the physical polynomial.
The same price works in both testing spectra and in the measured norm
remainder with endpoint reading bound `B`. -/
structure HighReadCost (p : ℕ) (B C : ℝ) : Prop where
  scalar : |g x| ≤ C
  line : NewtonJetLine completedSectors f (fun a => g (fun j => newtonReading a L r (w j)))
    (newtonReadDirection g x u) F C
  label : normAmp (weightAmp (labelWeight p) (newtonReadDirection g x u)) ≤ C
  symmetric : LinearMap.IsSymmetric Q
  form : ∀ G : Spectrum completedHilbert, G = Jc ∨ G = Ec → BroadImaginary Jc G p Q C
  order : ∀ (G : Spectrum completedHilbert) (R : ℝ),
    (G = Ec ∧ 1 ≤ R) ∨ (G = Jc ∧ R = 1) → L⁻¹ * Real.sqrt R ≤ 1 →
    ∀ m ≤ p,
      (∀ (v : movingEnergyCore Jc) {D : ℝ}, HighBall G (m+1) R D v.val →
        HighBall G m R (C * Real.sqrt R * D) (F v).val) ∧
      (∀ (v : movingEnergyCore Jc) {D : ℝ}, HighBall G (m+2) R D v.val →
        HighBall G m R (C * R * D) (Q v).val) ∧
      ∀ N, 3 ≤ N → N ≤ p →
        ∀ (v : movingEnergyCore Jc) {D : ℝ}, HighBall G (m+N) R D v.val →
          HighBall G m R (C * (L⁻¹ * Real.sqrt R)^3 * D)
            ((newtonReadPolynomial g x T N - newtonReadJet g x L⁻¹ U A) v).val
  remainder : ∀ N, 3 ≤ N → N ≤ p → ∀ {R : ℝ}, 1 ≤ R → L⁻¹ * Real.sqrt R ≤ 1 →
    ∀ (Y : Op completedHilbert),
      (∀ n k, |g (newtonReadings r w (n := n) k)| ≤ B) →
      ∀ (v : movingEnergyCore Jc) {D : ℝ}, HighBall Ec (N+1) R D v.val →
        (∀ n, ∀ᵐ k ∂volume,
          completedSectors.wave n (Y (V v.val)) k =
            (g (newtonReadings r w k) : ℂ) • completedSectors.wave n (V v.val) k) →
        ‖Y (V v.val) - V (newtonReadPolynomial g x T N v).val‖ ≤
          C * (L⁻¹ * Real.sqrt R)^(N+1) * D

end Cost

/-- The price depends on the fixed order and input bounds. It is chosen
before the scales, weights, amplitudes, and operators of the curve. -/
theorem high_read_cost (p : ℕ) {d : ℕ} [Nonempty (Fin d)]
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {K Hf r₀ B : ℝ}
    (hK : 0 ≤ K) (hHf : 0 ≤ Hf) (hr₀ : 0 ≤ r₀) (hB : 0 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ {L r κ : ℝ}, 1 ≤ L → 0 < r → 0 ≤ κ → L/r*κ ≤ K →
      ∀ {w : Fin d → Space3 → ℝ}, (∀ j, Measurable (w j)) →
      (∀ j k, |w j k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {hw' : ∀ j, Measurable (newtonPulledWeight L r (w j))}
        {I : Set ℝ} {f : ℝ → Amp} {A : Fin d → EndJ} {U : Fin d → ℝ → EndJ},
        HighReadCurve c L r w hw' I f K A U →
        ∀ {s : ℝ}, s ∈ I → Amplitude (f s) →
        (∀ q, Amplitude (weightAmp (labelWeight q) (f s))) →
        normAmp (weightAmp (labelWeight (2*p+324)) (f s)) ≤ Hf →
        ‖fun j => newtonReading (f s) L r (w j)‖ ≤ r₀ →
        HighReadCost c g L r w (f s) A (fun j => U j s) p B C := by
  let b := 2*p+322
  obtain ⟨P, hP, hPrice⟩ := high_read_price c b hK hHf
  obtain ⟨M, hM, hTaylor⟩ := newton_read_taylor hg (max 2 p) hr₀ hB
  obtain ⟨KQ, hKQ, hQuadratic⟩ := high_read_quadratic c p
  let Gtest (joint : Bool) : Spectrum completedHilbert := if joint then Jc else Ec
  choose Tail hTailCost hTail using fun (joint : Bool) (N : ℕ) =>
    high_read_tail (J := Jc) (G := Gtest joint) (d := d) (N := max 2 N) (le_max_left _ _) hP hM
  choose Rem hRemCost hRem using fun N : ℕ =>
    high_read_remainder (J := Jc) (G := Ec) hg N hr₀ hB
  let C₁ := (d : ℝ) * M * P
  let C₂ := (d : ℝ)^2 * M * P^2
  let Cq := (d : ℝ)^2 * M * KQ * P^2
  let Cr (N : ℕ) := Rem N * d * (2*P)^(N+1)
  let tailSum := ∑ j : Bool, ∑ N ∈ Finset.range (p+1), Tail j N
  let remSum := ∑ N ∈ Finset.range (p+1), Cr N
  have hP₀ := zero_le_one.trans hP
  have hM₀ := zero_le_one.trans hM
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
  have hCr (N : ℕ) : 0 ≤ Cr N := by
    have := zero_le_one.trans (hRemCost N)
    dsimp only [Cr]
    positivity
  have hTailSum : 0 ≤ tailSum := Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun N _ => hTailCost j N))
  have hRemSum : 0 ≤ remSum := Finset.sum_nonneg (fun N _ => hCr N)
  let C := M + C₁ + C₂ + Cq + tailSum + remSum
  have hCM : M ≤ C := by dsimp only [C]; linarith
  have hCFirst : C₁ ≤ C := by dsimp only [C]; linarith
  have hCSecond : C₁ + C₂ ≤ C := by dsimp only [C]; linarith
  have hCForm : Cq ≤ C := by dsimp only [C]; linarith
  have hCTail (j : Bool) (N : ℕ) (hN : N ≤ p) : Tail j N ≤ C := calc
    _ ≤ ∑ i ∈ Finset.range (p+1), Tail j i :=
      Finset.single_le_sum (fun i _ => hTailCost j i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
    _ ≤ tailSum := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (fun n _ => hTailCost i n)) (Finset.mem_univ j)
    _ ≤ C := by dsimp only [C]; linarith
  have hCRem (N : ℕ) (hN : N ≤ p) : Cr N ≤ C := calc
    _ ≤ remSum := Finset.single_le_sum (fun i _ => hCr i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
    _ ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hM.trans hCM, ?_⟩
  intro L r κ hL hr hκ hScale w hw hW hw' I f A U hCurve s hs hf hfW hfN hx
  let x (j : Fin d) := newtonReading (f s) L r (w j)
  let u (j : Fin d) := Complex.I • weightAmp (newtonPulledWeight L r (w j)) (f s)
  let B' (j : Fin d) := U j s
  let e := L⁻¹
  let T (j : Fin d) := (e : ℂ) • B' j + (e : ℂ)^2 • A j
  let V := (completedSectors.displacement (L • f s)).trans (completedSectors.scaling L)
  have hL₀ := zero_lt_one.trans_le hL
  have he : 0 ≤ e := inv_nonneg.mpr hL₀.le
  have heNorm : ‖(e : ℂ)‖ = e := (Complex.norm_real e).trans (Real.norm_of_nonneg he)
  obtain ⟨hLabel, hBall⟩ := hPrice hL₀ hr hScale hw hW hCurve hs hf hfW hfN
  have hLine (j : Fin d) : BroadLine c (u j) (B' j) := hCurve.line j s hs
  have hJet := (hTaylor x hx).1
  have h₁ := hJet 1 (by omega)
  have h₂ := hJet 2 (by omega)
  obtain ⟨hSym, hForm⟩ := hQuadratic g x hg hP₀ hM₀ h₂ u A B' hLine
    (fun j => hLabel j (p+1) (by dsimp only [b]; omega))
    hCurve.additiveSymmetric (fun j G hG => hCurve.additiveForm j G hG p)
  have hScalar : |g x| ≤ C :=
    by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hJet 0 (by omega)).trans hCM
  have hCentre := high_read_centre c g hg hL₀ hr hκ w hw hW hf (hfW 1) B'
    hP₀ hM₀ hLine h₁ (fun j => hLabel j 321 (by dsimp only [b]; omega))
  have hDirection := high_read_centre_weighted c g x u B' hLine p hP₀ hM₀ h₁
    (fun j => hLabel j p (by dsimp only [b]; omega))
  refine ⟨hScalar, hCentre.mono hCFirst, hDirection.2.trans hCFirst, hSym,
    fun G hG => (hForm G hG).mono hCForm, ?_, ?_⟩
  · intro G R hG hq m hm
    let ρ := Real.sqrt R
    have hR : 1 ≤ R := hG.elim And.right (fun h => h.2 ▸ le_rfl)
    have hR₀ := zero_le_one.trans hR
    have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
    have hBball (j : Fin d) (i : ℕ) (hi : i < b) {D : ℝ} (v : movingEnergyCore Jc)
        (hv : HighBall G (i+1) R D v.val) : HighBall G i R (P * ρ * D) (B' j v).val :=
      (hBall j i hi G R hG v hv).1
    have hAball (j : Fin d) (i : ℕ) (hi : i < b) {D : ℝ} (v : movingEnergyCore Jc)
        (hv : HighBall G (i+1) R D v.val) : HighBall G i R (P * ρ^2 * D) (A j v).val :=
      (hBall j i hi G R hG v hv).2
    have hLayer (W : Fin d → EndJ) {σ : ℝ} (hσ : 0 ≤ σ)
        (hWball : ∀ j i, i < b → ∀ {D : ℝ} (v : movingEnergyCore Jc),
          HighBall G (i+1) R D v.val → HighBall G i R (P * σ * D) (W j v).val)
        (i : ℕ) (hi : m+i ≤ b) (hJi : ‖iteratedFDeriv ℝ i g x‖ ≤ M)
        (v : movingEnergyCore Jc) {D : ℝ} (hv : HighBall G (m+i) R D v.val) :
        HighBall G m R (((d : ℝ)^i * M * P^i) * σ^i * D) (newtonReadLayer g x W i v).val := by
      have hD := (norm_nonneg _).trans hv.norm
      refine (high_read_layer W hR (mul_nonneg hP₀ hσ) hWball g x hi v hv).mono hR₀ ?_
      calc
        _ ≤ (d : ℝ)^i * (M * ((P*σ)^i*D)) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro v D hv
      have h := hLayer B' hρ hBball 1 (by dsimp only [b]; omega) h₁ v hv
      have hD := (norm_nonneg _).trans hv.norm
      exact h.mono hR₀ (by simpa only [pow_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCFirst hρ) hD)
    · intro v D hv
      have hAdd := hLayer A (sq_nonneg ρ) hAball 1 (by dsimp only [b]; omega) h₁ v
        (hv.lower (by omega : m+1 ≤ m+2))
      have hHess := hLayer B' hρ hBball 2 (by dsimp only [b]; omega) h₂ v hv
      have hD := (norm_nonneg _).trans hv.norm
      rw [LinearMap.add_apply, Submodule.coe_add]
      refine (hAdd.add hHess).mono hR₀ ?_
      simp only [pow_one, ρ, Real.sq_sqrt hR₀]
      change C₁ * R * D + C₂ * R * D ≤ C * R * D
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCSecond hR₀) hD
    · intro N hN hNp v D hv
      have hD := (norm_nonneg _).trans hv.norm
      have hSelect : ∃ j, G = Gtest j := by
        rcases hG with h | h
        · exact ⟨false, h.1⟩
        · exact ⟨true, h.1⟩
      obtain ⟨j, rfl⟩ := hSelect
      have hTailN := hTail j N
      rw [max_eq_right (by omega : 2 ≤ N)] at hTailN
      have h := hTailN g x (fun i hi => hJet i (hi.trans (hNp.trans (le_max_right _ _))))
        B' A m hR hρ he hq (fun j i hi => hBball j i (by dsimp only [b]; omega))
        (fun j i hi => hAball j i (by dsimp only [b]; omega)) v hv
      exact h.mono hR₀ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hCTail j N hNp) (pow_nonneg (mul_nonneg he hρ) _)) hD)
  · intro N _ hNp R hR hq Y hBound v D hv hY
    let ρ := Real.sqrt R
    let q := e*ρ
    have hR₀ := zero_le_one.trans hR
    have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
    have hq₀ : 0 ≤ q := mul_nonneg he hρ
    have hScaled (j : Fin d) (i : ℕ) (hi : i < N+1) {D' : ℝ} (z : movingEnergyCore Jc)
        (hz : HighBall Ec (i+1) R D' z.val) :
        HighBall Ec i R ((2*P*q)*D') (T j z).val := by
      have hD' := (norm_nonneg _).trans hz.norm
      obtain ⟨hU, hA⟩ := hBall j i (by dsimp only [b]; omega) Ec R (Or.inl ⟨rfl, hR⟩) z hz
      have h := (hU.smul (e : ℂ)).add (hA.smul ((e : ℂ)^2))
      rw [norm_pow, heNorm] at h
      have hq₂ : q^2 ≤ q := by
        simpa only [pow_one] using pow_le_pow_of_le_one hq₀ hq (by decide : 1 ≤ 2)
      have hCoeff : e * (P*ρ*D') + e^2 * (P*ρ^2*D') ≤ (2*P*q)*D' := calc
        _ = (P*q + P*q^2)*D' := by dsimp only [q]; ring
        _ ≤ (P*q + P*q)*D' := mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq₂ hP₀)) hD'
        _ = _ := by ring
      simpa only [T, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul]
        using h.mono hR₀ hCoeff
    have h := (hRem N x hx).2 completedSectors V Y (fun n k => newtonReadings r w (n := n) k)
      T hR (by positivity : 0 ≤ 2*P*q) hScaled (hCurve.wave s hs) hBound v hv hY
    have hD := (norm_nonneg _).trans hv.norm
    refine h.trans ?_
    rw [mul_pow (2*P)]
    calc
      _ = Cr N * q^(N+1) * D := by dsimp only [Cr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCRem N hNp) (pow_nonneg hq₀ _)) hD

end QG.Scalar.Fields
