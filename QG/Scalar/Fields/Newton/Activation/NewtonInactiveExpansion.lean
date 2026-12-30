import QG.Scalar.Fields.Newton.Activation.NewtonExteriorExpansion
import QG.Scalar.Fields.Newton.Activation.NewtonJetInactive
import QG.Scalar.Fields.Newton.Activation.NewtonInactiveValue

/-! The full physical row beyond the upper mass support, including
the inactive scalar and all of its first variations. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open QG.Scalar.Laboratory (newtonSignedValue)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A scalar replacement with identical centre and line derivatives
retains the full operator expansion. -/
theorem NewtonSignedJet.revalue {H : Hilbert} {S : Sectors H} {c : Constants}
    {L C : ℝ} {f : Amp} {T : Op H} {t u : Amp → ℝ}
    (h : NewtonSignedJet S c L f T t C) (heq : t f = u f)
    (hLine : ∀ g : Amp, Amplitude g → (∀ k, Amplitude (weightAmp (labelWeight k) g)) →
      ∀ v : ℝ, HasDerivAt (fun r : ℝ => t (f + r • g)) v 0 →
        HasDerivAt (fun r : ℝ => u (f + r • g)) v 0) :
    NewtonSignedJet S c L f T u C := by
  obtain ⟨D,U,Q,Z,bound,line,form⟩ := h
  rw [heq] at bound
  exact ⟨D,U,Q,Z,bound,⟨line.valid,line.weighted,line.price,line.stone,
    fun g hg hw => hLine g hg hw _ (line.deriv g hg hw)⟩,form⟩

private theorem inactive_product {H : Hilbert} {Y T : Op H}
    {L r B N R : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (hrL : r ≤ R*L)
    (hY : ‖Y‖ ≤ B) (hT : ‖T‖ ≤ N) :
    let Z := L⁻¹ • (r • (Y*T*Y))
    ‖Z‖ ≤ R*(B*N)*B ∧ ∀ u : H.E, ∀ s : ℝ,
      ‖Y u‖ ≤ (L^10)⁻¹ * s →
      ‖Z u‖ ≤ R*(B*N) * (L⁻¹ ^ 4 * s) := by
  intro Z
  have hL₀ := zero_lt_one.trans_le hL
  have hR : 0 ≤ R := (div_pos hr hL₀).le.trans ((div_le_iff₀ hL₀).mpr hrL)
  have hB := (norm_nonneg _).trans hY
  have hN := (norm_nonneg _).trans hT
  have hYT := (norm_mul_le Y T).trans (mul_le_mul hY hT (norm_nonneg _) hB)
  have hZ : Z = (r/L) • (Y*T*Y) := by
    rw [show Z = L⁻¹ • (r • (Y*T*Y)) from rfl, smul_smul, mul_comm, div_eq_mul_inv]
  rw [hZ]
  have hRatio : ‖r/L‖ ≤ R := by
    rw [Real.norm_of_nonneg (div_pos hr hL₀).le]
    exact (div_le_iff₀ hL₀).mpr hrL
  refine ⟨?_, ?_⟩
  · rw [norm_smul, mul_assoc R]
    exact mul_le_mul hRatio ((norm_mul_le _ _).trans
      (mul_le_mul hYT hY (norm_nonneg _) (by positivity))) (norm_nonneg _) hR
  intro u s hu
  have hs := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hu)
    (inv_pos.mpr (pow_pos hL₀ 10))
  have hPow : (L^10)⁻¹ ≤ L⁻¹ ^ 4 := by
    rw [inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hL (by decide))
  rw [smul_apply, norm_smul, mul_assoc R]
  exact mul_le_mul hRatio (((Y*T).le_opNorm (Y u)).trans
    (mul_le_mul hYT (hu.trans (mul_le_mul_of_nonneg_right hPow hs))
      (norm_nonneg _) (by positivity))) (norm_nonneg _) hR

/-- The inactive half of the near list requires no Wick-column test.
The bound is independent of the stage and both lower-edge polynomials. -/
theorem newton_inactive_expansion {c : Constants} {σ : Comparison completedHilbert}
    {M : UpperMesh} {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ}
    (d : Design c M) {A : CellRegion.Data (RadialRegistration.before c σ) d.windows a m}
    (P : EinsteinStages A (fun j => (b j : ℝ)) ℓ C₀)
    {lo R : ℝ} (hlo : 0 < lo) (hR : 0 < R) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      let e := normAmp (toEnergy c f)^2
      lo ≤ e → ∀ i : ℕ, scale i ≤ R * L → 2 * (c.mass*a) * scale i ≤ L*e →
      NewtonSignedJet completedSectors c L f (L⁻¹ • P.rows d i)
        (fun z => newtonSignedValue d P z L i) C := by
  let S := completedSectors
  let J := S.jointEnergy c.hbar 1
  let x := RadialRegistration.before c σ
  let B := 2 / a
  let N := c.mass/4800*a^3
  have ha := A.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hB : 0 ≤ B := by unfold B; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  refine ⟨max 1 (max (R*(B*N)*B) (0 + R*(B*N))), le_max_left _ _, ?_⟩
  filter_upwards [newton_jet_inactive c d A.profiles A.carrierStart ha hlo,
    eventually_ge_atTop (1:ℝ)] with L inactive hL
  intro f hf hw he h₁₇ e he₀ i hScale hFar
  have localZero := newton_inactive_value d P (zero_lt_one.trans_le hL) hf hw i hFar
  have hAt : newtonSignedValue d P f L i = 0 := by
    simpa only [zero_smul,add_zero] using (localZero f hf hw).self_of_nhds
  have zero : NewtonSignedJet S c L f 0 (fun z => newtonSignedValue d P z L i) 0 := by
    have hz : NewtonSignedJet S c L f 0 (fun _ => 0) 0 := by
      simpa only [zero_smul,abs_zero] using NewtonSignedJet.const S c L f 0
    refine hz.revalue hAt.symm ?_
    exact fun g hg hgw v hv => hv.congr_of_eventuallyEq (localZero g hg hgw)
  by_cases hi : m ≤ i
  · let ζ := trialOrderedExteriorTaper d.windows i
    have hζ := trialOrderedExteriorTaper_measurable d.windows i
    let G := movingOrderedWait_strongGuard S d A.profiles a A.carrierStart i ζ hζ
    let D : Op completedHilbert := movingOrderedWaitMassGate (RadialRegistration.base c) i
      (c.mass*a/16) (cut := fun _ => 0) measurable_const
      (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
    have hD : ‖D‖ ≤ B :=
      (movingOrderedWaitTaylorMassGate_spec (RadialRegistration.base c) i ha
        (by positivity : 0 < c.mass*a/16) le_rfl
        (measurable_const : Measurable (fun _ : Space3 => (0:ℝ)))).2.1
    have hG : ‖G‖ ≤ 1 :=
      movingOrderedWait_strongGuard_norm S d A.profiles a A.carrierStart i ζ hζ
    have hDG : ‖D*G‖ ≤ B :=
      (norm_mul_le D G).trans ((mul_le_of_le_one_right (norm_nonneg _) hG).trans hD)
    let T : Op completedHilbert := newtonGramMiddle d P i
    have hMid : ‖T‖ ≤ N :=
      (trialOrderedGramDyadic_spec x d A (fun j => b j) ℓ (trialOrderedEinsteinTerms c)
        P.start P.lower P.upper P.widths P.words P.onset i hi).2.2.2.1
    obtain ⟨op,err⟩ := inactive_product hL (by unfold scale; positivity) hScale hDG hMid
    have hRow : P.rows d i = scale i • ((D*G)*T*(D*G)) := by
      rw [EinsteinStages.rows, ite_eq_left hi, newton_gram_exterior A i _ (c.mass*a/16)]
      rfl
    rw [hRow]
    refine NewtonSignedJet.mono (zero.approx op (by positivity : 0 ≤ R*(B*N)) ?_) (le_max_right _ _)
    intro J' V v
    rw [zero_apply, sub_zero]
    let u := newtonJointToFree S c v
    have hz : Graph ((S.fock c.hbar).energy.power 16) v.val
        (movingCorePower (S.fock c.hbar).energy 16 u) :=
      movingCorePower_graph (S.fock c.hbar).energy 16 u
    obtain ⟨w, hw', hwN⟩ := powerMono hJ
      (by norm_num : ((16 : ℕ) : ℝ) ≤ (128 : ℕ)) (movingCorePower_graph J 128 v)
    rw [← graphUnique (movingCorePower_graph J 16 v) hw'] at hwN
    exact err _ _ ((inactive hf hw he h₁₇ he₀ i hFar hz).trans
      (mul_le_mul_of_nonneg_left ((newton_joint_to_free_power S c 16 v).trans hwN) (by positivity)))
  · rw [EinsteinStages.rows, ite_eq_right hi, smul_zero]
    exact zero.mono (zero_le_one.trans (le_max_left _ _))

end QG.Scalar.Fields
