import QG.Scalar.Fields.Newton.Activation.ShortJetInactive
import QG.Scalar.Fields.Newton.Activation.ShortJets
import QG.Scalar.Fields.Newton.Activation.NewtonInactiveValue
import QG.Scalar.Fields.Newton.Activation.NewtonGramExterior
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Simultaneous graph bounds for the full physical inactive row. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral
open Canonical.CellRegion (scale)
open QG.Scalar.Laboratory (newtonSignedValue)
open private response_weight_le_of_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
open private labelWeight_nonneg labelWeight_mono from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem inactive_product {H : Hilbert} {Y T : Op H}
    {L r B N R : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (hrL : r ≤ R*L)
    (hY : ‖Y‖ ≤ B) (hT : ‖T‖ ≤ N) :
    let Z := L⁻¹ • (r • (Y*T*Y))
    ‖Z‖ ≤ R*(B*N)*B ∧ ∀ u : H.E, ∀ s : ℝ,
      ‖Y u‖ ≤ s → ‖Z u‖ ≤ R*(B*N) * s := by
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
  rw [smul_apply, norm_smul, mul_assoc R]
  exact mul_le_mul hRatio (((Y*T).le_opNorm (Y u)).trans
    (mul_le_mul hYT hu (norm_nonneg _) (by positivity))) (norm_nonneg _) hR

/-- Above the upper mass support the signed scalar vanishes at the centre.
A fixed label cap pays all short-jet bounds up to the requested order. -/
theorem short_inactive_expansion (q j : ℕ) {c : Constants} {σ : Comparison completedHilbert}
    {M : UpperMesh} {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ}
    (d : Design c M) {A : CellRegion.Data (RadialRegistration.before c σ) d.windows a m}
    (P : EinsteinStages A (fun j => (b j : ℝ)) ℓ C₀)
    {lo R : ℝ} (hlo : 0 < lo) (hR : 0 < R) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight (q+2)) f) ≤ j+1 →
      let e := normAmp (toEnergy c f)^2
      lo ≤ e → ∀ i : ℕ, scale i ≤ R * L → 2 * (c.mass*a) * scale i ≤ L*e →
      ShortJets q completedSectors c L f (L⁻¹ • P.rows d i)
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
  choose K hK inactive using
    fun k => short_jet_inactive k j c d A.profiles A.carrierStart ha hlo
  let Ksum : ℝ := ∑ k ∈ Finset.range (q+1), K k
  let C := max 1 (max (R*(B*N)*B) (R*(B*N)*Ksum))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ := zero_le_one.trans hC
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro f hf hw he hSize e he₀ i hScale hFar
  let V := (S.displacement (L • f)).trans (S.scaling L)
  have hAt : newtonSignedValue d P f L i = 0 := by
    simpa only [zero_smul, add_zero] using
      (newton_inactive_value d P (zero_lt_one.trans_le hL) hf hw i hFar f hf hw).self_of_nhds
  have bounds : ‖L⁻¹ • P.rows d i‖ ≤ C ∧ ∀ k ≤ q, ∀ v : movingEnergyCore J,
      ‖(L⁻¹ • P.rows d i) (V v.val)‖ ≤ C * shortWeight J L (k+1) v := by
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
      obtain ⟨op, err⟩ := inactive_product hL (by unfold scale; positivity) hScale hDG hMid
      have hRow : P.rows d i = scale i • ((D*G)*T*(D*G)) := by
        rw [EinsteinStages.rows, ite_eq_left hi, newton_gram_exterior A i _ (c.mass*a/16)]
        rfl
      rw [hRow]
      refine ⟨op.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
      intro k hk v
      have hSize' : normAmp (weightAmp (labelWeight (k+2)) f) ≤ j+1 :=
        (QG.Scalar.Laboratory.newton_lower_label (Nat.add_le_add_right hk 2) hf (hw (q+2))).2.trans hSize
      let u := newtonJointToFree S c v
      have hz : Graph ((S.fock c.hbar).energy.power (k+1 : ℕ)) v.val
          (movingCorePower (S.fock c.hbar).energy (k+1) u) :=
        movingCorePower_graph (S.fock c.hbar).energy (k+1) u
      have hOrder : (k+1 : ℕ) ≤ 32*(k+1) := by omega
      obtain ⟨w, hw', hwN⟩ := powerMono hJ
        (show ((k+1 : ℕ) : ℝ) ≤ ((32*(k+1) : ℕ) : ℝ) by exact_mod_cast hOrder)
        (movingCorePower_graph J (32*(k+1)) v)
      rw [← graphUnique (movingCorePower_graph J (k+1) v) hw'] at hwN
      have hFree := (newton_joint_to_free_power S c (k+1) v).trans hwN
      have hColumn : ‖(D*G) (V v.val)‖ ≤ K k * shortWeight J L (k+1) v :=
        (inactive k hL hf hw he hSize' he₀ i hFar hz).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFree (by positivity))
            (zero_le_one.trans (hK k)))
      have hKsum : K k ≤ Ksum :=
        Finset.single_le_sum (fun l _ => zero_le_one.trans (hK l))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      have hPrice : R*(B*N)*K k ≤ C :=
        (mul_le_mul_of_nonneg_left hKsum (by positivity)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      exact ((err _ _ hColumn).trans_eq (mul_assoc _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right hPrice (shortWeight_nonneg hL (k+1) v))
    · rw [EinsteinStages.rows, ite_eq_right hi, smul_zero]
      refine ⟨by simpa only [norm_zero] using hC₀, ?_⟩
      intro k _ v
      change ‖(0 : Op completedHilbert) (V v.val)‖ ≤ C * shortWeight J L (k+1) v
      rw [zero_apply, norm_zero]
      exact mul_nonneg hC₀ (shortWeight_nonneg hL (k+1) v)
  refine ⟨hL, fun k hk => ⟨bounds.1, ?_, ?_⟩⟩
  · change |newtonSignedValue d P f L i| ≤ C
    rw [hAt, abs_zero]
    exact hC₀
  · intro v
    refine ⟨0, ?_, ?_⟩
    · let T : Op completedHilbert := L⁻¹ • P.rows d i
      change ‖T (V v.val) -
          (newtonSignedValue d P f L i • V v.val + V (0 : movingEnergyCore J).val)‖ ≤
          C * shortWeight J L (k+1) v
      rw [hAt, zero_smul, Submodule.coe_zero, map_zero, add_zero, sub_zero]
      exact bounds.2 k hk v
    · simpa only [shortWeight, map_zero, norm_zero, mul_zero] using
        mul_nonneg hC₀ (shortWeight_nonneg hL (k+1) v)

end QG.Scalar.Fields
