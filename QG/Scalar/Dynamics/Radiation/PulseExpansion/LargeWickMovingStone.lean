import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickTransfer
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! Clipped homogeneous weights on the ordinary Stone column of a
band-limited moving label. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

/-- The velocity of a weighted label supported below the one-mode cap
`(d - 1) / r` has a symmetric Stone restriction to the laboratory domain.
The clipped commutator uses the outputs of the same Stone operator at
the original and weighted columns. -/
theorem idealColourFinite_moving_stone_commutator (S : Sectors H) (c : Constants)
    (q : ℕ) (hq : 1 ≤ q) (d : ℝ) (hd : 1 ≤ d) :
    ∃ K ≥ (1 : ℝ), ∀ {r : ℝ}, 1 ≤ r → ∀ {g : Amp},
      Amplitude g → Amplitude (weightAmp (labelWeight 1) g) →
      (∀ᵐ k ∂volume, g k ≠ 0 → c.hbar * ‖k‖ ≤ (d - 1)/r) →
      ∀ {Y : Spectrum H}, Stone Y (fun t => S.displacement (t • g)) →
      ∃ hDom : (idealColourEnergyPower S c).domain ≤ Y.operator.domain,
        let Q := Y.operator.toFun.comp (Submodule.inclusion hDom)
        (∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ) ∧
        ∀ {M : ℝ}, 0 ≤ M → ∀ v : (idealColourEnergyPower S c).domain,
          let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) M)
          ∃ _ : W (v : H.E) ∈ (idealColourEnergyPower S c).domain,
            ∀ {y yw : H.E}, Graph Y.operator v y → Graph Y.operator (W (v : H.E)) yw →
            ‖W y - yw‖ ≤ K * normAmp (weightAmp (labelWeight 1) g) *
              ((r⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖) := by
  let E := (S.fock c.hbar).energy
  let V := (idealColourEnergyPower S c).domain
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  obtain ⟨K₀, hK₀, hComm⟩ := pulse_banded_clipped_commutator q hq d hd
  obtain ⟨C, hC, hPrice⟩ := marked_ordinary_stone_graph_price S c.quantum
  let K := max 1 (K₀ * (2*C))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro r hr g hg hw hBand Y hY
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let N := normAmp (weightAmp (labelWeight 1) g)
  let R := C * N
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hR : 0 ≤ R := mul_nonneg hC.le hN
  have hPower (v : V) : ∃ y, Graph Y.operator (v : H.E) y ∧
      ‖y‖ ≤ R * ‖idealColourEnergyPower S c v‖ := by
    have hv : Graph (E.power 253) (v : H.E) (idealColourEnergyPower S c v) := ⟨v.property, rfl⟩
    obtain ⟨z, hz, hNorm⟩ := powerMono hE (by norm_num : (1 : ℝ) ≤ 253) hv
    obtain ⟨y, hy, hyN⟩ := hPrice hg hw hY hz
    exact ⟨y, hy, hyN.trans (mul_le_mul_of_nonneg_left hNorm hR)⟩
  have hDom : V ≤ Y.operator.domain := by
    intro v hv
    obtain ⟨y, hy, _⟩ := hPower ⟨v, hv⟩
    exact hy.choose
  let Q := Y.operator.toFun.comp (Submodule.inclusion hDom)
  have hGraph (v : V) : Graph Y.operator (v : H.E) (Q v) := ⟨hDom v.property, rfl⟩
  have hSym (u v : V) : ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ :=
    symmetricPair (realSymmetric Y (f := id) measurable_id) (hGraph u) (hGraph v)
  have hBound : IdealColourGraphBound S c Q := by
    refine ⟨R, hR, fun v => ?_⟩
    obtain ⟨y, hy, hNorm⟩ := hPower v
    rw [graphUnique (hGraph v) hy]
    exact hNorm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hR)
  let a := (d - 1)/r
  have ha : a < d/r := div_lt_div_of_pos_right (sub_lt_self _ zero_lt_one) hr₀
  have hTransfer (t : ℝ) (v : V) (hv : E.P (Iic t) v = (v : H.E)) :
      E.P (Iic (t+a)) (Q v) = Q v := by
    obtain ⟨y, hy, hCap, _⟩ := ordinaryStone_energy_transfer_of_weight S c.quantum hg hw hY hBand hv
    simpa only [graphUnique hy (hGraph v)] using hCap
  have hCap (t : ℝ) (ht : 1 ≤ t) (v : V) (hv : E.P (Iic (t/r)) v = (v : H.E)) :
      ‖Q v‖ ≤ (2*R)*t*‖(v : H.E)‖ := by
    have ht₀ : 0 ≤ t := zero_le_one.trans ht
    obtain ⟨z, hz, hzN⟩ :=
      reached_wait_capped_power E hE (div_nonneg ht₀ hr₀.le) (by norm_num : (0 : ℝ) ≤ 1) hv
    obtain ⟨y, hy, hyN⟩ := hPrice hg hw hY hz
    have hRad : 1 + t/r ≤ 2*t := by linarith [div_le_self ht₀ hr]
    rw [graphUnique (hGraph v) hy]
    calc
      _ ≤ R * ‖z‖ := hyN
      _ ≤ R * ((1+t/r) * ‖(v : H.E)‖) := by
        apply mul_le_mul_of_nonneg_left _ hR
        simpa only [Real.rpow_one] using hzN
      _ ≤ R * ((2*t) * ‖(v : H.E)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRad (norm_nonneg _)) hR
      _ = _ := by ring
  refine ⟨hDom, hSym, ?_⟩
  intro M hM v W
  obtain ⟨hW, hCom⟩ := hComm Q hBound hr₀ ha (mul_nonneg (by norm_num) hR) hSym hTransfer hCap hM v
  refine ⟨hW, ?_⟩
  intro y yw hy hyw
  rw [← graphUnique (hGraph v) hy, ← graphUnique (hGraph ⟨W (v : H.E), hW⟩) hyw]
  calc
    _ ≤ K₀ * (2*R) * ((r⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖) := hCom
    _ = (K₀ * (2*C)) * N * ((r⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖) := by
      dsimp only [R]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hN)
      (by positivity)

end QG.Scalar.Dynamics.Radiation
