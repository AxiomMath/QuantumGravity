import QG.Scalar.Laboratory.Communication.Controllers.CentreCuts
import QG.Scalar.Laboratory.Communication.Apertures.PacketRadial
import QG.Scalar.Laboratory.Controls.HighPackets
import QG.Scalar.Laboratory.Controls.PacketEnvelopes

/-! A radial budget for the actual projected columns of each scaled preset. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Canonical.InstalledSupply
open ScalarModel.Lab (Program Forty packet centres)
open Canonical.Timing (lowColumn lowWait Preset StockBand)
open QG.Scalar.Laboratory.LabTriangle.PositionPacket (momentBound)
open private QG.Scalar.Laboratory.packet_leading_width from QG.Scalar.Laboratory.Controls.HighPackets

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m r : ℕ}
  {E₀ : Equipment w₀ 1 n} {install : Program → State x.H}
  {F : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install F ε M ρ κ δ}

theorem eventually_radial_of_centreCuts (c : Constants) (D L₀ : ℝ) (hD : 0 < D) :
    ∃ ξ₀ > (0 : ℝ), ∃ R > (0 : ℝ), ∃ β > (0 : ℝ),
      ∀ ξ (hξ : 0 < ξ), ξ ≤ ξ₀ → ∀ᶠ j : ℕ in atTop,
        ∀ (x : Realized c) {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}
          (U : StockBand A j ε) {F : Factors x}, Assigned x F →
          U.B = QG.Scalar.Laboratory.LabTriangle.triangle → U.E = QG.Scalar.Laboratory.packetEnvelopes ξ hξ →
          (∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖) →
          ∀ (τ : State x.H) (Q : Op x.H), ‖Q‖ ≤ 1 →
          ∀ t ∈ Icc (-physicalS j) (4 * physicalS j), ∀ h, |h| ≤ 5 * physicalS j →
          ∀ z : ℕ → x.H.E, (∀ i, x.F.energy.P (Iic R) (z i) = z i) →
            (∀ i, x.F.number.P (Iic ((j ^ 2 : ℕ) : ℝ)) (z i) = z i) →
            (∑' i, ENNReal.ofReal (‖z i‖ ^ 2)) ≤ 1 →
            centreColumnError (fun i => lowWait U centres h
              (Q (lowWait U centres (t + physicalS j) (τ.vec i)))) z ≤ ENNReal.ofReal β →
            ProjectedRadialBudget U (afterRow U τ Q t h) D := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let R := min (c.mass / 4) (min 1 (D / 16))
  have hR : 0 < R := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hRCap : R ≤ c.mass / 4 := min_le_left _ _
  have hROne : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hRD : R ≤ D / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let γ := D / (4 * c.mass ^ 2)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let β := γ / 4
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨C, hC, hConfined⟩ := QG.Scalar.Laboratory.packetEnvelopes_confined
  let moment := momentBound (QG.Scalar.Laboratory.packetEnvelopes 1 zero_lt_one) 2
  have hMoment : 0 ≤ moment := by
    unfold moment momentBound
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  let price := 200 * L₀ ^ 2 * moment
  have hPrice : 0 ≤ price := by dsimp only [price]; positivity
  have hMax : 0 < max 1 price := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min 1 ((γ / 2) / max 1 price),
    lt_min zero_lt_one (div_pos (half_pos hγ) hMax), R, hR, β, hβ, ?_⟩
  intro ξ hξ hSmall
  have hSq : ξ ^ 2 ≤ ξ := by
    nlinarith only [mul_nonneg hξ.le (sub_nonneg.mpr (hSmall.trans (min_le_left _ _)))]
  have hCost : price * ξ ^ 2 ≤ γ / 2 := calc
    _ ≤ max 1 price * ξ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    _ ≤ max 1 price * ξ := mul_le_mul_of_nonneg_left hSq hMax.le
    _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ hMax).mp (hSmall.trans (min_le_right _ _))
  let V := QG.Scalar.Laboratory.packetEnvelopes ξ hξ
  have hRadiusLim : Tendsto (fun j : ℕ => packetRadialRadius c V j C) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2))
      |>.const_mul ((c.hbar / c.length) * (40 * C / ξ))
    rw [mul_zero] at h
    refine h.congr (fun j => ?_)
    simp only [pow_zero]
    change (c.hbar / c.length * (40 * C / ξ)) * (1 / physicalS j) =
      (c.hbar / c.length) * (40 * C / (ξ * physicalS j))
    ring
  filter_upwards [eventually_ge_atTop (2 : ℕ), QG.Scalar.Laboratory.packet_leading_width V C,
    hRadiusLim.eventually_lt_const hR] with j hj hWidth hRadius
  intro x w ι A ε U F hAssigned hTriangle hPackets hLip τ Q hQ t ht h hh z he hn hZ hz
  have ht' : |t + physicalS j| ≤ 5 * physicalS j :=
    abs_le.mpr ⟨by linarith only [ht.1, QG.Scalar.Laboratory.physicalS_pos_score j], by linarith only [ht.2]⟩
  let u (i : ℕ) (X : Forty) := lowWait U X h (Q (lowWait U X (t + physicalS j) (τ.vec i)))
  have hEq : 200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2 = price * ξ ^ 2 := by
    rw [hPackets]
    change 200 * L₀ ^ 2 * ξ ^ 2 * moment = price * ξ ^ 2
    unfold price
    ring
  have hErr : (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 * ‖u i X - z i‖ ^ 2)) ≤
      ENNReal.ofReal γ := by
    refine (centred_opened_columns_le U hTriangle ht' hh hLip Q hQ τ z).trans ?_
    change 2 * centreColumnError _ _ + ENNReal.ofReal _ ≤ _
    rw [hEq]
    refine (add_le_add (mul_le_mul_right hz 2) (ENNReal.ofReal_le_ofReal hCost)).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * β) (half_pos hγ).le]
    congr 1
    dsimp only [β]
    ring
  have hRadius' : packetRadialRadius c U.E j C ≤ R := by rw [hPackets]; exact hRadius.le
  have hRadNonneg : 0 ≤ packetRadialRadius c U.E j C := by
    unfold packetRadialRadius physicalS Constants.length
    positivity [c.quantum, c.gravity, U.E.scale]
  have hCap : R + packetRadialRadius c U.E j C ≤ c.mass := by
    linarith only [hRadius', hRCap, hMass]
  have hExact := projectedRadialBudget_of_weighted U hAssigned hj
    (by rw [hPackets]; exact hConfined ξ hξ) hR.le (by linarith only [hRCap, hMass])
    (by rw [hPackets]; exact hWidth) hCap he hn (B := 1)
    (by simpa only [one_pow, ENNReal.ofReal_one] using hZ) hγ.le hErr
  have hBudget : 2 * ((R + packetRadialRadius c U.E j C) ^ 2 * (1 : ℝ) ^ 2 + c.mass ^ 2 * γ) ≤ D := by
    have hSquare : (R + packetRadialRadius c U.E j C) ^ 2 ≤ (2 * R) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hR.le hRadNonneg) (by linarith only [hRadius']) 2
    have hR₂ : R ^ 2 ≤ R := by nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr hROne)]
    have hγEq : c.mass ^ 2 * γ = D / 4 := by dsimp only [γ]; field_simp
    rw [one_pow, mul_one, hγEq]
    nlinarith only [hSquare, hR₂, hRD]
  have hColumn : afterRow U τ Q t h = fun i X => packet U.E j X • u i X := by
    funext i X
    simp only [afterRow, flight, lowColumn, u, map_smul]
  rw [hColumn]
  intro b hb
  obtain ⟨p, hp, hBound⟩ := hExact b hb
  exact ⟨p, hp, hBound.trans (ENNReal.ofReal_le_ofReal hBudget)⟩

/-- The target radial budget fixes a width threshold before the dyad,
the installed projection, the preset, the row, and the signed dates. -/
theorem UnitController.eventually_centreRadial (K : UnitController E₀ install F P R η r)
    (e : ℕ ≃ Occupations (StageIndex n) m r) (w : Field x) (D : ℝ) (hD : 0 < D) :
    ∃ ξ₀ > (0 : ℝ), ∀ ξ (hξ : 0 < ξ), ξ ≤ ξ₀ →
      ∀ᶠ j : ℕ in atTop,
        ∀ (E : Equipment w (physicalS j) n) (U : StockBand E.modes j ε),
          E.D = ScaledSpares.stageOrdinary E₀ E → U.B = QG.Scalar.Laboratory.LabTriangle.triangle →
          U.E = QG.Scalar.Laboratory.packetEnvelopes ξ hξ → U.d = carry (E₀.B.scaling (physicalS j)) K.d →
          ∀ {f : Factors x}, Assigned x f →
          ∀ (s : Preset) (Q : Op x.H), Q ∈ returns E.ordinaryRows →
          ∀ t ∈ Icc (-physicalS j) (4 * physicalS j), ∀ h, |h| ≤ 5 * physicalS j →
            ProjectedRadialBudget U (afterRow U (K.scaledPulse e j s) Q t h) D := by
  obtain ⟨L₀, _, hLip⟩ := uniform_dialAt_lipschitz (PresetScale.unit_fock E₀) K.conjugate
  obtain ⟨ξ₀, hξ₀, A, hA, β, hβ, hRadial⟩ := eventually_radial_of_centreCuts c D L₀ hD
  refine ⟨ξ₀, hξ₀, fun ξ hξ hSmall => ?_⟩
  filter_upwards [K.eventually_centreCuts e w A β hA hβ, hRadial ξ hξ hSmall] with j hCuts hPay
  intro E U hOrd hTriangle hPackets hDrive f hAssigned s Q hQ t ht h hh
  obtain ⟨z, he, hn, hZ, hz⟩ := hCuts E U hOrd hDrive s Q hQ t h
  exact hPay x U hAssigned hTriangle hPackets (by rw [hDrive]; exact hLip j)
    (K.scaledPulse e j s) Q (returns_norm E.ordinaryRows_norm Q hQ) t ht h hh z he hn hZ hz

end QG.Scalar.Measurements.Laboratory
