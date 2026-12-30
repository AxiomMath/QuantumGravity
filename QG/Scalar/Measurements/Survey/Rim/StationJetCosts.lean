import QG.Scalar.Measurements.Survey.Rim.StationJetDrift
import QG.Scalar.Measurements.Survey.Rim.StationJetGraph
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Geometry.Flow.CutCompact

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions

set_option autoImplicit false

open MeasureTheory QG.Scalar.Laboratory.NativePilotAdmission
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private smoothEnergy_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open private smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
open private vectorField_sub_eq toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2048

theorem stationJet_costs {c : Constants} (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.gradient.radius ∧ ∃ K ≥ (1:ℝ), ∀ {y : Amp}, SmoothEnergy y →
      xNorm 6 y < r → ∀ {q : Amp}, SmoothEnergy q →
      let A := F.gradient.linearization y
      let u := vectorField (F.gradient.grad y)
      let a := vectorField (A u)
      let D₁ := gradientRate F y u
      let D₂ := gradientSecondRate F y u u a q
      let B := A (vectorField (A q))
      let B₁ := D₁ (vectorField (A q)) + A (vectorField (D₁ q))
      let V := fun p => toAmp c (vectorField p)
      let H₂ := V B - V (D₁ q)
      let H₃ := V B₁ - V D₂ - V (A (toEnergy c H₂))
      (normAmp (V (A q)))^2 ≤ K * (xNorm 0 q * xNorm 1 q) ∧
      (normAmp H₂)^2 ≤ K * (xNorm 1 q * xNorm 2 q) ∧
      (normAmp H₃)^2 ≤ K * (xNorm 2 q * xNorm 3 q) := by
  classical
  obtain ⟨r₀, hr₀, hr₀F, D, hD, hDrift⟩ := stationJet_drift F
  have hD₀ := zero_le_one.trans hD
  let order : Fin 3 ⊕ Fin 2 → ℕ := Sum.elim Fin.val Fin.val
  let arity : Fin 3 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 2) (fun _ => 3)
  choose ρ hρ _ C hC hGraph using fun p => stationJet_graph F (order p) (arity p) hD₀
  have hNonempty : (Finset.univ : Finset (Fin 3 ⊕ Fin 2)).Nonempty :=
    ⟨Sum.inl 0, Finset.mem_univ _⟩
  let r := min (min 1 r₀) (Finset.univ.inf' hNonempty ρ)
  have hr : 0 < r :=
    lt_min (lt_min zero_lt_one hr₀) ((Finset.lt_inf'_iff hNonempty).mpr fun p _ => hρ p)
  have hrOne : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrDrift : r ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hrGraph (p : Fin 3 ⊕ Fin 2) : r ≤ ρ p :=
    (min_le_right _ _).trans (Finset.inf'_le ρ (Finset.mem_univ p))
  have hSum₀ : 0 ≤ ∑ p, C p := Finset.sum_nonneg fun p _ => zero_le_one.trans (hC p)
  let L := D + ∑ p, C p
  have hDL : D ≤ L := le_add_of_nonneg_right hSum₀
  have hL₀ := hD₀.trans hDL
  have hCL (p : Fin 3 ⊕ Fin 2) : C p ≤ L :=
    (Finset.single_le_sum (fun i _ => zero_le_one.trans (hC i)) (Finset.mem_univ p)).trans
      (le_add_of_nonneg_left hD₀)
  let d : ℝ := Fintype.card Axis
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let C_B := L * (d * L)
  let C₂ := C_B + L
  let C₃ := (C_B + C_B) + (L + L) + L * (d * C₂)
  let W := max L (max C₂ C₃)
  let K := max 1 (c.hbar⁻¹ * (W * W))
  refine ⟨r, hr, hrDrift.trans hr₀F, K, le_max_left _ _, ?_⟩
  intro y hy hy6 q hq A u a D₁ D₂ B B₁ V H₂ H₃
  have hySmall (m : ℕ) (hm : m ≤ 6) : xNorm m y ≤ D :=
    (((lower_X hm (hy 6)).2.trans hy6.le).trans hrOne).trans hD
  have hyBall (p : Fin 3 ⊕ Fin 2) : inBall (ρ p) y :=
    ⟨hy 2, ((lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans_lt hy6).trans_le (hrGraph p)⟩
  obtain ⟨hu, hu4, ha, ha3, hLinear⟩ := hDrift hy (hy6.trans_le hrDrift)
  have hA (m : ℕ) (hm : m ≤ 3) (v : Amp) (hv : SmoothEnergy v) :
      SmoothEnergy (A v) ∧ xNorm m (A v) ≤ L * xNorm m v := by
    have h := hLinear m hm v hv
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hDL (xNorm_nonneg _ _))⟩
  have hBinary (m : ℕ) (hm : m ≤ 2) (b v : Amp) (hb : SmoothEnergy b)
      (hbM : xNorm (m + 2) b ≤ D) (hv : SmoothEnergy v) :
      SmoothEnergy (gradientRate F y b v) ∧ xNorm m (gradientRate F y b v) ≤ L * xNorm m v := by
    let p : Fin 3 ⊕ Fin 2 := Sum.inl ⟨m, by omega⟩
    let inputs : Fin 2 → Amp := ![b, v]
    have hInputs (i : Fin 2) : SmoothEnergy (inputs i) := by fin_cases i <;> assumption
    have hOther (i : Fin 2) (hi : i ≠ 1) : xNorm (m + 2) (inputs i) ≤ D := by
      fin_cases i
      · exact hbM
      · exact (hi rfl).elim
    have h := hGraph p (hyBall p) hy (hySmall (m + 3) (by omega)) hInputs (1 : Fin 2) hOther
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (hCL p) (xNorm_nonneg _ _))⟩
  have hD₁ (m : ℕ) (hm : m ≤ 2) (v : Amp) (hv : SmoothEnergy v) :
      SmoothEnergy (D₁ v) ∧ xNorm m (D₁ v) ≤ L * xNorm m v :=
    hBinary m hm u v hu ((lower_X (by omega : m + 2 ≤ 4) (hu 4)).2.trans hu4) hv
  have hD₂ (m : ℕ) (hm : m ≤ 1) :
      SmoothEnergy D₂ ∧ xNorm m D₂ ≤ (L + L) * xNorm m q := by
    let p : Fin 3 ⊕ Fin 2 := Sum.inr ⟨m, by omega⟩
    let inputs : Fin 3 → Amp := ![u, u, q]
    have hInputs (i : Fin 3) : SmoothEnergy (inputs i) := by fin_cases i <;> assumption
    have huM := (lower_X (by omega : m + 2 ≤ 4) (hu 4)).2.trans hu4
    have hOther (i : Fin 3) (hi : i ≠ 2) : xNorm (m + 2) (inputs i) ≤ D := by
      fin_cases i
      · exact huM
      · exact huM
      · exact (hi rfl).elim
    have hTernary := hGraph p (hyBall p) hy (hySmall (m + 3) (by omega)) hInputs (2 : Fin 3) hOther
    have hAccel := hBinary m (by omega) a q ha ((lower_X (by omega : m + 2 ≤ 3) (ha 3)).2.trans ha3) hq
    refine ⟨fun k => x_add (hTernary.1 k) (hAccel.1 k), ?_⟩
    calc
      _ ≤ xNorm m (F.gradient.jet y inputs) + xNorm m (gradientRate F y a q) :=
        xNorm_add_le (hTernary.1 m) (hAccel.1 m)
      _ ≤ L * xNorm m q + L * xNorm m q :=
        add_le_add (hTernary.2.trans (mul_le_mul_of_nonneg_right (hCL p) (xNorm_nonneg _ _))) hAccel.2
      _ = _ := (add_mul ..).symm

  have hVector (m : ℕ) {v : Amp} (hv : SmoothEnergy v) :
      xNorm m (vectorField v) ≤ d * xNorm (m + 1) v := by
    have hAxis (j : Axis) := spatialAxis_bound m j (hv (m + 1))
    calc
      _ ≤ ∑ j : Axis, xNorm m (spatialAxis j v) :=
        (vectorField_bound_of_spatial m fun j => (hAxis j).1).2
      _ ≤ ∑ _j : Axis, xNorm (m + 1) v := Finset.sum_le_sum fun j _ => (hAxis j).2
      _ = _ := by simp only [d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAq := (hA 0 (by decide) q hq).1
  have hDq := (hD₁ 0 (by decide) q hq).1
  let w := vectorField (A q)
  let w₁ := vectorField (D₁ q)
  have hw : SmoothEnergy w := smooth_velocity hAq
  have hw₁ : SmoothEnergy w₁ := smooth_velocity hDq
  have hwBound (m : ℕ) (hm : m ≤ 2) : xNorm m w ≤ (d * L) * xNorm (m + 1) q := by
    rw [mul_assoc]
    exact (hVector m hAq).trans (mul_le_mul_of_nonneg_left (hA (m + 1) (by omega) q hq).2 hd)
  have hw₁Bound (m : ℕ) (hm : m ≤ 1) : xNorm m w₁ ≤ (d * L) * xNorm (m + 1) q := by
    rw [mul_assoc]
    exact (hVector m hDq).trans (mul_le_mul_of_nonneg_left (hD₁ (m + 1) (by omega) q hq).2 hd)
  have hB (m : ℕ) (hm : m ≤ 2) : SmoothEnergy B ∧ xNorm m B ≤ C_B * xNorm (m + 1) q := by
    have h := hA m (by omega) w hw
    refine ⟨h.1, h.2.trans ?_⟩
    dsimp only [C_B]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwBound m hm) hL₀
  have hB₁ (m : ℕ) (hm : m ≤ 1) :
      SmoothEnergy B₁ ∧ xNorm m B₁ ≤ (C_B + C_B) * xNorm (m + 1) q := by
    have hLeft := hD₁ m (by omega) w hw
    have hRight := hA m (by omega) w₁ hw₁
    refine ⟨fun k => x_add (hLeft.1 k) (hRight.1 k), ?_⟩
    calc
      _ ≤ xNorm m (D₁ w) + xNorm m (A w₁) := xNorm_add_le (hLeft.1 m) (hRight.1 m)
      _ ≤ L * ((d * L) * xNorm (m + 1) q) + L * ((d * L) * xNorm (m + 1) q) :=
        add_le_add (hLeft.2.trans (mul_le_mul_of_nonneg_left (hwBound m (by omega)) hL₀))
          (hRight.2.trans (mul_le_mul_of_nonneg_left (hw₁Bound m hm) hL₀))
      _ = _ := by dsimp only [C_B]; ring

  -- Apply the amplitude interpolation to the signed energy combinations.
  have hVsub (p v : Amp) : V (p - v) = V p - V v := by
    change toAmp c (vectorField (p - v)) = _
    rw [vectorField_sub_eq, toAmp_sub_eq]
  let E₂ := B - D₁ q
  have hE₂ : SmoothEnergy E₂ := fun m => x_sub ((hB 0 (by decide)).1 m) (hDq m)
  have hE₂Bound (m : ℕ) (hm : m ≤ 2) : xNorm m E₂ ≤ C₂ * xNorm (m + 1) q := by
    have h := hB m hm
    calc
      _ ≤ xNorm m B + xNorm m (D₁ q) := xNorm_sub_le_add (h.1 m) (hDq m)
      _ ≤ C_B * xNorm (m + 1) q + L * xNorm (m + 1) q :=
        add_le_add h.2 ((hD₁ m hm q hq).2.trans (mul_le_mul_of_nonneg_left
          (lower_X (Nat.le_succ m) (hq (m + 1))).2 hL₀))
      _ = _ := (add_mul ..).symm
  have hH₂ : V E₂ = H₂ := hVsub B (D₁ q)
  have hEnergy₂ : toEnergy c H₂ =ᵐ[volume] vectorField E₂ := by
    rw [← hH₂]
    exact toEnergy_toAmp c _
  have hEnergy₂Smooth : SmoothEnergy (toEnergy c H₂) :=
    (smoothEnergy_congr hEnergy₂).mpr (smooth_velocity hE₂)
  have hFeedback (m : ℕ) (hm : m ≤ 1) :
      SmoothEnergy (A (toEnergy c H₂)) ∧ xNorm m (A (toEnergy c H₂)) ≤
        (L * (d * C₂)) * xNorm (m + 2) q := by
    have h := hA m (by omega) (toEnergy c H₂) hEnergy₂Smooth
    refine ⟨h.1, h.2.trans ?_⟩
    rw [xNorm_congr hEnergy₂, mul_assoc L, mul_assoc d]
    exact mul_le_mul_of_nonneg_left ((hVector m hE₂).trans
      (mul_le_mul_of_nonneg_left (hE₂Bound (m + 1) (by omega)) hd)) hL₀
  let E₃ := B₁ - D₂ - A (toEnergy c H₂)
  have hE₃ : SmoothEnergy E₃ := fun m =>
    x_sub (x_sub ((hB₁ 0 (by decide)).1 m) ((hD₂ 0 (by decide)).1 m)) ((hFeedback 0 (by decide)).1 m)
  have hE₃Bound (m : ℕ) (hm : m ≤ 1) : xNorm m E₃ ≤ C₃ * xNorm (m + 2) q := by
    have hB₁' := hB₁ m hm
    have hD₂' := hD₂ m hm
    have hF := hFeedback m hm
    have h₁ : xNorm (m + 1) q ≤ xNorm (m + 2) q := (lower_X (Nat.le_succ (m + 1)) (hq (m + 2))).2
    have h₀ : xNorm m q ≤ xNorm (m + 2) q := (lower_X (by omega : m ≤ m + 2) (hq (m + 2))).2
    have hC_B : 0 ≤ C_B := mul_nonneg hL₀ (mul_nonneg hd hL₀)
    calc
      _ ≤ (xNorm m B₁ + xNorm m D₂) + xNorm m (A (toEnergy c H₂)) :=
        (xNorm_sub_le_add (x_sub (hB₁'.1 m) (hD₂'.1 m)) (hF.1 m)).trans
          (add_le_add (xNorm_sub_le_add (hB₁'.1 m) (hD₂'.1 m)) le_rfl)
      _ ≤ ((C_B + C_B) * xNorm (m + 2) q + (L + L) * xNorm (m + 2) q) +
          (L * (d * C₂)) * xNorm (m + 2) q :=
        add_le_add (add_le_add (hB₁'.2.trans (mul_le_mul_of_nonneg_left h₁ (add_nonneg hC_B hC_B)))
          (hD₂'.2.trans (mul_le_mul_of_nonneg_left h₀ (add_nonneg hL₀ hL₀)))) hF.2
      _ = _ := by dsimp only [C₃]; ring
  have hH₃ : V E₃ = H₃ := by
    change V ((B₁ - D₂) - A (toEnergy c H₂)) = _
    rw [hVsub, hVsub]
  have hPhysical (m : ℕ) {p : Amp} (hp : SmoothEnergy p) {C : ℝ} (hCoefficient : C ≤ W)
      (h₀ : xNorm 0 p ≤ C * xNorm m q) (h₁ : xNorm 1 p ≤ C * xNorm (m + 1) q) :
      (normAmp (V p))^2 ≤ K * (xNorm m q * xNorm (m + 1) q) := by
    have hW₀ := h₀.trans (mul_le_mul_of_nonneg_right hCoefficient (xNorm_nonneg m q))
    have hW₁ := h₁.trans (mul_le_mul_of_nonneg_right hCoefficient (xNorm_nonneg (m + 1) q))
    calc
      _ ≤ c.hbar⁻¹ * (xNorm 0 p * xNorm 1 p) := by
        rw [xNorm_zero_eq_normAmp]
        exact pilotHamiltonianVelocity_sq (hp 2)
      _ ≤ c.hbar⁻¹ * ((W * xNorm m q) * (W * xNorm (m + 1) q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hW₀ hW₁ (xNorm_nonneg _ _) ((xNorm_nonneg 0 p).trans hW₀))
          (inv_nonneg.mpr c.quantum.le)
      _ = (c.hbar⁻¹ * (W * W)) * (xNorm m q * xNorm (m + 1) q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _))
  rw [← hH₂, ← hH₃]
  exact ⟨hPhysical 0 hAq (le_max_left _ _) (hA 0 (by decide) q hq).2 (hA 1 (by decide) q hq).2,
    hPhysical 1 hE₂ ((le_max_left C₂ C₃).trans (le_max_right L _))
      (hE₂Bound 0 (by decide)) (hE₂Bound 1 (by decide)),
    hPhysical 2 hE₃ ((le_max_right C₂ C₃).trans (le_max_right L _))
      (hE₃Bound 0 (by decide)) (hE₃Bound 1 (by decide))⟩

end QG.Scalar.Measurements.Stations
