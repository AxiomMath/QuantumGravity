import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareFlow

/-! Comparison of opening flows on an incident square-energy band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral QG.Scalar.Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private ceil_price ceil_ratio from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem opening_square_energy_cut (c : Constants) {m : ℕ} {w : completedHilbert.E}
    (hCount : finiteCount (base c) m w) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, let x : completedHilbert.E := (base c).F.energy.P (Iic (B : ℝ)) w
      x ∈ collisionCore (base c) ∧ finiteCount (base c) m x ∧
      ‖x‖ ≤ ‖w‖ ∧ ‖w - x‖ ≤ η := by
  let E : Spectrum completedHilbert := (base c).F.energy
  obtain ⟨B, hClose⟩ := (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto E w) η hη).exists
  have hN := outer_energy_project_finiteCount measurableSet_Iic hCount
    (A := Iic (B : ℝ))
  have hE := outer_projection_of_subset E (I := Iic (B : ℝ)) measurableSet_Iic
    measurableSet_Iic Subset.rfl w
  refine ⟨B, ⟨m, (B : ℝ), hE, hN⟩, hN, (fromSpectral E).toEvents.contract measurableSet_Iic w, ?_⟩
  change ‖w - E.P (Iic (B : ℝ)) w‖ ≤ η
  rw [← dist_eq_norm, dist_comm]
  exact hClose.le

/-- Generator agreement on the square cap controls the comparison using
square-energy propagation on the first orbit and number tails on both. -/
theorem opening_square_compare (c : Constants) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8 : ℝ),
    ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert} {A : Set ℝ}
      (D : Interval c s visible first stage K near T C A)
      (F : Interval c s visible first stage K near T' C A),
    OpeningSquareForm c D.generator d R →
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    (∀ x ∈ collisionCore (base c), Sq.P (Iic R) x = x → ∀ y z,
      Graph D.generator.operator x y → Graph F.generator.operator x z → y = z) →
    ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
    ∀ {v : completedHilbert.E}, v ∈ collisionCore (base c) →
      finiteCount (base c) ⌈d^8⌉₊ v → Sq.P (Iic (R/2)) v = v →
      ‖D.flow t v - F.flow t v‖ ≤ (d^6)⁻¹ * ‖v‖ := by
  obtain ⟨B, hB, hCount⟩ := newton_colour_count c hC 12 c.hbar⁻¹
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let L := 2 + B * (3 : ℝ)^12
  filter_upwards [opening_square_flow c, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (120 * C * c.hbar⁻¹ * L)] with d hFlow hd hLarge
  intro R hR s visible first stage K near T T' A D F hForm Sq hAgree t ht v hv hvN hvSq
  by_cases hz : v = 0
  · simp [hz]
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hR₀ : 0 ≤ R := (Real.rpow_pos_of_pos hd₀ _).le.trans hR
  let n := ⌈d^8⌉₊
  let m := ⌈d^16⌉₊
  let M := 5 * C * ((m : ℝ) + 1)
  let eCount := B * ((1 + (n : ℝ))/(1 + (m : ℝ)))^12
  let η := (d^50)⁻¹ * ‖v‖
  let ε := 2 * (d^50)⁻¹ + eCount
  have hM : 0 ≤ M := by unfold M; positivity
  have hCount₀ : 0 ≤ eCount := by unfold eCount; positivity
  have hη : 0 < η := mul_pos (inv_pos.mpr (pow_pos hd₀ _)) (norm_pos_iff.mpr hz)
  have hε : 0 ≤ ε := add_nonneg (mul_nonneg (by norm_num) (by positivity)) hCount₀
  have hPow (k : ℕ) : 0 < d^k := pow_pos hd₀ k
  have hRatio : (1 + (n : ℝ))/(1 + (m : ℝ)) ≤ 3 / d^8 := by
    simpa only [n, m, ← pow_add] using (ceil_ratio (one_le_pow₀ hd : 1 ≤ d^8))
  have hError : ε ≤ L / d^50 := by
    have hCountPrice : eCount ≤ (B * 3^12) / d^50 := by
      calc
        _ ≤ B * (3 / d^8)^12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio 12) hB₀
        _ = (B * 3^12) / d^96 := by rw [div_pow, ← pow_mul, mul_div_assoc]
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (hPow 50)
          (pow_le_pow_right₀ hd (by decide))
    exact (add_le_add_right hCountPrice (2 * (d^50)⁻¹)).trans_eq (by dsimp only [L]; ring)
  have hRate : 8 * M * ε * c.hbar⁻¹ ≤ ((d^6)⁻¹)^2 := by
    have hCeil : (m : ℝ) + 1 ≤ 3 * d^16 := ceil_price (one_le_pow₀ hd)
    have hM' : 8 * M ≤ 8 * (5 * C * (3 * d^16)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCeil (by positivity)) (by norm_num)
    calc
      _ ≤ 8 * (5 * C * (3 * d^16)) * (L / d^50) * c.hbar⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM' hError hε (by positivity))
          (inv_nonneg.mpr c.quantum.le)
      _ = (120 * C * c.hbar⁻¹ * L) * d^16 / d^50 := by ring
      _ ≤ d^22 * d^16 / d^50 :=
        (div_le_div_iff_of_pos_right (hPow 50)).mpr
          (mul_le_mul_of_nonneg_right (hLarge.trans (le_self_pow₀ hd (by decide))) (hPow 16).le)
      _ = _ := by
        rw [inv_pow, ← pow_mul, ← one_div, div_eq_div_iff (hPow 50).ne' (hPow 12).ne',
          one_mul, ← pow_add, ← pow_add]
  have hnm : n ≤ m := Nat.ceil_mono (pow_le_pow_right₀ hd (by decide))
  obtain ⟨u, hu, _, huN⟩ := D.step m v hv (finiteCount_mono hnm hvN)
  obtain ⟨w, hw, _, hwN⟩ := F.step m v hv (finiteCount_mono hnm hvN)
  apply le_of_sq_le_sq _ (by positivity)
  refine (newton_colour_pair D.stone F.stone hu hw huN hwN
    (mul_nonneg hε (norm_nonneg v)) t ?_).trans ?_
  · intro r hr
    have hr' : |r| ≤ c.hbar⁻¹ := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp ht
      rcases mem_uIcc.mp hr with hr | hr <;> exact abs_le.mpr
        ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    let E : Spectrum completedHilbert := (base c).F.energy
    let N : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
    let Q := Sq.P (Iic (R/2 + R/8))
    let uD := D.flow r v
    let uF := F.flow r v
    let x₀ := Q (N uD)
    let y₀ := N uF
    have hTail := hFlow R hR D hForm hr' (a := R/2) (by positivity) (by linarith) v hvSq
    change ‖uD - Q uD‖ ≤ η at hTail
    have hDN : ‖uD - N uD‖ ≤ eCount * ‖v‖ := hCount D r hr' n m v hvN
    have hFN : ‖uF - y₀‖ ≤ eCount * ‖v‖ := hCount F r hr' n m v hvN
    have hNFix (z : completedHilbert.E) : N (N z) = N z :=
      outer_projection_of_subset (base c).F.number measurableSet_Iic measurableSet_Iic Subset.rfl z
    have hQN (z : completedHilbert.E) : Q (N z) = N (Q z) :=
      DFunLike.congr_fun (wickVertexDyadic_observable_event_comp completedSectors
        (relativeEntry_countSquareEnergy c.hbar) ShellObservable.number
        (measurableSet_Iic (a := R/2+R/8)) (measurableSet_Iic (a := (m : ℝ)))) z
    have hx₀Count : finiteCount (base c) m x₀ := by
      change N (Q (N uD)) = Q (N uD)
      rw [← hQN, hNFix]
    have hy₀Count : finiteCount (base c) m y₀ := hNFix uF
    have hQContract := (fromSpectral Sq).toEvents.contract (measurableSet_Iic (a := R/2+R/8))
    have hNContract := (fromSpectral (base c).F.number).toEvents.contract
      (measurableSet_Iic (a := (m : ℝ)))
    have hx₀Error : ‖uD - x₀‖ ≤ η + eCount * ‖v‖ := by
      calc
        _ ≤ ‖uD - Q uD‖ + ‖Q uD - x₀‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ η + eCount * ‖v‖ := add_le_add hTail (by
          change ‖Q uD - Q (N uD)‖ ≤ _
          rw [← map_sub]
          exact (hQContract _).trans hDN)
    -- The ordinary energy cuts bring the two number-cut vectors into the core.
    obtain ⟨Bx, hx, hxm, hxN, hxδ⟩ := opening_square_energy_cut c hx₀Count hη
    obtain ⟨By, hy, hym, hyN, hyδ⟩ := opening_square_energy_cut c hy₀Count hη
    let x := E.P (Iic (Bx : ℝ)) x₀
    let y := E.P (Iic (By : ℝ)) y₀
    have hxCap : Sq.P (Iic R) x = x := by
      have hComm : Sq.P (Iic R) x = E.P (Iic (Bx : ℝ)) (Sq.P (Iic R) x₀) :=
        DFunLike.congr_fun (wickVertexDyadic_observable_event_comp completedSectors
          (relativeEntry_countSquareEnergy c.hbar) (ShellObservable.charge c.hbar)
          (measurableSet_Iic (a := R)) (measurable_fst measurableSet_Iic)) x₀
      rw [hComm, show Sq.P (Iic R) x₀ = x₀ from outer_projection_of_subset Sq
        measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr (by linarith)) (N uD)]
    have hxClose : ‖uD - x‖ ≤ ε * ‖v‖ := by
      calc
        _ ≤ ‖uD - x₀‖ + ‖x₀ - x‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ (η + eCount * ‖v‖) + η := add_le_add hx₀Error hxδ
        _ = _ := by dsimp only [η, ε]; ring
    have hyClose : ‖uF - y‖ ≤ ε * ‖v‖ := by
      calc
        _ ≤ ‖uF - y₀‖ + ‖y₀ - y‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ eCount * ‖v‖ + η := add_le_add hFN hyδ
        _ ≤ ε * ‖v‖ := by
          rw [show ε * ‖v‖ = eCount * ‖v‖ + η + η by dsimp only [ε, η]; ring]
          exact le_add_of_nonneg_right hη.le
    have hxNorm : ‖x‖ ≤ ‖v‖ :=
      hxN.trans ((hQContract _).trans ((hNContract _).trans_eq ((D.flow r).norm_map v)))
    have hyNorm : ‖y‖ ≤ ‖v‖ :=
      hyN.trans ((hNContract _).trans_eq ((F.flow r).norm_map v))
    obtain ⟨p, hp, _, hpN⟩ := D.step m y hy hym
    obtain ⟨q, hq, _, hqN⟩ := F.step m x hx hxm
    obtain ⟨q', hq', _⟩ := D.step m x hx hxm
    have hqEq : q' = q := hAgree x hx hxCap q' q hq' hq
    have hPair : ⟪x, p⟫_ℂ = ⟪q, y⟫_ℂ := by
      rw [← hqEq]
      exact (symmetricPair (realSymmetric D.generator (f := id) measurable_id) hq' hp).symm
    exact ⟨x, y, p, q, hxClose, hyClose, hp, hq,
      hpN.trans (mul_le_mul_of_nonneg_left hyNorm hM),
      hqN.trans (mul_le_mul_of_nonneg_left hxNorm hM), hPair⟩
  · calc
      _ = 8 * M * ε * |t| * ‖v‖^2 := by ring
      _ ≤ 8 * M * ε * c.hbar⁻¹ * ‖v‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (sq_nonneg _)
      _ ≤ ((d^6)⁻¹)^2 * ‖v‖^2 := mul_le_mul_of_nonneg_right hRate (sq_nonneg _)
      _ = _ := (mul_pow _ _ 2).symm

end QG.Scalar.Dynamics.Einstein
