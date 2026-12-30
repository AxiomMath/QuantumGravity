import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerReflectionBound
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorContactComparison
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorData

/-! Both signs of the installed visits on the original crossing window. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

/-- The scalar WKB estimate pays a common rapid budget across all
crossing levels, settings and bounded physical port codes at each dyad. -/
theorem eventually_crossingContactBudget {c : Constants} {x : Realized c}
    {H : Harmonics} {F : Barrier} {C : ℝ} (hC : 1 < C) (B : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j →
      ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
        (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ B →
          ∀ m, PartnerPorts.crosses s m → 5 * Real.sqrt (1 - P.transmission m) ≤ r j ^ (-a) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [physicalPartnerTransmission_rapid (x := x) (H := H)
    (originalPartnerScalarTransmissionRapid F) hC B (show 0 < 2 * (a + 1) by linarith),
    hr.eventually_ge_atTop 5] with j hj hlarge s hsj d μ D P hPC hPB m hm
  have hrpos : 0 < r j := (by norm_num : (0 : ℝ) < 5).trans_le hlarge
  have hsqrt : Real.sqrt (r j ^ (-(2 * (a + 1)))) = r j ^ (-(a + 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrpos.le]
    congr 1
    ring
  calc
    _ ≤ 5 * Real.sqrt (r j ^ (-(2 * (a + 1)))) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hj s hsj P hPC hPB m hm)) (by norm_num)
    _ ≤ r j * r j ^ (-(a + 1)) := by
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hrpos.le _)
    _ = r j ^ (1 : ℝ) * r j ^ (-(a + 1)) := by rw [Real.rpow_one]
    _ = r j ^ (-a) := by
      rw [← Real.rpow_add hrpos]
      congr 1
      ring

/-- Every polynomially long signed visit has rapid comparison on the
whole installed field. The same radius floor works for every contact
selection with the stated bounded physical port code. -/
theorem eventually_compareVisit {c : Constants} {x : Realized c} {H : Harmonics}
    {F : Barrier} {C : ℝ} (hC : 1 < C) (B : ℕ) {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j →
    ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
      (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ B →
    ∀ (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
      (E : ExteriorFallbackMargins d)
      (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
      (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
      (v : (partnerBodyHilbert x d D).E) (n : ℕ), (n : ℝ) ≤ r j ^ k →
      let S := partnerBodyFree x d D (walk (x := x) (H := H) G A E decay).S
      let U := (transmitted G A K E hmargin decay).map.trans S
      let V := (comparison G A K E hmargin decay).map.trans S
      ‖U^[n] v - V^[n] v‖ ≤ r j ^ (-a) * ‖v‖ ∧
      ‖U.symm^[n] v - V.symm^[n] v‖ ≤ r j ^ (-a) * ‖v‖ := by
  filter_upwards [eventually_crossingContactBudget (x := x) (H := H) (F := F)
    hC B (show 0 < a + k by linarith)] with j hj s hsj d μ D P hPC hPB G A K E hmargin decay v n hn
  have hrpos : 0 < r j := by unfold r; positivity
  have hR : 0 ≤ r j ^ (-(a + k)) := Real.rpow_nonneg hrpos.le _
  have h := compareVisit_iterate G A K E hmargin decay hR (hj s hsj P hPC hPB) v n
  have hn' : n * r j ^ (-(a + k)) ≤ r j ^ (-a) := calc
    _ ≤ r j ^ k * r j ^ (-(a + k)) := mul_le_mul_of_nonneg_right hn hR
    _ = _ := by rw [← Real.rpow_add hrpos]; congr 1; ring
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hn' (norm_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right hn' (norm_nonneg _))⟩

/-- The two-sided exact visit estimates give the canonical real-time
comparison on every polynomial horizon for the installed opening data. -/
theorem eventually_close {c : Constants} {x : Realized c} {H : Harmonics}
    {F : Barrier} {C : ℝ} (hC : 1 < C) (B : ℕ) {a k : ℝ} (ha : 0 < a) (hk : 1 ≤ k)
    {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi / 2) (3 * Real.pi / 2)) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j →
    ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
      (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ B →
    ∀ (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
      (E : ExteriorFallbackMargins d)
      (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
      (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
      (m : ℕ) (bound : ℝ), 0 < period d → bound ≤ r j ^ k → bound / period d ≤ r j ^ k →
        PartnerComparison.Close (data G A K E hmargin decay) m χ bound (r j ^ (-a)) := by
  let b := a + 1
  have hb : 0 < b := by dsimp [b]; linarith
  obtain ⟨p, hp⟩ := exists_nat_gt b
  obtain ⟨F₀, hF₀, F₁, hF₁, hFourier⟩ := partnerFourier_constants hχ p
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_compareVisit (x := x) (H := H) (F := F)
      hC B hb (show 0 ≤ k + 1 by linarith),
    hr.eventually_ge_atTop (max 4 (2 * (F₀ + 2 * F₁)))] with j hj hrj s hs d μ D P hPC hPB
      G A K E hmargin decay m bound hT hbound hstep
  let W := data G A K E hmargin decay
  have h4 : 4 ≤ r j := (le_max_left _ _).trans hrj
  have h1 : 1 ≤ r j := (by norm_num : (1 : ℝ) ≤ 4).trans h4
  have hpos := zero_lt_one.trans_le h1
  let Q := ⌈r j⌉₊
  let N := r j ^ (k + 1)
  let ε := r j ^ (-b)
  have hε : 0 ≤ ε := Real.rpow_nonneg hpos.le _
  have hQ₁ : r j ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ₂ : (Q : ℝ) ≤ r j + 1 := (Nat.ceil_lt_add_one hpos.le).le
  have hk₁ : r j ≤ r j ^ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hk
  have hN : 3 * r j ^ k ≤ N := by
    unfold N
    rw [Real.rpow_add hpos, Real.rpow_one, mul_comm (r j ^ k)]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 4).trans h4) (Real.rpow_nonneg hpos.le _)
  have hN₀ : bound ≤ N := hbound.trans
    ((le_mul_of_one_le_left (Real.rpow_nonneg hpos.le k) (by norm_num : (1 : ℝ) ≤ 3)).trans hN)
  have hN₁ : bound / period d + 1 + Q ≤ N := by
    apply le_trans _ hN
    linarith only [hstep, hQ₂, hk₁, h4]
  have htail : F₁ / (1 + (Q : ℝ)) ^ p ≤ F₁ * ε := calc
    _ ≤ F₁ / r j ^ p := div_le_div_of_nonneg_left hF₁ (pow_pos hpos _)
      (pow_le_pow_left₀ hpos.le (by linarith only [hQ₁]) _)
    _ = F₁ * r j ^ (-(p : ℝ)) := by rw [Real.rpow_neg hpos.le, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ F₁ * ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hF₁
  have hbudget : 2 * (F₀ * ε + 2 * (F₁ / (1 + (Q : ℝ)) ^ p)) ≤ r j ^ (-a) := calc
    _ ≤ 2 * (F₀ + 2 * F₁) * ε := by linarith only [htail]
    _ ≤ r j * ε := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hrj) hε
    _ = r j ^ (1 : ℝ) * ε := by rw [Real.rpow_one]
    _ = r j ^ (-a) := by unfold ε b; rw [← Real.rpow_add hpos]; congr 1; ring
  have hv (v : W.K.E) (hv : v ∈ PartnerComparison.initialBall W m) (n : ℕ) (hn : (n : ℝ) ≤ N) :
      ‖W.Uphys^[n] v - W.U^[n] v‖ ≤ ε ∧ ‖W.Uphys.symm^[n] v - W.U.symm^[n] v‖ ≤ ε := by
    have h := hj s hs P hPC hPB G A K E hmargin decay v n hn
    have he : ε * ‖v‖ ≤ ε := mul_le_of_le_one_right hε hv.2
    exact ⟨h.1.trans he, h.2.trans he⟩
  exact partnerClose_of_Fourier W hχ p hF₀ hF₁ hFourier m Q hT hε hN₀ hN₁
    (Real.rpow_le_rpow_of_exponent_le h1 (by dsimp [b]; linarith)) hbudget
    (fun v h n hn => (hv v h n hn).1) (fun v h n hn => (hv v h n hn).2)

/-- On the original live mass window, the mesh period is at least
one above a fixed radius floor. The real-time bound alone therefore pays
the required number of microscopic shifts. -/
theorem eventually_close_on_massWindow {c : Constants} {x : Realized c} {H : Harmonics}
    {F : Barrier} {C : ℝ} (hC : 1 < C) (B : ℕ) {a k : ℝ} (ha : 0 < a) (hk : 1 ≤ k)
    {χ : ℝ → ℝ} (hχ : BH.step χ (Real.pi / 2) (3 * Real.pi / 2)) :
    ∀ᶠ j : ℕ in atTop, ∀ (s : IdleLaw.Setting), s.1 = j → r j / 3 ≤ s.2.1 →
    ∀ {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
      (P : PartnerPorts.Data x H F d D), P.C ≤ C → P.pairs ≤ B →
    ∀ (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
      (E : ExteriorFallbackMargins d)
      (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
      (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
      (m : ℕ) (bound : ℝ), 0 ≤ bound → bound ≤ r j ^ k →
        PartnerComparison.Close (data G A K E hmargin decay) m χ bound (r j ^ (-a)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_close (x := x) (H := H) (F := F) hC B ha hk hχ,
    hr.eventually_ge_atTop (3 * Real.exp 1)] with j hj hjr s hs hm d μ D P hPC hPB
      G A K E hmargin decay m bound hb hb'
  have hM : Real.exp 1 ≤ s.2.1 := by linarith
  have hM₁ : 1 ≤ s.2.1 := (Real.one_le_exp (by norm_num)).trans hM
  have hlog : 1 ≤ Real.log s.2.1 := by simpa using Real.log_le_log (Real.exp_pos 1) hM
  have hlen : 1 ≤ length₂ s := by
    unfold length₂
    nlinarith [sq_nonneg (Real.log s.2.1 - 1)]
  have heps : 0 < d.ε := d.allowed.2.2.2.2.2.1.1
  have hT : 1 ≤ period d := by
    unfold period
    have h₁ : 1 ≤ (1 + d.ε) * s.2.1 := by
      simpa only [one_mul] using mul_le_mul (show 1 ≤ 1 + d.ε by linarith) hM₁ zero_le_one
        (show 0 ≤ 1 + d.ε by positivity)
    simpa only [one_mul] using mul_le_mul h₁ hlen zero_le_one (zero_le_one.trans h₁)
  exact hj s hs P hPC hPB G A K E hmargin decay m bound (zero_lt_one.trans_le hT)
    hb' ((div_le_self hb hT).trans hb')

end QG.Scalar.Microscopic.StationaryExterior
