import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
import QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

/-! Replacing the middle charge by one comoving energy estimate on the exit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

private theorem charge_middle_price {l s R K M G a : ℝ} (hl : 0 < l) (hs : 1 ≤ s)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hM : 0 ≤ M) (hG : 0 ≤ G) (ha : a = s^2/l) :
    K*(l⁻¹*(G*((1+s^2)*R))) + a*M ≤ a*(2*K*G+M)*(1+R) := by
  have ha₀ : 0 ≤ a := ha ▸ by positivity
  calc
    _ ≤ K*(l⁻¹*(G*((2*s^2)*(1+R)))) + a*M*(1+R) := by
      refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hR))
      gcongr
      · nlinarith
      · exact le_add_of_nonneg_left zero_le_one
    _ = _ := by rw [ha]; field_simp

/-- The fitted centre costs order a on the full sequence and lies below
the high physical cutoff used on the broad branch. -/
theorem largeCharge_centre_bounds {r : Amp} {C : ℕ → Four}
    (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop atTop)
    (hC : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r))) :
    ∃ M ≥ (0:ℝ), ∀ᶠ n in atTop, ‖C n‖ ≤ (L n*b n^4)*M ∧ ‖C n‖ ≤ (L n)^(89/50 : ℝ) := by
  let M := ‖meanCharge c r‖ + 1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).abs
  refine ⟨M,hM,?_⟩
  filter_upwards [hsmall.1.eventually_gt_atTop 0, hs.eventually_gt_atTop 0,
    hC.norm.eventually_lt_const (show ‖meanCharge c r‖ < M by dsimp [M]; linarith),
    hAbs.eventually (ge_mem_nhds zero_lt_one),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 39/50)).comp hsmall.1).eventually_ge_atTop M]
    with n hL hCount hBound ht hPower
  have hb : b n ≠ 0 := by
    intro he
    simp [countScale, he] at hCount
  have ht₂ : b n^2 ≤ 1 := by nlinarith [sq_abs (b n),abs_nonneg (b n)]
  have ht₄ : b n^4 ≤ 1 := by nlinarith [sq_nonneg (b n)]
  have ha : 0 < L n*b n^4 := by positivity
  simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_eq_div] at hBound
  have hC₀ : ‖C n‖ ≤ (L n*b n^4)*M := by
    rw [mul_comm _ M]
    exact (div_le_iff₀ ha).mp hBound.le
  refine ⟨hC₀,hC₀.trans ?_⟩
  calc
    _ ≤ L n*(L n)^(39/50 : ℝ) := mul_le_mul (mul_le_of_le_one_right hL.le ht₄)
      hPower hM hL.le
    _ = _ := by
      rw [show (89/50:ℝ) = 39/50+1 by norm_num, Real.rpow_add_one hL.ne', mul_comm]

theorem largeCharge_middle_of_band (w : Field x) (d : History)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {K : ℝ} (hK : 0 ≤ K) (hEnergy : ∀ {v z}, Graph x.F.energy.operator v z →
      ∃ y, Graph x.D.energy.operator v y ∧ ‖y‖ ≤ K*‖z‖)
    {G : ℕ → ℝ} {C : ℕ → Four} {small : ℕ → Prop} {M : ℝ} (hM : 0 ≤ M)
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop atTop)
    (hG : subpower atTop L G 0) (hC : ∀ᶠ n in atTop, ‖C n‖ ≤ (L n*b n^4)*M)
    (hBand : ∀ᶠ n in atTop, small n → ∀ j : ℕ, (L n)^(1/100 : ℝ) < (2 : ℝ)^j →
      (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v : x.H.E,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
      x.F.energy.graphBound 1
        ((x.F.scaling (L n)).symm (exitRun w d (L n) (b n) (x.F.scaling (L n) v)))
        (|G n| * ((1+countScale L b n ^ 2)*(2:ℝ)^j)*‖v‖)) :
    ∃ F : ℕ → ℝ, subpower atTop L F 0 ∧ ∀ᶠ n in atTop, small n → ∀ j : ℕ,
      (L n)^(1/100 : ℝ) < (2 : ℝ)^j → (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
        CenteredChargeBound x (C n) (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
          ((L n*b n^4)* |F n| * (1+(2:ℝ)^j)*‖v‖) := by
  have hConst (A : ℝ) : subpower atTop L (fun _ => A) 0 := by
    intro ε hε
    simpa only [Function.comp_apply, zero_add] using ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |A|
  refine ⟨_, subpower_zero_add hL (closing_pair_subpower_mul hL (hConst (2*K)) hG) (hConst M), ?_⟩
  filter_upwards [hL.eventually_gt_atTop 0, hs.eventually_ge_atTop 1,
    hC, hBand] with n hLn hsn hCn hn
  intro hSmall j hj hCap v hv
  apply (centeredCharge_of_comoving_graph S hF hK hEnergy hLn (hn hSmall j hj hCap v hv) (C n)).mono
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    abs_of_nonneg (show 0 ≤ |2*K*G n| + |M| by positivity), abs_mul,
    abs_of_nonneg (show 0 ≤ 2*K by positivity), abs_of_nonneg hM]
  have ha : L n*b n^4 = (countScale L b n)^2/L n := by
    dsimp only [countScale]
    field_simp
  rw [← mul_assoc (L n)⁻¹, ← mul_assoc K, ← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl hCn).trans
    (charge_middle_price hLn hsn (by positivity) hK hM (abs_nonneg _) ha)) (norm_nonneg v)

end QG.Scalar.Dynamics.Radiation
