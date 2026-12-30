import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannelTest
import QG.Scalar.Scattering.Shifts.SoftShiftTravel

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.HardShift

open private softMark_annulus_unscale from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBound
open private travel_pointwise from QG.Scalar.Scattering.Shifts.SoftShiftTravel

private theorem softMarkLocation_rpow_zero {e : ℝ} (he : 0 < e) :
    Tendsto (fun a : ℝ => a ^ e) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow he.ne'] using
    (Real.continuousAt_rpow_const 0 e (.inr he.le)).tendsto.mono_left nhdsWithin_le_nhds

set_option maxHeartbeats 1250000 in
theorem softMark_shift_location {c : Constants} {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {U Q : Set (Shell 2)} (hard : Hard U Q) (D : RareGapCut)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ j (A : SoftMarkArrow) (π : Equiv.Perm (Fin 3)) (k : Shell 3)
      (x : Space3) (i : Fin 2) (z : Sample),
      let v : Shell 3 := Fin.snoc (c.hbar⁻¹ • incoming c k i z.1 z.2) x
      let w : Shell 3 := Fin.snoc (c.hbar⁻¹ • firstTwo k) x
      massShell k → hardShiftMask c B (arguments k) ≠ 0 → activeSample k z →
      A.value c D j 1 ((v ∘ π) 0,(v ∘ π) 1) ≠ 0 →
      a⁻¹ • fastTreeIncident (v ∘ π) ∈ softMarkPairCut c U →
      (∀ l, a^4 < ‖w l‖) ∧ dist v w ≤ ε*a := by
  obtain ⟨δ, hδ, R, hR, hU, _⟩ := fastCubic_annulus c (hard_permutedShellSet hard)
  let M := 4 * c.hbar
  let C := c.hbar⁻¹ * (32 * M * (M / c.mass)^3)
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hPlanck : 0 < c.hbar := c.quantum
  have hInvPlanck : 0 < c.hbar⁻¹ := inv_pos.mpr hPlanck
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hzero : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hε' : Tendsto (fun a : ℝ => C * a^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using (hzero.pow 2).const_mul C
  have hSmall : Tendsto (fun a : ℝ => a^2 + C * a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using (hzero.pow 2).add (hzero.const_mul C)
  have hR' : Tendsto (fun a : ℝ => a ^ (1/8:ℝ) * R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (softMarkLocation_rpow_zero (e := 1/8) (by norm_num)).mul_const R
  filter_upwards [self_mem_nhdsWithin, hzero.eventually_lt_const (zero_lt_one : (0:ℝ) < 1),
    (softMarkLocation_rpow_zero (e := 1/2) (by norm_num)).eventually_lt_const hδ,
    hR'.eventually_le_const (zero_lt_one : (0:ℝ) < 1),
    hε'.eventually_le_const hε, hSmall.eventually_lt_const (zero_lt_one : (0:ℝ) < 1),
    SoftMarkArrow.locality c D hstage (p := 2) (q := 3/2) (by norm_num) (by norm_num),
    SoftMarkArrow.locality c D hstage (p := 7/8) (q := 3/4) (by norm_num) (by norm_num)]
    with a ha ha₁ hδ' hR'' hεa hCa hLow hHigh j A π k x i z v w hk hm hz hA hcut
  have ha₀ : 0 < a := ha
  let u : Shell 3 := v ∘ π
  let e : Shell 2 := fastTreeIncident u
  have hCut : c.hbar • (a⁻¹ • e) ∈ permutedShellSet U := hcut
  have hAnnulus (b : Fin 2) : δ ≤ a⁻¹ * ‖e b‖ ∧ a⁻¹ * ‖e b‖ ≤ R := by
    have h := softMark_annulus_unscale c (hU _ hCut) b
    simpa only [mem_Icc, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha₀).le] using h
  have hInc (b : Fin 2) : a ^ (3/2:ℝ) < ‖e b‖ ∧ ‖e b‖ ≤ a ^ (7/8:ℝ) := by
    obtain ⟨hl, hu⟩ := hAnnulus b
    have hl' : a * δ ≤ ‖e b‖ := by rwa [le_inv_mul_iff₀ ha₀] at hl
    have hu' : ‖e b‖ ≤ a * R := by rwa [inv_mul_le_iff₀ ha₀] at hu
    constructor
    · calc
        a ^ (3/2:ℝ) = a * a ^ (1/2:ℝ) := by
          rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add ha₀, Real.rpow_one]
        _ < a * δ := mul_lt_mul_of_pos_left hδ' ha₀
        _ ≤ _ := hl'
    · calc
        _ ≤ a * R := hu'
        _ = a ^ (7/8:ℝ) * (a ^ (1/8:ℝ) * R) := by
          rw [← mul_assoc, ← Real.rpow_add ha₀, show (7/8:ℝ) + 1/8 = 1 by norm_num, Real.rpow_one]
        _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg ha₀.le _) hR''
  have hP : a ^ (3/2:ℝ) < ‖u 0 + u 1‖ ∧ ‖u 0 + u 1‖ ≤ a ^ (7/8:ℝ) := hInc 0
  have hDaughter (l : Fin 3) (hl : l = 0 ∨ l = 1) :
      a^2 < ‖u l‖ ∧ ‖u l‖ ≤ a ^ (3/4:ℝ) := by
    have hl' : ![u 0,u 1,u 0+u 1] l = u l := by rcases hl with rfl | rfl <;> rfl
    refine ⟨?_, ?_⟩
    · by_contra! ht
      have h := hLow j A (u 0) (u 1) l 2 hA
        (by simpa only [hl', Real.rpow_ofNat] using ht)
      exact (not_le_of_gt hP.1) h
    · have h := hHigh j A (u 0) (u 1) 2 l hA hP.2
      simpa only [hl'] using h
  have hSpec : a ^ (3/2:ℝ) < ‖u 2‖ ∧ ‖u 2‖ ≤ a ^ (7/8:ℝ) := hInc 1
  have hLeg (l : Fin 3) : a^2 < ‖v l‖ ∧ ‖v l‖ ≤ a ^ (3/4:ℝ) := by
    have hUleg (m : Fin 3) : a^2 < ‖u m‖ ∧ ‖u m‖ ≤ a ^ (3/4:ℝ) := by
      fin_cases m
      · exact hDaughter 0 (Or.inl rfl)
      · exact hDaughter 1 (Or.inr rfl)
      · refine ⟨?_, hSpec.2.trans (Real.rpow_le_rpow_of_exponent_ge ha₀ ha₁.le (by norm_num))⟩
        have ht := Real.rpow_le_rpow_of_exponent_ge ha₀ ha₁.le (by norm_num : (3/2:ℝ) ≤ 2)
        rw [Real.rpow_ofNat] at ht
        exact ht.trans_lt hSpec.1
    simpa only [u, Function.comp_apply, Equiv.apply_symm_apply] using hUleg (π.symm l)
  have hIncoming (l : Fin 2) : ‖incoming c k i z.1 z.2 l‖ ≤ c.hbar * a ^ (3/4:ℝ) := by
    have h := (hLeg l.castSucc).2
    simp only [v, Fin.snoc_castSucc, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr c.quantum).le] at h
    exact (inv_mul_le_iff₀ c.quantum).mp h
  have hEnergy : energy k ≤ M * a ^ (3/4:ℝ) := by
    have hband := (hardShiftMask_incomingBand c hB hb hk hm i hz.1 z.2).2.2.1
    have hEn : (total (incoming c k i z.1 z.2)).1 ≤ 2 * (c.hbar * a ^ (3/4:ℝ)) := by
      simpa only [total, Prod.fst_sum, Prod.fst_add, nullVec, Fin.sum_univ_two, two_mul] using
        (add_le_add (hIncoming 0) (hIncoming 1))
    dsimp only [M]
    linarith only [hband, hEn]
  have he : 0 ≤ energy k := (norm_nonneg _).trans (future_total_of_massShell hk).le
  have hScale : scale c k ≤ (M * a ^ (3/4:ℝ)) / c.mass := div_le_div_of_nonneg_right hEnergy hc.le
  have hScale₀ : 0 ≤ scale c k := div_nonneg he hc.le
  have hDist : dist v w ≤ C * a^3 := by
    apply (dist_pi_le_iff (mul_nonneg hC (pow_nonneg ha₀.le _))).mpr
    intro l
    cases l using Fin.lastCases with
    | last =>
      simp only [v, w, Fin.snoc_last, dist_self]
      exact mul_nonneg hC (pow_nonneg ha₀.le _)
    | cast l =>
      have hfirst : firstTwo k l = k l.castSucc := by fin_cases l <;> rfl
      simp only [v, w, Fin.snoc_castSucc, Pi.smul_apply, hfirst, dist_smul₀,
        Real.norm_of_nonneg (inv_pos.mpr c.quantum).le]
      calc
        _ ≤ c.hbar⁻¹ * (32 * energy k * (scale c k)^3) :=
          mul_le_mul_of_nonneg_left (travel_pointwise c hB hb hk hm i z hz l)
            (inv_pos.mpr c.quantum).le
        _ ≤ c.hbar⁻¹ * (32 * (M * a ^ (3/4:ℝ)) * (((M * a ^ (3/4:ℝ)) / c.mass)^3)) := by
          gcongr
        _ = C * (a ^ (3/4:ℝ))^4 := by
          rw [show (M * a ^ (3/4:ℝ)) / c.mass = (M / c.mass) * a ^ (3/4:ℝ) by ring, mul_pow]
          dsimp only [C]
          ring
        _ = C * a^3 := by
          rw [← Real.rpow_mul_natCast ha₀.le, show (3/4:ℝ) * (4:ℕ) = 3 by norm_num,
            Real.rpow_ofNat]
  refine ⟨?_, hDist.trans ?_⟩
  · intro l
    have hcoord := (dist_pi_le_iff (mul_nonneg hC (pow_nonneg ha₀.le _))).mp hDist l
    have hdiff := (abs_norm_sub_norm_le (v l) (w l)).trans
      (by simpa only [dist_eq_norm] using hcoord)
    have hgap : a^4 + C * a^3 < a^2 := by
      calc
        _ = (a^2 + C*a) * a^2 := by ring
        _ < 1 * a^2 := mul_lt_mul_of_pos_right hCa (pow_pos ha₀ _)
        _ = _ := one_mul _
    linarith only [(hLeg l).1, hgap, (abs_le.mp hdiff).2]
  · calc
      _ = (C * a^2) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεa ha₀.le

end QG.Scalar.Scattering
