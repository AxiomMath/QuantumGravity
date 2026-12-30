import QG.Scalar.Scattering.LowerClock.LowerGainPair
import QG.Scalar.Scattering.LateTime.Groups.LateLift

/-! Exact quadratic small-energy prices for the positive lower-clock pair slots. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

open private rpow_log_mass_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryExactDegree
open private norm_pairBand_le from QG.Scalar.Scattering.LowerClock.LowerClockPairBandRows
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private lowerClock_cutKernel lowerClock_pairSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private LowerClockSlotBound lowerClock_slotBound_of_absolute
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

private def latePairLogConstant (q : ℝ) : ℝ :=
  2 * (Real.exp 1 * (Nat.factorial 10 : ℝ)) * q * (2 + |Real.log q|)^10

private theorem latePair_mass_log_bound {q B t : ℝ} (hq : 0 < q) (hB : 0 < B)
    (ht : 0 < t) (hcap : t/2 ≤ q * B^2) (hsmall : q * B^2 ≤ 1) :
    t * (1 + Real.log (2/t))^10 ≤ latePairLogConstant q * B^2 * (1 + |Real.log B|)^10 := by
  have h := rpow_log_mass_le (α := 1) one_pos (half_pos ht) hcap hsmall 10
  have he : 1 / (t/2) = 2/t := by field_simp [ht.ne']
  rw [he, Real.rpow_one, Real.rpow_one, one_pow, div_one] at h
  have hlog : 1 + |Real.log (q * B^2)| ≤ (2 + |Real.log q|) * (1 + |Real.log B|) := by
    rw [Real.log_mul hq.ne' (pow_ne_zero _ hB.ne'), Real.log_pow]
    calc
      _ ≤ 1 + (|Real.log q| + |(2 : ℝ) * Real.log B|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        nlinarith only [mul_nonneg (abs_nonneg (Real.log q)) (abs_nonneg (Real.log B))]
  calc
    _ = 2 * ((t/2) * (1 + Real.log (2/t))^10) := by ring
    _ ≤ 2 * ((Real.exp 1 * (Nat.factorial 10 : ℝ)) * (q * B^2) *
          (1 + |Real.log (q * B^2)|)^10) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 2 * ((Real.exp 1 * (Nat.factorial 10 : ℝ)) * (q * B^2) *
          ((2 + |Real.log q|) * (1 + |Real.log B|))^10) := by gcongr
    _ = _ := by unfold latePairLogConstant; rw [mul_pow]; ring

set_option maxHeartbeats 500000 in
/-- The symmetric pair slot retains a quadratic energy price with the
inverse-square angular weight and the full logarithmic factor. -/
theorem late_pair_lift {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (d : ActiveBands.Data) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ n j : ℕ,
      ∃ H : LateLift p (m := 0) (l := 0) (ActiveBands.block d A c (2*j+1) (2+0) (2+0)) B n,
        H.price ≤ C * B^2 * (1+|Real.log B|)^10 / ((j:ℝ)+1)^2 := by
  obtain ⟨C₀, hC₀, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨e, he, N, -, hns⟩ := pairKernel_nonscalar_schur_small A c hC₀
  obtain ⟨T, hT, hsc⟩ := scalar_pairKernel_fibre_rows_small A c
  obtain ⟨F, -, hindex⟩ := lowerClock_pair_band_index d A c
  let e₀ := min e (min 1 (A.edge / 2))
  have he₀ : 0 < e₀ := lt_min he.1 (lt_min one_pos (half_pos A.small.2.1))
  let q := c.G / (2*c.hbar)
  have hq : 0 < q := div_pos c.gravity (mul_pos two_pos c.quantum)
  let E := Real.sqrt (e₀ / (2*q))
  have hE : 0 < E := Real.sqrt_pos.mpr (by positivity)
  let W := max T N
  have hW : 0 ≤ W := hT.trans (le_max_left _ _)
  let C₁ := W * F^2 * latePairLogConstant q
  have hC₁ : 0 ≤ C₁ := by unfold C₁ latePairLogConstant; positivity
  let C := pairSchurCartesianBound c 1 * C₁
  refine ⟨E, hE, C, mul_nonneg (pairSchurCartesianBound_nonneg c zero_le_one) hC₁, ?_⟩
  intro B hB n j
  let D := gateActiveCap c B n
  let K := block d A c (2*j+1) 2 2
  let Q := C₁ * B^2 * (1 + |Real.log B|)^10 / ((j : ℝ)+1)^2
  let R := pairSchurCartesianBound c Q
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hR : 0 ≤ R := pairSchurCartesianBound_nonneg c hQ
  have hBsq : B^2 ≤ e₀ / (2*q) := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ e₀ / (2*q))]
    exact pow_le_pow_left₀ hB.1.le hB.2 _
  have hBe : q * B^2 ≤ e₀/2 := by
    have hh := (le_div_iff₀ (mul_pos two_pos hq)).mp hBsq
    nlinarith only [hh]
  have hK (i l : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i l) :=
    measurable_lowerClock_block d A c (2*j+1) 2 2 le_rfl le_rfl i l
  have hrow (i l : Spins 2) : ShellWeightedMarginalAt p K D i l R R := by
    apply pairWeightedMarginalAt_of_fibreSchur p K i l hQ (hK i l)
    intro P hP hPD a
    let t := c.G * invariantMass P ^ 2 / c.hbar
    have hm := invariantMass_pos_of_future P hP
    have ht : 0 < t := div_pos (mul_pos c.gravity (pow_pos hm _)) c.quantum
    have hcap : t/2 ≤ q * B^2 := calc
      _ = q * invariantMass P^2 := by dsimp only [t, q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le
        ((invariantMass_le_lab_energy hP).trans (hPD.trans (gateActiveCap_le n))) _) hq.le
    have hte : t ≤ e₀ := by linarith only [hcap, hBe]
    have ht' : t ∈ Ioc (0 : ℝ) (min 1 (A.edge / 2)) := ⟨ht, hte.trans (min_le_right _ _)⟩
    have hlog := latePair_mass_log_bound hq hB.1 ht hcap (by
      linarith only [hBe, (min_le_right e (min 1 (A.edge / 2))).trans (min_le_left _ _)])
    let J := 1 + Real.log (2/t)
    by_cases hj : (j : ℝ)+1 ≤ F * J^2
    · let L := t * J^6
      have hL : 0 ≤ L := by unfold L; positivity
      have hb :
          (∫⁻ b, ‖pairKernel A c true (boostedRestPair P a) (boostedRestPair P b) i l‖ₑ ∂phaseTwo)
            ≤ ENNReal.ofReal (W * L) ∧
          (∫⁻ b, ‖pairKernel A c true (boostedRestPair P b) (boostedRestPair P a) i l‖ₑ ∂phaseTwo)
            ≤ ENNReal.ofReal (W * L) := by
        by_cases hall : allScalar i ∧ allScalar l
        · have h := hsc P hP ht' true i l hall.1 hall.2 a
          have hw : ENNReal.ofReal (T * t * J^6) ≤ ENNReal.ofReal (W * L) := by
            rw [mul_assoc]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left T N) hL)
          exact ⟨h.1.trans hw, h.2.trans hw⟩
        · have h := hns P hP (htree P hP) (hte.trans (min_le_left _ _)) true i l hall a
          have hw := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right T N) hL)
          exact ⟨h.1.trans hw, h.2.trans hw⟩
      have hprice : ENNReal.ofReal (W * L) ≤ ENNReal.ofReal Q := by
        apply ENNReal.ofReal_le_ofReal
        apply (le_div_iff₀ (by positivity : 0 < ((j : ℝ)+1)^2)).2
        calc
          W * L * ((j : ℝ)+1)^2 ≤ W * L * (F * J^2)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj 2) (mul_nonneg hW hL)
          _ = W * F^2 * (t * J^10) := by unfold L; ring
          _ ≤ W * F^2 * (latePairLogConstant q * B^2 * (1 + |Real.log B|)^10) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = _ := by unfold C₁; ring
      exact ⟨((lintegral_mono fun b => norm_pairBand_le d A c j _ _ i l).trans hb.1).trans hprice,
        ((lintegral_mono fun b => norm_pairBand_le d A c j _ _ i l).trans hb.2).trans hprice⟩
    · have hz (a b : Angle) : K (boostedRestPair P a) (boostedRestPair P b) i l = 0 :=
        not_ne_iff.mp fun hn => hj (hindex j P hP a b i l ht' hn)
      simp only [hz, enorm_zero, lintegral_zero, zero_le, and_self]
  refine ⟨⟨R, hR, fun i l => ?_⟩, ?_⟩
  · change LowerClockSlotBound p (m := 0) (l := 0) (lowerClock_cutKernel D K) n i l R
    have h := lowerClock_pairSlot_bound p K hK D n i l (hrow i l)
    rw [Real.mul_self_sqrt hR] at h
    exact lowerClock_slotBound_of_absolute p (m := 0) (l := 0) (lowerClock_cutKernel D K)
      n i l (C := R) h
  · change R ≤ _
    dsimp only [R, Q, C]
    rw [pairSchurCartesianBound_mul]
    apply le_of_eq
    ring

end QG.Scalar.Scattering
