import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum

/-! Strong time derivatives of the time part of the physical switch. -/

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The time part of the wave residual from a switch with derivative `w`. -/
noncomputable def stationWaveSwitch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → ℝ) (U : ℕ → ℝ → E) (t : ℝ) : E :=
  (2*w t) • U 1 t + deriv w t • U 0 t

private theorem stationWaveSwitch_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (ho : IsOpen I) {m : ℕ} {U : ℕ → ℝ → E}
    (hc : ∀ j ≤ m, ContinuousOn (U j) I)
    (hd : ∀ j < m, ∀ t ∈ I, HasDerivAt (U j) (U (j+1) t) t)
    (n i : ℕ) (hi : i+n ≤ m) :
    ContDiffOn ℝ (↑n : WithTop ℕ∞) (U i) I ∧ EqOn (iteratedDeriv n (U i)) (U (i+n)) I := by
  induction n generalizing i with
  | zero =>
    exact ⟨contDiffOn_zero.mpr (hc i (by simpa using hi)), by intro t _; simp⟩
  | succ n ih =>
    have hlt : i < m := by omega
    obtain ⟨hreg,hjet⟩ := ih (i+1) (by omega)
    have hderiv : EqOn (deriv (U i)) (U (i+1)) I := fun t ht => (hd i hlt t ht).deriv
    constructor
    · rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen ho]
      exact ⟨fun t ht => (hd i hlt t ht).differentiableAt.differentiableWithinAt,
        by simp, hreg.congr fun t ht => hderiv ht⟩
    · intro t ht
      rw [iteratedDeriv_succ', hderiv.iteratedDeriv_of_isOpen ho n ht, hjet ht]
      rw [show i + 1 + n = i + (n + 1) by omega]

private theorem stationWaveSwitch_iteratedDeriv_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ} {t : ℝ}
    {a : ℝ → ℝ} {f : ℝ → E}
    (ha : ContDiffAt ℝ (↑j : WithTop ℕ∞) a t) (hf : ContDiffAt ℝ (↑j : WithTop ℕ∞) f t) :
    iteratedDeriv j (fun s => a s • f s) t =
      ∑ k ∈ Finset.range (j+1), j.choose k • (iteratedDeriv k a t • iteratedDeriv (j-k) f t) := by
  simpa only [iteratedDerivWithin_univ, Pi.smul_def'] using
    iteratedDerivWithin_smul (mem_univ t) uniqueDiffOn_univ
      ha.contDiffWithinAt hf.contDiffWithinAt

/-- The order-`j` bound uses path jets through order `j+1`. The switch and all
these derivatives vanish off the support of the scalar coefficient `w`. -/
theorem stationWaveSwitch_bounds {d : ℕ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∃ C > (0:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {I : Set ℝ}, IsOpen I → tsupport w ⊆ I → ∀ U : ℕ → ℝ → E,
      (∀ j ≤ d+1, ContinuousOn (U j) I) →
      (∀ j < d+1, ∀ t ∈ I, HasDerivAt (U j) (U (j+1) t) t) →
      ContDiff ℝ (↑d : WithTop ℕ∞) (stationWaveSwitch w U) ∧
      ∀ j ≤ d, tsupport (iteratedDeriv j (stationWaveSwitch w U)) ⊆ tsupport w ∧
        ∀ t, ‖iteratedDeriv j (stationWaveSwitch w U) t‖^2 ≤
          C * ∑ i ∈ Finset.range (j+2), ‖U i t‖^2 := by
  let a (t : ℝ) := 2*w t
  let b := deriv w
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul hw
  have hb : ContDiff ℝ ∞ b := hw.deriv' (n := ∞)
  let B (t : ℝ) := ∑ k ∈ Finset.range (d+1),
    (‖iteratedDeriv k a t‖ + ‖iteratedDeriv k b t‖)
  have hB : Continuous B := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((ha.continuous_iteratedDeriv k (by simp)).norm).add
      ((hb.continuous_iteratedDeriv k (by simp)).norm)
  obtain ⟨A,hA⟩ := (show IsCompact (tsupport w) from hc).bddAbove_image hB.continuousOn
  let M := max 1 A
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hcoeff (t : ℝ) (ht : t ∈ tsupport w) (k : ℕ) (hk : k ≤ d) :
      ‖iteratedDeriv k a t‖ ≤ M ∧ ‖iteratedDeriv k b t‖ ≤ M := by
    have hterm : ‖iteratedDeriv k a t‖ + ‖iteratedDeriv k b t‖ ≤ M :=
      (Finset.single_le_sum (f := fun i => ‖iteratedDeriv i a t‖ + ‖iteratedDeriv i b t‖)
        (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        ((hA (mem_image_of_mem B ht)).trans (le_max_right _ _))
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hterm,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hterm⟩
  let L := 2 * (2:ℝ)^d * M
  have hL : 0 < L := by positivity
  refine ⟨L^2, by positivity, ?_⟩
  intro E _ _ I ho hI U hUc hUd
  have hjets := stationWaveSwitch_jets ho hUc hUd
  have hOff (t : ℝ) (ht : t ∉ tsupport w) : stationWaveSwitch w U =ᶠ[𝓝 t] 0 := by
    have h := notMem_tsupport_iff_eventuallyEq.mp ht
    filter_upwards [h, h.deriv] with s hs hs'
    have hws : w s = 0 := hs
    have hds : deriv w s = 0 := hs'.trans (by simp)
    simp [stationWaveSwitch, hws, hds]
  have hOffJet (j : ℕ) (t : ℝ) (ht : t ∉ tsupport w) :
      iteratedDeriv j (stationWaveSwitch w U) =ᶠ[𝓝 t] 0 :=
    ((hOff t ht).iteratedDeriv j).trans (Eventually.of_forall fun s => by simp)
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ tsupport w
    · have hu (i : ℕ) (hi : i+d ≤ d+1) : ContDiffAt ℝ (↑d : WithTop ℕ∞) (U i) t :=
        ((hjets d i hi).1 t (hI ht)).contDiffAt (ho.mem_nhds (hI ht))
      exact ((ha.contDiffAt.of_le (by simp)).smul (hu 1 (by omega))).add
        ((hb.contDiffAt.of_le (by simp)).smul (hu 0 (by omega)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff t ht)
  · intro j hj
    constructor
    · intro t ht
      by_contra hout
      exact (notMem_tsupport_iff_eventuallyEq.mpr (hOffJet j t hout)) ht
    · intro t
      let S := ∑ i ∈ Finset.range (j+2), ‖U i t‖^2
      have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg ‖U i t‖
      change ‖iteratedDeriv j (stationWaveSwitch w U) t‖^2 ≤ L^2 * S
      by_cases ht : t ∈ tsupport w
      · have hit := hI ht
        have hnorm (i : ℕ) (hi : i < j+2) : ‖U i t‖ ≤ Real.sqrt S :=
          (Real.le_sqrt (norm_nonneg _) hS).mpr
            (Finset.single_le_sum (fun k _ => sq_nonneg ‖U k t‖) (Finset.mem_range.mpr hi))
        have hsum {f : ℝ → ℝ} (hf : ∀ k ≤ d, ‖iteratedDeriv k f t‖ ≤ M)
            (m : ℕ) (hm : m ≤ 1) :
            ‖∑ k ∈ Finset.range (j+1), j.choose k •
              (iteratedDeriv k f t • U (m+(j-k)) t)‖ ≤ (2:ℝ)^d * (M * Real.sqrt S) := by
          calc
            _ ≤ ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) * (M * Real.sqrt S) := by
              refine norm_sum_le_of_le _ fun k hk => ?_
              have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              simp only [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hf k (hk'.trans hj)) (hnorm (m+(j-k)) (by omega))
                  (norm_nonneg _) hM.le) (Nat.cast_nonneg _)
            _ = (2:ℝ)^j * (M * Real.sqrt S) := by
              rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ (2:ℝ)^d * (M * Real.sqrt S) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
                (mul_nonneg hM.le (Real.sqrt_nonneg _))
        have hreg (m : ℕ) (hm : m ≤ 1) : ContDiffAt ℝ (↑j : WithTop ℕ∞) (U m) t :=
          ((hjets j m (by omega)).1 t hit).contDiffAt (ho.mem_nhds hit)
        have hformula {f : ℝ → ℝ} (hf : ContDiffAt ℝ (↑j : WithTop ℕ∞) f t)
            (m : ℕ) (hm : m ≤ 1) :
            iteratedDeriv j (fun s => f s • U m s) t =
              ∑ k ∈ Finset.range (j+1), j.choose k • (iteratedDeriv k f t • U (m+(j-k)) t) := by
          rw [stationWaveSwitch_iteratedDeriv_smul hf (hreg m hm)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(hjets (j-k) m (by omega)).2 hit]
        have ha' : ContDiffAt ℝ (↑j : WithTop ℕ∞) a t := ha.contDiffAt.of_le (by simp)
        have hb' : ContDiffAt ℝ (↑j : WithTop ℕ∞) b t := hb.contDiffAt.of_le (by simp)
        have hbound : ‖iteratedDeriv j (stationWaveSwitch w U) t‖ ≤ L * Real.sqrt S := by
          change ‖iteratedDeriv j (fun s => a s • U 1 s + b s • U 0 s) t‖ ≤ _
          have hfirst : ContDiffAt ℝ (↑j : WithTop ℕ∞) (fun s => a s • U 1 s) t :=
            ha'.smul (hreg 1 le_rfl)
          have hsecond : ContDiffAt ℝ (↑j : WithTop ℕ∞) (fun s => b s • U 0 s) t :=
            hb'.smul (hreg 0 zero_le_one)
          rw [iteratedDeriv_fun_add hfirst hsecond,
            hformula ha' 1 le_rfl, hformula hb' 0 zero_le_one]
          refine (norm_add_le _ _).trans ((add_le_add
            (hsum (fun k hk => (hcoeff t ht k hk).1) 1 le_rfl)
            (hsum (fun k hk => (hcoeff t ht k hk).2) 0 zero_le_one)).trans_eq ?_)
          dsimp only [L]
          ring
        exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt hS])
      · rw [(hOffJet j t ht).eq_of_nhds, Pi.zero_apply, norm_zero, zero_pow (by decide)]
        exact mul_nonneg (sq_nonneg L) hS


end QG.Scalar.Measurements.Stations
