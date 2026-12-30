import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareLadderWindow
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStoneWord
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareModerate

/-! The order-two window and the full rare law at arbitrary small strengths. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields Canonical
open private graphBound_radius_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private closingList_carryColumn_assigned closingList_vacuum_carryColumn
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareModerate

variable {c : Constants} {x : Realized c}

/-- A sequence-wise quiet-count graph estimate for the actual unphased
spectral vacuum implies one uniform graph radius over the shrinking window. -/
theorem closingList_exitWindow_of_quietGraphs (w : Field x) (d : History)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {M : ℝ} (hM : 1 < M)
    (hQuiet : ∀ (L' b' : ℕ → ℝ), Tendsto L' atTop atTop →
      Tendsto (countScale L' b') atTop (𝓝 0) →
      ∃ K : ℝ, ∀ᶠ n in atTop,
        x.F.energy.graphBound 2 (closingSpectralRun w d (L' n) (b' n) x.F.o) K) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ 2*(L n)^(-M) →
      x.F.energy.graphBound 2 (closingSpectralRun w d (L n) t x.F.o) K := by
  classical
  by_contra! h
  have hBad (k : ℕ) : ∃ n : ℕ, ∃ t : ℝ, k ≤ n ∧ 1 ≤ L n ∧ |t| ≤ 2*(L n)^(-M) ∧
      ¬x.F.energy.graphBound 2 (closingSpectralRun w d (L n) t x.F.o) k := by
    have hFreq := h (k : ℝ) (Nat.cast_nonneg k)
    have hLate := (eventually_ge_atTop k).and (hL.eventually (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨n, ⟨t, ht, hfail⟩, hn, hLn⟩ := (hFreq.and_eventually hLate).exists
    exact ⟨n, t, hn, hLn, ht, hfail⟩
  choose N t hN hLN ht hFail using hBad
  let L' (k : ℕ) := L (N k)
  have hNt : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop k).mono (fun n hn => hn.trans (hN n))
  have hL' : Tendsto L' atTop atTop := hL.comp hNt
  have hC : Tendsto (countScale L' t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => 4*(L' n)^(-(2*M-1)))
    · refine Eventually.of_forall fun n => ?_
      have hPos : 0 < L' n := zero_lt_one.trans_le (hLN n)
      have hR : 0 ≤ (L' n)^(-M) := Real.rpow_nonneg hPos.le _
      rw [Real.norm_eq_abs, countScale, abs_mul, abs_of_pos hPos, abs_pow]
      calc
        _ ≤ L' n*(2*(L' n)^(-M))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ht n) 2) hPos.le
        _ = _ := by
          rw [mul_pow]
          calc
            _ = 4*(L' n*((L' n)^(-M))^(2 : ℕ)) := by ring
            _ = _ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hPos.le]
              conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (L' n)]
              rw [← Real.rpow_add hPos]
              norm_num
              ring
    · have h' := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2*M-1)).comp hL').const_mul 4
      simpa only [Function.comp_apply, mul_zero] using h'
  obtain ⟨K, hK⟩ := hQuiet L' t hL' hC
  obtain ⟨k, hk⟩ := exists_nat_ge K
  have hLarge : ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ) :=
    (eventually_ge_atTop k).mono (fun n hn => hk.trans (by exact_mod_cast hn))
  obtain ⟨n, hn, hle⟩ := (hK.and hLarge).exists
  exact hFail n (graphBound_radius_rare hn hle)

/-- Uniformly bounded spectral high graphs on quiet sequences follow
from whole-word physical prices and the assigned factor prices. -/
theorem closingList_quiet_exitGraph_of_prices (w : Field x) (d : History)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (hAssigned : Assigned x f) (hFactors : FactorBounds f)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hParticle : ∀ v, boundedEnergy x a v → f.particle v = v ∧ f.particle.symm v = v)
    (hRadial : ClosingListHomogeneous (x := x) f.radial r)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm r)
    {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hPrices : let U := fun n => comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))
      ClosingListLowPrices x.F.energy U L ∧ ClosingListGlobalPrices x.F.energy U) :
    ∃ K : ℝ, ∀ᶠ n in atTop,
      x.F.energy.graphBound 2 (closingSpectralRun w d (L n) (b n) x.F.o) K := by
  have h := closingList_carryColumn_assigned w d S hF hAssigned hFactors ha hr hParticle
    hRadial hRadialInv hL hPrices.1 hPrices.2 le_rfl (closingList_vacuum_carryColumn (x := x) L)
  obtain ⟨K, hK⟩ := h.high 2 (by norm_num)
  exact ⟨K, by simpa only [Real.rpow_zero, mul_one] using hK⟩

/-- Transfer a moderate-scale expansion to all quiet strengths using
the polynomial Stone rows on the physical word. -/
theorem closingList_rare_of_moderate_and_stone (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hVac : x.energyMap x.o = x.F.o)
    {d : History} (hd : closing c d) {r : Amp} (hr : Canonical.ReturnWave B d r)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hStone : ∀ᶠ n in atTop, ∃ v K, ClosingListStoneRows w (L n) d v K ∧ K ≤ D*(L n)^C)
    (hQuiet : ∀ (L' b' : ℕ → ℝ), Tendsto L' atTop atTop →
      Tendsto (countScale L' b') atTop (𝓝 0) →
      ∃ K : ℝ, ∀ᶠ n in atTop,
        x.F.energy.graphBound 2 (closingSpectralRun w d (L' n) (b' n) x.F.o) K)
    (hModerate : ∀ (b' : ℕ → ℝ), SmallSignal L b' →
      Tendsto (countScale L b') atTop (𝓝 0) →
      (∀ᶠ n in atTop, (L n)^(-(2*C+3)) ≤ closingRareScale L b' n) →
      ∃ q v u, ClosingListRareColumns S d r v u ∧ ClosingListRareExpansion w d L b' q v u) :
    Rare w d r L b := by
  let M := 2*C+3
  have hM : 1 < M := by dsimp [M]; linarith
  let b' := closingList_doubledStrength L b M
  obtain ⟨hsmall', hs', hShift, hScale⟩ := closingList_doubledStrength_limits hsmall hs hM
  obtain ⟨q, v, u, hCols, hExp⟩ := hModerate b' hsmall' hs' hScale
  have hTaylor : ∀ᶠ n in atTop, ∃ u : x.H.E, ∀ t : ℝ, |t| ≤ 2*(L n)^(-M) →
      ‖closingSpectralRun w d (L n) t x.F.o-x.F.o-(t : ℂ) • u‖ ≤ D*(L n)^C*t^2 := by
    filter_upwards [hStone, hsmall.1.eventually_gt_atTop (0 : ℝ)] with n hn hLn
    obtain ⟨v, K, hRows, hK⟩ := hn
    obtain ⟨u, hT⟩ := closingList_stoneWord_spectral_taylor w hLn hVac hRows
    exact ⟨u, fun t ht => (hT t).trans (mul_le_mul_of_nonneg_right hK (sq_nonneg t))⟩
  obtain ⟨K, hK, hExit⟩ := closingList_exitWindow_of_quietGraphs w d hsmall.1 hM hQuiet
  have hQ := closingList_doubledStrength_graph w d hsmall hC hD hK (by dsimp [M]; linarith) hTaylor hExit
  have hb' : ∀ᶠ n in atTop, b' n ≠ 0 :=
    hsmall'.2.eventually (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))
  exact closingList_rare_of_doubled_expansion w B S hF hVac hd hr hsmall hb' hShift hCols hExp hQ

end QG.Scalar.Dynamics.Radiation
