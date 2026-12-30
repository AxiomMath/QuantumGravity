import QG.Scalar.Measurements.Stations.Writing.StationGrazingLevel
import QG.Scalar.Measurements.Stations.Writing.StationRimLevel
import QG.Scalar.Measurements.Stations.Writing.PilotSpace

/-! A uniform polynomial budget for rim and grazing levels from the literal pilot limits. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Stations

set_option autoImplicit false

open private pilot_levels_le from QG.Scalar.Measurements.Stations.Writing.PilotSpace
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingScale_data from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation

set_option maxHeartbeats 1200000

theorem stationPilotBudget (D : Canonical.PilotSettings.Design) {h : ℝ → ℝ}
    (hh : ScalarModel.Stations.probeShape h) {C B M A T₀ : ℝ} (hC : 1 ≤ C)
    (hB : 0 ≤ B) (hM : 0 < M) (hA : 0 ≤ A) (hT : 0 ≤ T₀) :
    ∃ H > (0:ℝ), (∀ t, |h t| ≤ H) ∧ ∃ R ≥ (1:ℝ),
    ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {modes : Harmonics}
      {P : Prior e χ b modes} {L : ℝ} (T : PilotPlan w P N L C),
      T.design = D → P.time ≤ T₀ → ∀ (i : Fin 6) (r : ScalarModel.Stations.Record),
      let a := T.arms i r
      2*B*(1+A)*Real.sqrt a.P*H ≤ R*(N:ℝ)^20 ∧
      ∀ {y p u date E}, T.sites i r = .grazing y p u date E →
        (∀ s, |a.h s| ≤ H*N) ∧ ∀ t ∈ Set.Icc a.start a.stop,
          (t-a.start)*stationGrazingRate N a.P C M (H*N) A ≤ R*(N:ℝ)^20 := by
  have hCompact : HasCompactSupport h :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport h) (hh.2.1.trans Ioo_subset_Icc_self)
  obtain ⟨Hbase, hBase⟩ := hCompact.exists_bound_of_continuous (hh.1 0).continuous
  have hBumpCompact (i : Fin 6) : HasCompactSupport (D.bump i) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (D.bumpSupport i)
  choose Hbumps hBumps using fun i => (hBumpCompact i).exists_bound_of_continuous
    (D.bumpSmooth i 0).continuous
  have hBase₀ : 0 ≤ Hbase := (norm_nonneg _).trans (hBase 0)
  have hBumps₀ (i : Fin 6) : 0 ≤ Hbumps i := (norm_nonneg _).trans (hBumps i 0)
  let bumpBound (i : Fin 6) := 2 * Hbumps i / D.width i
  have hBumpBound₀ (i : Fin 6) : 0 ≤ bumpBound i :=
    div_nonneg (mul_nonneg zero_le_two (hBumps₀ i)) (D.widthPositive i).le
  let H := 1 + Hbase + ∑ i : Fin 6, bumpBound i
  have hSum₀ : 0 ≤ ∑ i : Fin 6, bumpBound i := Finset.sum_nonneg fun i _ => hBumpBound₀ i
  have hH : 0 < H := by dsimp only [H]; positivity
  have hBaseH : Hbase ≤ H := by dsimp only [H]; linarith
  have hBumpH (i : Fin 6) : bumpBound i ≤ H := by
    apply (Finset.single_le_sum (fun j _ => hBumpBound₀ j) (Finset.mem_univ i)).trans
    dsimp only [H]
    linarith
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let Q := 2 * A * C
  let capCoeff := C^2 + 1
  let rim := 2 * B * (1 + A) * C * H
  let grazing := T₀ * C * H * (2 * Q + 2 * (2 * M) * M * (4 * capCoeff^2 * Q))
  let R := 1 + rim + grazing
  have hQ₀ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hRim₀ : 0 ≤ rim := by dsimp only [rim]; positivity
  have hGrazing₀ : 0 ≤ grazing := by dsimp only [grazing, capCoeff]; positivity
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hRimR : rim ≤ R := by dsimp only [R]; linarith
  have hGrazingR : grazing ≤ R := by dsimp only [R]; linarith
  refine ⟨H, hH, fun t => ((Real.norm_eq_abs _).symm.le.trans (hBase t)).trans hBaseH,
    R, hR, ?_⟩
  intro N hN c x w e b χ modes P L T hDesign hTime i r a
  let n := (N : ℝ)
  have hN₁ : 1 ≤ n := by
    change 1 ≤ (N : ℝ)
    exact_mod_cast hN
  have hN₀ : 0 < n := zero_lt_one.trans_le hN₁
  have hLevels : a.P = ScalarModel.Stations.levels N i (T.K i) := ((T.limits.2.2 i r).2.2).1
  have hP : (a.P : ℝ) ≤ C * n^4 := by
    rw [hLevels]
    exact pilot_levels_le T hN₁ hC i
  let cap := C * (a.P : ℝ)
  have hCap : cap ≤ C^2 * n^4 := by
    calc
      _ ≤ C * (C * n^4) := mul_le_mul_of_nonneg_left hP hC₀
      _ = _ := by ring
  have hSqrtCap : Real.sqrt cap ≤ C * n^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hCap.trans_eq ?_⟩
    ring
  have hSqrtP : Real.sqrt a.P ≤ C * n^2 :=
    (Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg a.P) hC)).trans hSqrtCap
  constructor
  · calc
      _ ≤ 2 * B * (1 + A) * (C * n^2) * H := by gcongr
      _ = rim * n^2 := by dsimp only [rim]; ring
      _ ≤ R * n^20 := mul_le_mul hRimR (pow_le_pow_right₀ hN₁ (by decide))
        (by positivity) (zero_le_one.trans hR)
  intro y p u date E hSite
  constructor
  · have hDesignBump := (grazingScale_data i r hSite).2.2.2
    have hPair := (grazingWindow_data T i r hSite).2.1.2.2.2.2
    have hPulseEq : a.h = fun s => D.endBump N i (s-date false) - D.endBump N i (s-date true) := by
      simpa only [hDesignBump, hDesign] using hPair
    have hWidth : 0 < D.width i / n := div_pos (D.widthPositive i) hN₀
    have hScaled (s : ℝ) : |D.endBump N i s| ≤ Hbumps i / (D.width i / n) := by
      change |D.bump i (s / (D.width i / n)) / (D.width i / n)| ≤ _
      rw [abs_div, abs_of_pos hWidth]
      exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hBumps i _) hWidth.le
    intro s
    rw [hPulseEq]
    calc
      _ ≤ |D.endBump N i (s-date false)| + |D.endBump N i (s-date true)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (D.endBump N i (s-date false)) 0 (D.endBump N i (s-date true)))
      _ ≤ 2 * (Hbumps i / (D.width i / n)) := by
        rw [two_mul]
        exact add_le_add (hScaled _) (hScaled _)
      _ = bumpBound i * n := by
        dsimp only [bumpBound]
        rw [div_div_eq_mul_div]
        ring
      _ ≤ H * n := mul_le_mul_of_nonneg_right (hBumpH i) hN₀.le
  intro t ht
  have hStart : 0 ≤ a.start := T.limits.1.trans (T.limits.2.2 i r).1
  have hStop : a.stop ≤ T₀ :=
    (T.limits.2.2 i r).2.1.trans (T.limits.2.1.le.trans hTime)
  have hDuration : t - a.start ≤ T₀ :=
    (sub_le_self _ hStart).trans (ht.2.trans hStop)
  have hCapPlus : cap + 1 ≤ capCoeff * n^4 := by
    calc
      _ ≤ C^2 * n^4 + n^4 := add_le_add hCap (one_le_pow₀ hN₁)
      _ = _ := by dsimp only [capCoeff]; ring
  have hCompression : 2 * A * Real.sqrt cap ≤ Q * n^2 := by
    calc
      _ ≤ 2 * A * (C * n^2) := mul_le_mul_of_nonneg_left hSqrtCap (mul_nonneg zero_le_two hA)
      _ = _ := by dsimp only [Q]; ring
  calc
    _ ≤ T₀ * ((C * n^2) * (H * n) *
        (2 * (Q * n^2) + 2 * (2 * (M * n^3)) * M * (4 * (capCoeff * n^4)^2 * (Q * n^2)))) := by
      have hElapsed : 0 ≤ t - a.start := sub_nonneg.mpr ht.1
      change (t-a.start) * (Real.sqrt a.P * (H*n) *
        (2*(2*A*Real.sqrt cap) + 2*(2*(M*n^3))*M*(4*(cap+1)^2*(2*A*Real.sqrt cap)))) ≤ _
      gcongr
    _ = T₀ * C * H * (2 * Q * n^5 + 2 * (2 * M) * M * (4 * capCoeff^2 * Q) * n^16) := by ring
    _ ≤ T₀ * C * H * (2 * Q * n^20 + 2 * (2 * M) * M * (4 * capCoeff^2 * Q) * n^20) := by
      have h5 : n^5 ≤ n^20 := pow_le_pow_right₀ hN₁ (by decide)
      have h16 : n^16 ≤ n^20 := pow_le_pow_right₀ hN₁ (by decide)
      gcongr
    _ = grazing * n^20 := by dsimp only [grazing]; ring
    _ ≤ R * n^20 := mul_le_mul_of_nonneg_right hGrazingR (by positivity)

end QG.Scalar.Measurements.Stations
