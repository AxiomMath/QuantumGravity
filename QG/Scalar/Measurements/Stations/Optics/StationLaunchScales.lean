import QG.Scalar.Measurements.Stations.Readout.StationReservedScale
import QG.Scalar.Measurements.Stations.Writing.StationWriterPhysical
import QG.Scalar.Measurements.Stations.Readout.StationReaderPhysical
import QG.Scalar.Measurements.Stations.Pulses.StationPulseUnit

/-! Fixed launch levels, code counts, and pulse scales for both stations. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Shares
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationLaunchScales {G M m κ ρ γ d b t : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hm : 1 ≤ m) (hκ : 0 < κ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hd : 0 < d) (hb : 0 < b) (ht : 0 < t) :
    FiveCode fiveEncoder ∧ ∃ R > G, M*(2*m)^2 ≤ R^2 ∧
    ∃ n : ℕ, 14 ≤ n ∧ 1 + stationVacuumFactor R ≤ (2*(n:ℝ)+1)*κ/2 ∧
    ∃ M₀ ≥ (1:ℝ), 40*ρ ≤ M₀ ∧ γ ≤ M₀ ∧
      stationPhysicalWriterRate R n ≤ M₀ ∧ stationPhysicalReaderRate R n ≤ M₀ ∧
    ∃ C₀ ≥ M₀, ∃ (N : ℕ → ℕ) (k : ∀ j, Scale (N j)) (_E : ∀ j, Shares.Code (k j) fiveEncoder),
    Tendsto N atTop atTop ∧ Tendsto (fun j => (k j).s) atTop atTop ∧
    (∀ j, (k j).level = n ∧ 17 ≤ N j ∧ (ρ/2)*N j ≤ ((k j).rows:ℝ) ∧
      ((k j).rows:ℝ) ≤ ρ*N j ∧ (γ/2)*(N j:ℝ)^2 ≤ ((k j).cols:ℝ)*(k j).s ∧
      ((k j).cols:ℝ)*(k j).s ≤ γ*(N j:ℝ)^2) ∧
    ∀ C ≥ C₀, (n:ℝ) ≤ C ∧
    (∀ j, Adequate (k j) C ∧ (N j:ℝ)^3/C ≤ ((k j).qubits:ℝ) ∧
      ((k j).qubits:ℝ) ≤ C*(N j:ℝ)^3) ∧
    ∀ᶠ j in atTop, let q := k j; let σ := stationWriterWidth q b/2; let r := stationReaderWidth q b/2
    6*(q.s:ℝ)^2/(N j:ℝ)^2 ≤ min 1 d ∧ (C/2+1)*(b/(N j:ℝ)) < t ∧
      0 < σ ∧ 3*σ < t ∧ 3*σ ≤ b/24 ∧
    ∃ h hR : ℝ → ℝ, pulse h σ ∧ StationPulseBounds h σ M₀ ∧
      pulse hR r ∧ StationPulseBounds hR r M₀ := by
  let R := G + 1 + M*(2*m)^2
  have hmPos : 0 < m := zero_lt_one.trans_le hm
  have hFrame : 0 < M*(2*m)^2 := by positivity
  have hR : G < R := by
    dsimp only [R]
    linarith only [hFrame]
  have hRone : 1 ≤ R := by
    dsimp only [R]
    linarith only [hG, hFrame]
  have hSquare : M*(2*m)^2 ≤ R^2 := calc
    _ ≤ R := by
      dsimp only [R]
      linarith only [hG]
    _ ≤ R^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (zero_le_one.trans hRone) hRone
  obtain ⟨n, hn, hGap⟩ := stationGapLevel_exists R hκ
  obtain ⟨pulseBound, _, pulseExists⟩ := stationPulse_exists
  let density := max (40*ρ) γ
  let rate := max (stationPhysicalWriterRate R n) (stationPhysicalReaderRate R n)
  let M₀ := max (max 1 pulseBound) (max density rate)
  have hM₀ : 1 ≤ M₀ := (le_max_left 1 pulseBound).trans (le_max_left _ _)
  have hPulseBound : pulseBound ≤ M₀ := (le_max_right 1 pulseBound).trans (le_max_left _ _)
  have hDensity : density ≤ M₀ := (le_max_left density rate).trans (le_max_right _ _)
  have hRate : rate ≤ M₀ := (le_max_right density rate).trans (le_max_right _ _)
  have pulseAt (a : ℝ) (ha : 0 < a) : ∃ h, pulse h a ∧ StationPulseBounds h a M₀ := by
    obtain ⟨h, hPulse, hBounds⟩ := pulseExists a ha
    have hBound : pulseBound/a ≤ M₀/a := div_le_div_of_nonneg_right hPulseBound ha.le
    exact ⟨h, hPulse, fun x => (hBounds.1 x).trans hBound, hBounds.2.trans hBound⟩
  obtain ⟨hFive, Creg, _, N, k, ⟨E⟩, hN, hBands, hCounts, hCap⟩ := station_register n hn hρ hγ 17
  let C₀ := max M₀ (max Creg (n:ℝ))
  refine ⟨hFive, R, hR, hSquare, n, hn, hGap, M₀, hM₀,
    (le_max_left _ _).trans hDensity, (le_max_right _ _).trans hDensity,
    (le_max_left _ _).trans hRate, (le_max_right _ _).trans hRate,
    C₀, le_max_left _ _, N, k, E, hN, hBands, ?_, ?_⟩
  · intro j
    obtain ⟨hLevel, hStart, _, _, hRowLo, hRowHi, hColLo, hColHi⟩ := hCounts j
    exact ⟨hLevel, hStart, hRowLo, hRowHi, hColLo, hColHi⟩
  · intro C hC
    have hReg : Creg ≤ C := (le_max_left Creg (n:ℝ)).trans ((le_max_right _ _).trans hC)
    have hLevel : (n:ℝ) ≤ C := (le_max_right Creg (n:ℝ)).trans ((le_max_right _ _).trans hC)
    refine ⟨hLevel, hCap C hReg, ?_⟩
    have hWindow : 0 < min t (b/24) := lt_min ht (by positivity)
    filter_upwards [stationReserved_eventually (C := C) hN k hd hb hWindow] with j hj
    obtain ⟨hSmall, hAdvance, hWriter, hWidth⟩ := hj
    have hNpos : 0 < N j := (by decide : 0 < 17).trans_le (hCounts j).2.1
    have hReader := half_pos (stationReaderWidth_pos (k j) hb hNpos)
    obtain ⟨h, hp, hbnd⟩ := pulseAt _ hWriter
    obtain ⟨hR, hpR, hbndR⟩ := pulseAt _ hReader
    exact ⟨hSmall, hAdvance.trans_le (min_le_left _ _), hWriter,
      hWidth.trans_le (min_le_left _ _), (hWidth.trans_le (min_le_right _ _)).le,
      h, hR, hp, hbnd, hpR, hbndR⟩

end QG.Scalar.Measurements.Stations
