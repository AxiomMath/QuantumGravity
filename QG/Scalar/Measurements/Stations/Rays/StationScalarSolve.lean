import QG.Scalar.Measurements.Stations.Waves.StationWaveConstruct

/-! Classical scalar tests with a prescribed trace on the closed cone. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-- Solve the scalar characteristic problem for a smooth profile vanishing near the tip. -/
theorem stationScalarSolve (n : ℕ) {b : ℝ} (hb : 0 < b)
    {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hΩ : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {q V : ℝ × ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q Ω)
    (heq : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      V p = (n:ℝ)*(n+1)/p.2^2 + q p)
    {G : ℝ → ℝ} (hg : ContDiff ℝ ∞ G)
    (hs : ∃ e > (0:ℝ), ∀ x : ℝ, x < e → G x = 0) :
    ∃ T : ℝ × ℝ → ℝ, StationWaveField b 0 0 V T (fun _ r => T (b-r,r)) ∧
      ∀ r ∈ Icc 0 b, T (b-r,r) = G r := by
  obtain ⟨e, he, hG⟩ := hs
  obtain ⟨χ, _, _, _, hχ, hExtend⟩ := stationWavePatch ho hΩ
  let qExt (p : ℝ × ℝ) := χ p * q p
  let VExt (p : ℝ × ℝ) := (n:ℝ)*(n+1)/p.2^2 + qExt p
  obtain ⟨hqExt, hqCompact⟩ := hExtend q hq
  have hVExt (p : ℝ × ℝ) (hp : 0 < p.2) : ContDiffAt ℝ ∞ VExt p := by
    have hPole : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (n:ℝ)*(n+1)/z.2^2) p :=
      contDiffAt_const.div (contDiffAt_snd.pow 2) (pow_ne_zero 2 hp.ne')
    exact hPole.add hqExt.contDiffAt
  obtain ⟨W, g, hW, hgSmooth, hWAxis, hOff, hWTrace, hVanishing, hResidual⟩ :=
    stationWaveTaylor (b := b) (d := 0) (V := VExt) (F := fun _ => G)
      he hVExt (fun _ _ => hg) (fun _ _ => hG) (fun j hj => (Nat.not_lt_zero j hj).elim)
  obtain ⟨ψ, hψSmooth, hψCompact, _, hψ, _⟩ :=
    stationWavePatch (b := b) (l := -1) isOpen_univ (fun _ _ _ _ => mem_univ _)
  let f (p : ℝ × ℝ) := ψ p * stationCellPhysicalSource b g p
  have hf : ContDiff ℝ (↑(0+2 : ℕ) : WithTop ℕ∞) f :=
    (hψSmooth.of_le (by simp)).mul (stationCellZeroTime_joint hgSmooth hVanishing).2
  have hfAxis (p : ℝ × ℝ) (hp : p.2 < 0) : f p = 0 := by
    simp [f, stationCellPhysicalSource, stationCellZeroTime, hOff (p.1+p.2,p.2) (hp.trans he)]
  have hfFuture (p : ℝ × ℝ) (hp : b ≤ p.1+p.2) : f p = 0 := by
    simp [f, stationCellPhysicalSource, stationCellZeroTime, not_lt.mpr hp]
  obtain ⟨Z, hZ, hZAxis, hZTrace⟩ :=
    stationRadialAdvanced (l := -1) (b := b) (d := 0) (q := qExt) n
      (by linarith only [hb]) hf hψCompact.mul_right
      (hqExt.of_le (by simp)) hqCompact hfAxis hfFuture
  let T (p : ℝ × ℝ) := W p - Z p
  have hField : StationWaveField b 0 0 VExt T (fun _ => G) := by
    refine stationWaveField_of_advanced (l := -1) (by norm_num) hW hWAxis
      (fun x _ i hi => hWTrace i hi x) (fun p _ _ hr => (hVExt p hr).of_le (by simp))
      ?_ ?_ ?_ ?_
    · intro p hp hbp hr
      exact (hZ p hp.le (by linarith only [hp, hbp]) hr).1
    · intro p hp hbp hr
      have hψp : ψ p = 1 := (hψ p hp.le hbp.le hr.le).eq_of_nhds
      calc
        stationWaveResidual VExt Z p = f p := (hZ p hp.le (by linarith only [hp, hbp]) hr).2
        _ = stationWaveResidual VExt W p := by
          rw [hResidual]
          simp [f, hψp, stationCellPhysicalSource, stationCellZeroTime, hbp, stationCellShear]
    · intro s hs i hi
      exact hZAxis s (by linarith only [hs.1]) i (by omega)
    · intro x hx i hi
      have hxB : x ≤ b := by simpa only [sub_zero] using hx.2
      exact hZTrace (b-x,x) (by dsimp; linarith only [hxB]) (by simp) hx.1.le i (by omega)
  refine ⟨T, ⟨hField.regular, ?_, hField.axis, ?_⟩, ?_⟩
  · intro p hp hbp hr i hi
    have hEq : V p = VExt p := by
      rw [heq p hp hbp hr]
      change _ = _ + χ p * q p
      rw [(hχ p hp hbp hr.le).eq_of_nhds, one_mul]
    simpa only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero, stationWaveResidual, hEq] using
      hField.equation p hp hbp hr i hi
  · intro r _ i hi
    simp only [Nat.eq_zero_of_le_zero hi, stationWaveTime_zero]
  · intro r hr
    rcases hr.1.eq_or_lt with hr₀ | hr₀
    · subst r
      simpa only [sub_zero, stationWaveTime_zero, hG 0 he] using
        (hField.axis b ⟨hb.le, le_rfl⟩ 0 le_rfl).2
    · have hRange : r ∈ Ioc 0 (b-0) := ⟨hr₀, by simpa only [sub_zero] using hr.2⟩
      simpa only [stationWaveTime_zero] using hField.trace r hRange 0 le_rfl

end QG.Scalar.Measurements.Stations
