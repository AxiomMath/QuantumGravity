import QG.Scalar.Measurements.Stations.Cells.StationRadialAdvanced
import QG.Scalar.Measurements.Stations.Cells.StationRadialBootstrap
import QG.Scalar.Measurements.Stations.Cells.StationRadialClassical

/-! Positive-radius and axis regularity for the free integral of an effective source. -/

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- The free integral of an effective source with continuous time jets gives a
classical wave and identifies its incoming derivative on the positive-radius strip. -/
theorem stationColumnFree (n : ℕ) {l b : ℝ} (hl : l < b)
    {h : ℝ × ℝ → ℝ} (hh : StationRadialData 2 h) :
    let R := b-l+1
    let P := stationRadialLegendre n
    let Y := stationRadialIntegral P R R 0 h
    let U := stationRadialIngoing P R h
    let T := stationRadialOdd Y
    (∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → h p = 0) →
    (∀ x : ℝ, ContDiff ℝ 2 (fun s => Y (s,x))) →
    (∀ j ≤ 2, Continuous (stationWaveTime Y j) ∧
      stationWaveTime Y j = stationRadialIntegral P R R 0 (stationWaveTime h j)) →
    (∀ p : ℝ × ℝ, l ≤ p.1 → p.2 ≤ b-l → 0 < p.2 →
      ContDiffAt ℝ 2 T p ∧
      stationWaveResidual (fun z => (n:ℝ)*(n+1)/z.2^2) T p = h p ∧
      fderiv ℝ T p (0,1) - fderiv ℝ T p (1,0) = -2 * U p) ∧
    (∀ s ≥ l, ContDiffAt ℝ 1 T (s,0) ∧ T (s,0) = 0) ∧
    ∀ p : ℝ × ℝ, l ≤ p.1 → b ≤ p.1+p.2 → 0 ≤ p.2 → T p = 0 := by
  intro R P Y U T hStop hTime hComm
  let a := (n:ℝ)*(n+1)
  let Z (j : ℕ) := stationRadialIngoing P R (stationWaveTime h j)
  let O := Ioi (b-R) ×ˢ Ioo 0 R
  obtain ⟨hP, hP₀, hODE⟩ := stationRadialLegendre_ode n
  have hD : Continuous (deriv P) := (contDiff_infty_iff_deriv.mp hP).2.continuous
  have hR : 0 < R := by unfold R; linarith
  have ht (s : ℝ) (hs : l ≤ s) : b-R < s := by unfold R; linarith only [hs]
  have ho : IsOpen O := isOpen_Ioi.prod isOpen_Ioo
  have hx (p : ℝ × ℝ) (hp : p ∈ O) : 0 < p.2 := hp.2.1
  have hY (j : ℕ) (hj : j ≤ 2) : Continuous (stationWaveTime Y j) := (hComm j hj).1
  have hZ (j : ℕ) (hj : j ≤ 1) : ContinuousOn (Z j) (univ ×ˢ Ici 0) := by
    obtain ⟨hc, hk⟩ := hh.jets j (by omega)
    exact stationRadialIngoing_continuous hR hD hc hk
  have hZOn (j : ℕ) (hj : j ≤ 1) : ContinuousOn (Z j) O :=
    (hZ j hj).mono fun p hp => ⟨mem_univ _, (hx p hp).le⟩
  have hTZ (p : ℝ × ℝ) (hp : p ∈ O) :
      HasDerivAt (fun s => Z 0 (s,p.2)) (Z 1 p) p.1 := by
    obtain ⟨hc, hk⟩ := hh.jets 0 (by decide)
    obtain ⟨hc', hk'⟩ := hh.jets 1 (by decide)
    exact stationRadialIngoing_deriv hR hD hc hk hc' hk' (hh.derivative 0 (by decide))
      p.1 p.2 (hx p hp).le
  have hMove (j : ℕ) (hj : j ≤ 1) (p : ℝ × ℝ) (hp : p ∈ O) := by
    obtain ⟨hc, hk⟩ := hh.jets j (by omega)
    have hm := stationRadialMoves hP hP₀ hODE hR hc hk
      (hh.future hStop j (by omega)) hp.1 hp.2.1 hp.2.2
    rw [← (hComm j (by omega)).2] at hm
    exact hm
  have hTY (j : ℕ) (hj : j ≤ 1) (p : ℝ × ℝ) :
      HasDerivAt (fun s => stationWaveTime Y j (s,p.2)) (stationWaveTime Y (j+1) p) p.1 :=
    stationRadialIntegral_deriv (d := 2) hTime j (by omega) p.1 p.2
  have hFirst (k j : ℕ) (hj : j ≤ 1)
      (hTimeJet : ContDiffOn ℝ (↑k : WithTop ℕ∞) (stationWaveTime Y (j+1)) O)
      (hIncoming : ContDiffOn ℝ (↑k : WithTop ℕ∞) (Z j) O) :=
    stationRadialDirections ho (-1) hTimeJet (contDiffOn_const.mul hIncoming)
      (fun p _ => hTY j hj p) (fun p hp => (hMove j hj p hp).1)
  have hFirstContinuous (j : ℕ) (hj : j ≤ 1) :=
    hFirst 0 j hj (contDiffOn_zero.mpr (hY (j+1) (by omega)).continuousOn)
      (contDiffOn_zero.mpr (hZOn j hj))
  have hPot : ContinuousOn (fun p : ℝ × ℝ => a/p.2^2) O :=
    continuousOn_const.div (continuous_snd.continuousOn.pow 2)
      (fun p hp => pow_ne_zero _ (hx p hp).ne')
  have hSource : ContinuousOn (stationWaveTime h 0) O := (hh.jets 0 (by decide)).1.continuousOn
  have hSecond := stationRadialDirections (n := 0) ho 1
    (contDiffOn_zero.mpr (hZOn 1 le_rfl))
    (contDiffOn_zero.mpr ((hSource.sub (hPot.mul (hY 0 (by decide)).continuousOn)).div_const 2))
    hTZ (fun p hp => (hMove 0 (by decide) p hp).2)
  have hReg : ContDiffOn ℝ 2 Y O := by
    rw [← stationWaveTime_zero Y]
    exact (hFirst 1 0 (by decide) (hFirstContinuous 1 le_rfl).1 hSecond.1).1
  have hX (j : ℕ) (hj : j ≤ 1) (p : ℝ × ℝ) (hp : p ∈ O) :
      HasDerivAt (fun r => stationWaveTime Y j (p.1,r))
        (stationWaveTime Y (j+1) p - 2*Z j p) p.2 := by
    have hRadial := (hFirstContinuous j hj).2 p hp
    rwa [show -2*Z j p - -1*stationWaveTime Y (j+1) p =
      stationWaveTime Y (j+1) p - 2*Z j p by ring] at hRadial
  have hV (j : ℕ) (hj : j ≤ 0) (p : ℝ × ℝ) (hp : p ∈ O) :
      HasDerivAt (fun r => Z j (p.1,r))
        ((stationWaveTime h j p - a/p.2^2 * stationWaveTime Y j p)/2 - Z (j+1) p) p.2 := by
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa only [one_mul, Pi.sub_apply, Pi.mul_apply, Nat.zero_add] using hSecond.2 p hp
  have hAxis (j : ℕ) (hj : j ≤ 2) (s : ℝ) : stationWaveTime Y j (s,0) = 0 := by
    rw [(hComm j hj).2]
    simp [stationRadialIntegral, stationRadialRadius, min_eq_left hR.le]
  have hZZero : Z 0 = U := by simp only [Z, U, stationWaveTime_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hr hpos
    have hpO : p ∈ O := ⟨ht _ hp, hpos, hr.trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
    have hGerm := stationRadialOdd_germ Y p hpos
    have hYAt := hReg.contDiffAt (ho.mem_nhds hpO)
    refine ⟨hYAt.congr_of_eventuallyEq hGerm, ?_, ?_⟩
    · simpa only [add_zero] using
        stationRadialClassical ho hx (q := fun _ => 0) (f := h) (by simp) hX hV p hpO
    · have hDiff := hYAt.differentiableAt (by decide)
      have hRadial := (hX 0 (by decide) p hpO).deriv
      have hTemporal := (hTY 0 (by decide) p).deriv
      simp only [stationWaveTime_zero, hZZero] at hRadial hTemporal
      change radialSliceDeriv Y p = _ at hRadial
      change angularSliceDeriv Y p = _ at hTemporal
      change fderiv ℝ (stationRadialOdd Y) p (0,1) -
        fderiv ℝ (stationRadialOdd Y) p (1,0) = _
      rw [hGerm.fderiv_eq, ← radialSliceDeriv_eq hDiff, ← angularSliceDeriv_eq hDiff,
        hRadial, hTemporal]
      ring
  · intro s hs
    have hY₀ : Continuous Y := by simpa only [stationWaveTime_zero] using hY 0 (by decide)
    have hY₁ := (hY 1 (by decide)).continuousOn (s := univ ×ˢ Ici 0)
    have hAxis₀ (t : ℝ) : Y (t,0) = 0 := by
      simpa only [stationWaveTime_zero] using hAxis 0 (by decide) t
    refine ⟨stationRadialOdd_axis hR hY₀.continuousOn hY₁
      (hY₁.sub ((continuousOn_const (c := (2 : ℝ))).mul (hZ 0 (by decide))))
      (fun t => ⟨hAxis₀ t, hAxis 1 (by decide) t⟩) ?_ ?_ s (ht s hs), ?_⟩
    · intro t x _
      simpa only [stationWaveTime_zero] using hTY 0 (by decide) (t,x)
    · intro t x ht' hx' hr
      simpa only [stationWaveTime_zero, Pi.sub_apply, Pi.mul_apply, Nat.zero_add] using hX 0 (by decide) (t,x) ⟨ht', hx', hr⟩
    · exact (ite_eq_left le_rfl).trans (hAxis₀ s)
  · intro p hp hsum hr
    rw [show T p = Y p from ite_eq_left hr]
    apply stationRadialIntegral_support hR hR h hStop
    rw [stationRadialRadius, max_eq_right (le_min hr hR.le), ← min_add_add_left]
    exact le_min hsum (by linarith only [ht _ hp])

end QG.Scalar.Measurements.Stations
