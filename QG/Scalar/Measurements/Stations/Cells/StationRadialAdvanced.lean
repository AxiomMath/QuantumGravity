import QG.Scalar.Measurements.Stations.Cells.StationRadialClassical
import QG.Scalar.Measurements.Stations.Cells.StationRadialIngoingTime
import QG.Scalar.Measurements.Stations.Cells.StationRadialLegendre

/-! Advanced solution with centrifugal term, regular axis and zero future. -/

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- On the strip of the physical cone a compact regular potential and
compact interior forcing produce a classical advanced solution. The
construction uses a fixed harmonic. The energy estimate is separate. -/
theorem stationRadialAdvanced (n : ℕ) {l b : ℝ} (hl : l < b) {d : ℕ}
    {f q : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (↑(d+2) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (hq : ContDiff ℝ (↑(d+2) : WithTop ℕ∞) q) (hqc : HasCompactSupport q)
    (hn : ∀ p : ℝ × ℝ, p.2 < 0 → f p = 0)
    (hs : ∀ p : ℝ × ℝ, b ≤ p.1+p.2 → f p = 0) :
    ∃ Z : ℝ × ℝ → ℝ,
      (∀ p : ℝ × ℝ, l ≤ p.1 → p.2 ≤ b-l → 0 < p.2 →
        ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Z p ∧
        stationWaveResidual (fun z => (n:ℝ)*(n+1)/z.2^2 + q z) Z p = f p) ∧
      (∀ s ≥ l, ∀ j ≤ d+1,
        ContDiffAt ℝ 1 (stationWaveTime Z j) (s,0) ∧ stationWaveTime Z j (s,0) = 0) ∧
      ∀ p : ℝ × ℝ, l ≤ p.1 → b ≤ p.1+p.2 → 0 ≤ p.2 → ∀ j ≤ d+2,
        stationWaveTime Z j p = 0 := by
  let R := b-l+1
  let P := stationRadialLegendre n
  let a := (n:ℝ)*(n+1)
  obtain ⟨hP,h₀,hODE⟩ := stationRadialLegendre_ode n
  have hD : Continuous (deriv P) := (contDiff_infty_iff_deriv.mp hP).2.continuous
  have hR : 0 < R := by unfold R; linarith
  have ht (s : ℝ) (hs : l ≤ s) : b-R < s := by unfold R; linarith only [hs]
  have hStop (p : ℝ × ℝ) (hp : b ≤ p.1 + stationRadialRadius R p.2) : f p = 0 := by
    rcases lt_or_ge p.2 0 with hx | hx
    · exact hn _ hx
    · exact hs p (hp.trans (add_le_add_right (max_le hx (min_le_left _ _)) _))
  obtain ⟨h,hh,hEq,hFuture,hTime,hComm⟩ := stationRadialSolve hP.continuous hR hR
    (stationRadialData_smooth hf hfc) (stationRadialData_smooth hq hqc) hStop
  let Y := stationRadialIntegral P R R 0 h
  let U (i : ℕ) := stationRadialIngoing P R (stationWaveTime h i)
  let O := Ioi (b-R) ×ˢ Ioo 0 R
  have ho : IsOpen O := isOpen_Ioi.prod isOpen_Ioo
  have hx (p) (hp : p ∈ O) : 0 < p.2 := hp.2.1
  have hY (j) (hj : j ≤ d+2) : Continuous (stationWaveTime Y j) := (hComm j hj).1
  have hU (j) (hj : j ≤ d+1) : ContinuousOn (U j) (univ ×ˢ Ici 0) := by
    obtain ⟨hc,hk⟩ := hh.jets j (by omega)
    exact stationRadialIngoing_continuous hR hD hc hk
  have hTU (j) (hj : j ≤ d) (p) (hp : p ∈ O) :
      HasDerivAt (fun s => U j (s,p.2)) (U (j+1) p) p.1 := by
    obtain ⟨hc,hk⟩ := hh.jets j (by omega)
    obtain ⟨hc',hk'⟩ := hh.jets (j+1) (by omega)
    exact stationRadialIngoing_deriv hR hD hc hk hc' hk' (hh.derivative j (by omega))
      p.1 p.2 (hx p hp).le
  have hMove (j) (hj : j ≤ d+1) (p) (hp : p ∈ O) := by
    obtain ⟨hc,hk⟩ := hh.jets j (by omega)
    have hm := stationRadialMoves hP h₀ hODE hR hc hk
      (hh.future hFuture j (by omega)) hp.1 hp.2.1 hp.2.2
    rw [← (hComm j (by omega)).2] at hm
    exact hm
  obtain ⟨hReg,hX,hV⟩ := stationRadialBootstrap ho hx (a := a) (Z := U) hf hq hEq hTime hY
    (fun j hj => (hU j hj).mono fun p hp => ⟨mem_univ _,(hx p hp).le⟩)
    hTU (fun j hj p hp => (hMove j hj p hp).1)
    (fun j hj p hp => (hMove j (by omega) p hp).2)
  have hAxis (j) (hj : j ≤ d+2) (s : ℝ) : stationWaveTime Y j (s,0) = 0 := by
    unfold Y
    rw [(hComm j hj).2]
    simp [stationRadialIntegral,stationRadialRadius,min_eq_left hR.le]
  refine ⟨stationRadialOdd Y,?_,?_,?_⟩
  · intro p hp hr hp₀
    have hpO : p ∈ O := ⟨ht _ hp,hp₀,hr.trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
    exact ⟨(hReg.contDiffAt (ho.mem_nhds hpO)).congr_of_eventuallyEq
      (stationRadialOdd_germ Y _ hp₀),stationRadialClassical ho hx hEq hX hV p hpO⟩
  · intro s hs j hj
    rw [stationRadialOdd_time]
    have hc := (hY (j+1) (by omega)).continuousOn (s := univ ×ˢ Ici 0)
    refine ⟨stationRadialOdd_axis hR (hY j (by omega)).continuousOn hc
      (hc.sub (continuousOn_const.mul (hU j hj))) (fun t => ⟨hAxis j (by omega) t,
        hAxis (j+1) (by omega) t⟩)
      (fun t x _ => stationRadialIntegral_deriv hTime j (by omega) t x)
      (fun t x ht' hx' hr => hX j hj (t,x) ⟨ht',hx',hr⟩) s (ht _ hs),?_⟩
    exact (ite_eq_left le_rfl).trans (hAxis j (by omega) s)
  · intro p hp hsum hr j hj
    rw [stationRadialOdd_time,stationRadialOdd,ite_eq_left hr]
    unfold Y
    rw [(hComm j hj).2]
    apply stationRadialIntegral_support hR hR _ (hh.future hFuture j hj)
    rw [stationRadialRadius,max_eq_right (le_min hr hR.le),← min_add_add_left]
    exact le_min hsum (by linarith only [ht _ hp])

end QG.Scalar.Measurements.Stations
