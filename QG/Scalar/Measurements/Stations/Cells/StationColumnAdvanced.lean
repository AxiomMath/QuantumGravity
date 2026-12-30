import QG.Scalar.Measurements.Stations.Cells.StationColumnEntry
import QG.Scalar.Measurements.Stations.Cells.StationColumnSolve
import QG.Scalar.Measurements.Stations.Cells.StationColumnFree

/-! The classical advanced solution for the two coupled polar components. -/

noncomputable section

open Matrix
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationColumnAdvanced (n : ℕ) {l b : ℝ} (hl : l < b)
    {f : Fin 2 → ℝ × ℝ → ℝ} {A Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i) ∧ HasCompactSupport (f i))
    (hA : ∀ i j, ContDiff ℝ 2 (fun p => A p i j) ∧ HasCompactSupport (fun p => A p i j))
    (hQ : ∀ i j, ContDiff ℝ 2 (fun p => Q p i j) ∧ HasCompactSupport (fun p => Q p i j))
    (hn : ∀ i, ∀ p : ℝ × ℝ, p.2 < 0 → f i p = 0)
    (hs : ∀ i, ∀ p : ℝ × ℝ, b ≤ p.1+p.2 → f i p = 0) :
    let V := fun p : ℝ × ℝ => ((n:ℝ)*(n+1)/p.2^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Q p
    ∃ Z : ℝ × ℝ → Fin 2 → ℝ,
      (∀ p : ℝ × ℝ, l ≤ p.1 → p.2 ≤ b-l → 0 < p.2 →
        ContDiffAt ℝ 2 Z p ∧ ∀ i, stationPolarOperator A V Z p i = f i p) ∧
      (∀ s ≥ l, ContDiffAt ℝ 1 Z (s,0) ∧ Z (s,0) = 0) ∧
      ∀ p : ℝ × ℝ, l ≤ p.1 → b ≤ p.1+p.2 → 0 ≤ p.2 → Z p = 0 := by
  intro V
  let R := b-l+1
  let P := stationRadialLegendre n
  let a (p : ℝ × ℝ) := (n:ℝ)*(n+1)/p.2^2
  let r (i j : Fin 2) (p : ℝ × ℝ) := -4 * A p i j
  have hP : ContDiff ℝ ∞ P := (stationRadialLegendre_ode n).1
  have hP' : Continuous (deriv P) := (contDiff_infty_iff_deriv.mp hP).2.continuous
  have hR : 0 < R := by unfold R; linarith
  have hStop (i : Fin 2) (p : ℝ × ℝ) (hp : b ≤ p.1 + stationRadialRadius R p.2) : f i p = 0 := by
    rcases lt_or_ge p.2 0 with hx | hx
    · exact hn i p hx
    · exact hs i p (hp.trans (add_le_add_right (max_le hx (min_le_left _ _)) _))
  have hr (i j : Fin 2) : StationRadialData 2 (r i j) :=
    stationRadialData_smooth (contDiff_const.mul (hA i j).1) (hA i j).2.mul_left
  obtain ⟨h,hh,hEq,hFuture,hTime,hComm⟩ := stationColumnSolve hP.continuous hP' hR
    (fun i => stationRadialData_smooth (hf i).1 (hf i).2)
    (fun i j => stationRadialData_smooth (hQ i j).1 (hQ i j).2) hr hStop
  let Y (i : Fin 2) := stationRadialIntegral P R R 0 (h i)
  let U (i : Fin 2) := stationRadialIngoing P R (h i)
  let Z (p : ℝ × ℝ) (i : Fin 2) := stationRadialOdd (Y i) p
  have hFree (i : Fin 2) := stationColumnFree n hl (hh i) (hFuture i) (hTime i) (hComm i)
  have hPotential (p : ℝ × ℝ) (i : Fin 2) :
      (∑ j, V p i j * Z p j) = a p * Z p i + ∑ j, Q p i j * Z p j := by
    rw [← Matrix.mulVec_apply_eq_sum,← Matrix.mulVec_apply_eq_sum]
    simp only [V,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,a]
  refine ⟨Z,?_,?_,?_⟩
  · intro p hp hx hx₀
    have hComp (i : Fin 2) := (hFree i).1 p hp hx hx₀
    have hZ : ContDiffAt ℝ 2 Z p := contDiffAt_pi.mpr fun i => (hComp i).1
    have hClip : stationRadialRadius R p.2 = p.2 :=
      by rw [stationRadialRadius,min_eq_left (by dsimp [R]; linarith),max_eq_right hx₀.le]
    have hValue (j : Fin 2) : Z p j = Y j p := by
      simp only [Z,stationRadialOdd,ite_eq_left hx₀.le]
    have hIncoming (j : Fin 2) :
        fderiv ℝ (fun z => Z z j) p (0,1) - fderiv ℝ (fun z => Z z j) p (1,0) =
          -2 * U j p := (hComp j).2.2
    refine ⟨hZ,fun i => ?_⟩
    have hResidual :
        stationWaveResidual 0 (fun z => Z z i) p + a p * Z p i = h i p := by
      simpa only [stationWaveResidual,Pi.zero_apply,zero_mul,add_zero,a] using (hComp i).2.1
    have hConnection :
        (∑ j, 2 * (A p i j * (-2 * U j p))) = ∑ j, r i j p * U j p := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [r]
      ring
    have heq : h i p = f i p - ∑ j, (Q p i j * Y j p + r i j p * U j p) := by
      simpa only [hClip,Prod.eta,Y,U] using hEq i p
    rw [stationColumnEntry A V hZ i,Finset.sum_add_distrib,hPotential]
    simp only [hIncoming,hConnection]
    rw [show stationWaveResidual 0 (fun z => Z z i) p +
        ((∑ j, r i j p * U j p) + (a p * Z p i + ∑ j, Q p i j * Z p j)) =
        (stationWaveResidual 0 (fun z => Z z i) p + a p * Z p i) +
        ((∑ j, Q p i j * Z p j) + ∑ j, r i j p * U j p) by ring,
      hResidual,← Finset.sum_add_distrib]
    simp only [hValue]
    linarith only [heq]
  · intro s hs
    refine ⟨contDiffAt_pi.mpr fun i => ((hFree i).2.1 s hs).1,?_⟩
    funext i
    exact ((hFree i).2.1 s hs).2
  · intro p hp hs hx
    funext i
    exact (hFree i).2.2 p hp hs hx

end QG.Scalar.Measurements.Stations
