import QG.Scalar.Measurements.Stations.Rays.StationCapEstimate

/-! Zero cap trace forces both initial data of a coupled polar column to vanish. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private columnFDeriv_apply from QG.Scalar.Measurements.Stations.Cells.StationColumnEntry

set_option autoImplicit false

theorem stationColumnQuiet {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    {A Q : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) (hQ : Continuous Q)
    {Y : ℝ × ℝ → Fin 2 → ℝ}
    (hAxis : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 Y (t,0) ∧ Y (t,0) = 0)
    (hWave : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A
        (fun q => ((n:ℝ)*(n+1)/q.2^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Q q) Y p = 0)
    (hCap : ∀ x ∈ Ioo 0 b, Y (b-x,x) = 0) :
    ∀ x ∈ Ioc 0 b, Y (0,x) = 0 ∧ fderiv ℝ Y (0,x) (1,0) = 0 := by
  let a : ℝ := (n:ℝ)*(n+1)
  let V (p : ℝ × ℝ) := (a/p.2^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Q p
  let W := stationCapMass 0 n
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  have hbB : b ≤ B := le_max_right _ _
  have hnReal : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 6 ≤ a := by
    dsimp only [a]
    nlinarith only [hnReal, mul_nonneg (sub_nonneg.mpr hnReal) (sub_nonneg.mpr hnReal)]
  have haPos : 0 < a := by linarith only [ha]
  have hControl : StationWaveControl b 0 B 0 0 0 := by
    constructor
    · intro p ht htx hx
      exact ⟨contDiffAt_const, contDiffAt_const⟩
    · intro p ht htx hx
      have hr : p.2 ≤ b := by linarith only [ht, htx]
      refine ⟨hr.trans hbB, ?_, ?_, ?_⟩
      · simpa using inv_le_one_of_one_le₀ hB
      · simpa using hB
      · intro i hi
        simp [stationWaveTime, zero_le_one.trans hB]
  let S := Icc (0:ℝ) b ×ˢ Icc (0:ℝ) b
  have hBox : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨LA, hLA⟩ := hBox.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨LQ, hLQ⟩ := hBox.exists_bound_of_continuousOn hQ.continuousOn
  let M := max 1 (max (a*LA) LQ)
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨C, hC, hResidual⟩ := stationCapResidual hB hM
  have hPoint (p : ℝ × ℝ) (ht : 0 ≤ p.1) (htx : p.1+p.2 ≤ b) (hx : 0 < p.2) :
      (ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p) ∧
      (∑ i, (stationWaveResidual W (fun q => Y q i) p)^2) ≤
        C * ∑ i, stationWaveDensity W (fun q => Y q i) p := by
    have hp : p ∈ S := ⟨⟨ht, by linarith only [htx, hx]⟩,
      ⟨hx.le, by linarith only [htx, ht]⟩⟩
    have hAP : ‖A p‖ ≤ M/a := by
      apply (le_div_iff₀ haPos).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (hLA p hp) haPos.le).trans
        ((le_max_left (a*LA) LQ).trans (le_max_right 1 _))
    have hVP : ‖V p - (a * (1+p.2^2*(0 : ℝ × ℝ → ℝ) p) / p.2^2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M := by
      have hBound : ‖Q p‖ ≤ M :=
        (hLQ p hp).trans ((le_max_right (a*LA) LQ).trans (le_max_right 1 _))
      simpa [V] using hBound
    obtain ⟨hw, hOne, hDeriv, _, hPolar⟩ := hResidual hControl n p ht htx hx
    obtain ⟨hReg, hEq⟩ := hWave p ht htx hx
    have hWeighted := hPolar ha A V Y hAP hVP hReg hEq
    refine ⟨⟨hw, hOne, hDeriv⟩, ?_⟩
    have hNonneg : 0 ≤ ∑ i : Fin 2, (stationWaveResidual W (fun q => Y q i) p)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (le_mul_of_one_le_left hNonneg ((by norm_num : (1:ℝ) ≤ 6).trans ha)).trans hWeighted
  have hReg (i : Fin 2) (p : ℝ × ℝ) (ht : 0 ≤ p.1) (htx : p.1+p.2 ≤ b) (hx : 0 < p.2) :
      ContDiffAt ℝ 2 (fun q => Y q i) p :=
    contDiffAt_pi.mp (hWave p ht htx hx).1 i
  have hAxisEntry (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 b) :
      ContDiffAt ℝ 1 (fun q => Y q i) (t,0) ∧ Y (t,0) i = 0 :=
    ⟨contDiffAt_pi.mp (hAxis t ht).1 i, congrFun (hAxis t ht).2 i⟩
  have hRate : ∀ s ∈ Ioo 0 b, B⁻¹ ≤ deriv id s ∧ deriv id s ≤ B := by
    intro s hs
    rw [deriv_id]
    exact ⟨inv_le_one_of_one_le₀ hB, hB⟩
  obtain ⟨K, _, hEstimate⟩ := stationCapEstimate hB
  obtain ⟨hCut, hCutToCap, _⟩ :=
    hEstimate (n := n) (X := id) hb hbB hb hC (by omega) hControl
      (strictMono_id.strictMonoOn _) (fun _ _ => contDiffAt_id) rfl rfl hRate
      (fun i q => Y q i) (fun _ _ => 0)
      (fun p ht htx hx => (hPoint p ht htx hx).1) hReg hAxisEntry
      (fun p ht htx hx => (hPoint p ht htx hx).2)
      (fun i s hs => congrFun (hCap s hs) i)
  let E (i : Fin 2) (r : ℝ) := stationWaveDensity W (fun q => Y q i) (0,r)
  have hTotal : (∑ i, ∫ r in (0:ℝ)..b, E i r) ≤ 0 := by
    simpa [E, W] using hCutToCap
  have hMass (r : ℝ) : 1 ≤ W (0,r) := by
    change 1 ≤ 1 + (n:ℝ)*(n+1)*(1+r^2*(0:ℝ)) / r^2
    rw [le_add_iff_nonneg_right]
    positivity
  have hNonneg (i : Fin 2) (r : ℝ) : 0 ≤ E i r := by
    have hW := zero_le_one.trans (hMass r)
    unfold E stationWaveDensity
    positivity
  intro x hx
  have hEntry (i : Fin 2) : Y (0,x) i = 0 ∧ fderiv ℝ Y (0,x) (1,0) i = 0 := by
    have hHalf : x/2 < b := by linarith only [hx.1, hx.2]
    have hContinuous : ContinuousOn (E i) (Icc (x/2) b) := by
      intro r hr
      have hrPos : 0 < r := by linarith only [hx.1, hr.1]
      have htr : (0:ℝ)+r ≤ b := by simpa only [zero_add] using hr.2
      have hWeight := (hPoint (0,r) le_rfl htr hrPos).1.1
      have hSmooth := hReg i (0,r) le_rfl htr hrPos
      exact ((stationWaveCurrent hWeight hSmooth).1.continuousAt.comp
        (f := fun s : ℝ => ((0:ℝ),s))
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    have hSingle : (∫ r in (0:ℝ)..b, E i r) ≤ 0 := by
      apply le_trans _ hTotal
      exact Finset.single_le_sum (f := fun j : Fin 2 => ∫ r in (0:ℝ)..b, E j r)
        (fun j _ => (hCut j).2) (Finset.mem_univ i)
    have hZero : E i x = 0 := by
      refine le_antisymm ?_ (hNonneg i x)
      by_contra! hPos
      have hSmall := intervalIntegral.integral_pos hHalf hContinuous
        (fun r _ => hNonneg i r) ⟨x, ⟨by linarith only [hx.1], hx.2⟩, hPos⟩
      have hLe := intervalIntegral.integral_mono_interval (μ := volume)
        (show 0 ≤ x/2 by linarith only [hx.1]) hHalf.le le_rfl
        (Filter.Eventually.of_forall (hNonneg i)) (hCut i).1
      exact hSmall.not_ge (hLe.trans hSingle)
    have hValue : (Y (0,x) i)^2 ≤ W (0,x) * (Y (0,x) i)^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hMass x) (sq_nonneg (Y (0,x) i))
    have hDifferentiable : DifferentiableAt ℝ Y (0,x) :=
      (hWave (0,x) le_rfl (by simpa only [zero_add] using hx.2) hx.1).1.differentiableAt
        (by decide)
    rw [← columnFDeriv_apply hDifferentiable i, ← angularSliceDeriv_eq
      (differentiableAt_pi.mp hDifferentiable i)]
    unfold E stationWaveDensity at hZero
    constructor <;> nlinarith only [hZero, hValue, sq_nonneg (Y (0,x) i),
      sq_nonneg (angularSliceDeriv (fun q => Y q i) (0,x)),
      sq_nonneg (radialSliceDeriv (fun q => Y q i) (0,x))]
  exact ⟨funext fun i => (hEntry i).1, funext fun i => (hEntry i).2⟩

end QG.Scalar.Measurements.Stations
