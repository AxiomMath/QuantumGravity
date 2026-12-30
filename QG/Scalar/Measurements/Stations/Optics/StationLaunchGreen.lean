import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux
import QG.Scalar.Measurements.Stations.Waves.StationWaveDifference
import QG.Scalar.Measurements.Stations.Cells.StationCellWaveLift

/-! The physical compact launch residual pairs with the characteristic probe. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel.Null
open scoped ContDiff Topology Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationWaveResidual_sub from QG.Scalar.Measurements.Stations.Waves.StationWaveDifference

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem launchResidual_zero {V W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hW : W =ᶠ[𝓝 p] 0) : stationWaveResidual V W p = 0 := by
  have ht : (fun s => W (s,p.2)) =ᶠ[𝓝 p.1] fun _ => 0 :=
    hW.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hx : (fun x => W (p.1,x)) =ᶠ[𝓝 p.2] fun _ => 0 :=
    hW.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hTime : angularSliceDeriv (angularSliceDeriv W) p = 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, angularSliceDeriv, deriv_const', deriv_const] using
      ht.iteratedDeriv_eq 2
  have hRadius : radialSliceDeriv (radialSliceDeriv W) p = 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, radialSliceDeriv, deriv_const', deriv_const] using
      hx.iteratedDeriv_eq 2
  have hValue : W p = 0 := hW.eq_of_nhds
  simp only [stationWaveResidual, hTime, hRadius, hValue, mul_zero, sub_self, add_zero]

/-- The closed-cone residual of the launch gives the null Wronskian with
any homogeneous probe on the same cone. -/
theorem stationLaunchGreen {a l b t : ℝ} (hta : t ≤ a) (ha : a < l) (hl : l < b)
    {u v : ℝ × ℝ → ℝ} {m : ModeIndex} {Y Z W f : ℝ × ℝ → ℝ}
    {d : ℕ} {F k : ℕ → ℝ → ℝ}
    (hY : StationWaveField b t d (stationWavePotential id u v m) Y F)
    (hZ : StationWaveField b t 0 (stationWavePotential id u v m) Z k)
    (hW : ContDiff ℝ ∞ W)
    (hS : ∀ p ∈ tsupport W, a < p.1 ∧ p.1 < l ∧ 0 < p.2)
    (hTW : ∀ x, W (b-x,x) = F 0 x)
    (hf : ContDiff ℝ 1 f)
    (hDef : ∀ p : ℝ × ℝ, f p = if p.1+p.2 ≤ b then
      stationWaveResidual (stationWavePotential id u v m) W p else 0) :
    (∫ s in a..l, ∫ x in (0:ℝ)..(b-a), Z (s,x) * f (s,x)) =
      ∫ x in (0:ℝ)..(b-a), F 0 x * deriv (k 0) x - deriv (F 0) x * k 0 x := by
  let V := stationWavePotential id u v m
  let U (p : ℝ × ℝ) := W p - Y p
  have hEq {j : ℕ} {A : ℝ × ℝ → ℝ} {G : ℕ → ℝ → ℝ} (h : StationWaveField b t j V A G)
      (p : ℝ × ℝ) (ht : a ≤ p.1) (hb : p.1+p.2 ≤ b) (hx : 0 < p.2) :
      ContDiffAt ℝ 2 A p ∧ stationWaveResidual V A p = 0 := by
    refine ⟨(h.regular p (hta.trans ht) hb hx).of_le
      (by exact_mod_cast (show 2 ≤ j+2 by omega)), ?_⟩
    simpa only [stationWaveTime_zero] using h.equation p (hta.trans ht) hb hx 0 (Nat.zero_le _)
  have hAxis {j : ℕ} {A : ℝ × ℝ → ℝ} {G : ℕ → ℝ → ℝ} (h : StationWaveField b t j V A G)
      (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 1 A (s,0) ∧ A (s,0) = 0 := by
    simpa only [stationWaveTime_zero] using h.axis s ⟨hta.trans hs.1,hs.2⟩ 0 (Nat.zero_le _)
  have hU : StationWaveAdvancedField a b V U f := by
    constructor
    · intro p ht hb hx
      obtain ⟨hy,hyEq⟩ := hEq hY p ht hb hx
      have hw : ContDiffAt ℝ 2 W p := hW.contDiffAt.of_le (by simp)
      refine ⟨hw.sub hy, ?_⟩
      rw [show stationWaveResidual V U p =
        stationWaveResidual V W p - stationWaveResidual V Y p from
          stationWaveResidual_sub hw hy, hyEq, sub_zero, hDef p, ite_eq_left hb]
    · intro s hs
      obtain ⟨hy,hy₀⟩ := hAxis hY s hs
      have hw₀ : W (s,0) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl (0:ℝ)) (hS (s,0) h).2.2
      exact ⟨(hW.contDiffAt.of_le (by simp)).sub hy, by simp only [U,hw₀,hy₀,sub_self]⟩
    · intro x hx
      have hx' : x ∈ Ioc 0 (b-t) := ⟨hx.1,hx.2.trans (sub_le_sub_left hta b)⟩
      have hy : Y (b-x,x) = F 0 x := by
        simpa only [stationWaveTime_zero] using hY.trace x hx' 0 (Nat.zero_le _)
      simp only [U,hTW,hy,sub_self]
  have hfSupport : tsupport f ⊆ tsupport W ∩ {p : ℝ × ℝ | p.1+p.2 ≤ b} := by
    apply closure_minimal _ ((isClosed_tsupport W).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    intro p hp
    have hb : p.1+p.2 ≤ b := by
      by_contra h
      exact hp ((hDef p).trans (ite_eq_right h))
    refine ⟨?_,hb⟩
    by_contra h
    exact hp ((hDef p).trans ((ite_eq_left hb).trans
      (launchResidual_zero (notMem_tsupport_iff_eventuallyEq.mp h))))
  have hMixed := stationWaveMixedFlux_closed (g := 0) ha hl hU (hEq hZ) (hAxis hZ)
    hf contDiff_const (by
      intro p hp
      have hp' : p ∈ tsupport f := by simpa only [tsupport_zero, union_empty] using hp
      obtain ⟨hw,hb⟩ := hfSupport hp'
      obtain ⟨ht,hl',hx⟩ := hS p hw
      exact ⟨ht,hl',hx,hb⟩)
  have hStart (x : ℝ) : (fun s => U (s,x)) =ᶠ[𝓝 a] fun s => -Y (s,x) := by
    have hOut : (a,x) ∉ tsupport W := fun h => (lt_irrefl a) (hS (a,x) h).1
    have hW₀ : W =ᶠ[𝓝 (a,x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hOut
    have hSlice : (fun s => W (s,x)) =ᶠ[𝓝 a] fun _ => 0 :=
      hW₀.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    exact hSlice.mono fun s hs => by
      change W (s,x) = 0 at hs
      simp only [U,hs,zero_sub]
  have hCut : stationWaveAdvancedForm a b U Z = -stationWaveAdvancedForm a b Y Z := by
    unfold stationWaveAdvancedForm
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    have hTime : stationWaveTime U 1 (a,x) = -stationWaveTime Y 1 (a,x) := by
      simpa only [stationWaveTime, iteratedDeriv_one, deriv.fun_neg] using (hStart x).deriv_eq
    change Z (a,x) * stationWaveTime U 1 (a,x) - stationWaveTime Z 1 (a,x) * U (a,x) =
      -(Z (a,x) * stationWaveTime Y 1 (a,x) - stationWaveTime Z 1 (a,x) * Y (a,x))
    rw [hTime, show U (a,x) = -Y (a,x) from (hStart x).eq_of_nhds]
    ring
  rw [hCut] at hMixed
  simp only [Pi.zero_apply, mul_zero, zero_sub, intervalIntegral.integral_neg] at hMixed
  exact (neg_inj.mp hMixed).symm.trans (stationWaveWronskian ⟨hta,ha.trans hl⟩ hY hZ)

end QG.Scalar.Measurements.Stations
