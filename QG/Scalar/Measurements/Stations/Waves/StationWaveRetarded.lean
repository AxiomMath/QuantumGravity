import QG.Scalar.Measurements.Stations.Waves.StationWavePatch
import QG.Scalar.Measurements.Stations.Cells.StationRadialAdvanced
import QG.Scalar.Measurements.Stations.Waves.StationWaveQuiet

/-! Time reflection gives a retarded field with zero Cauchy data. -/

open Set Filter QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero stationWaveTime_succ
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationWavePotential_principal from QG.Scalar.Measurements.Stations.Waves.StationWavePotential

set_option autoImplicit false

private def reflectTime (a : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (a-p.1,p.2)
  invFun p := (a-p.1,p.2)
  left_inv p := Prod.ext (sub_sub_cancel a p.1) rfl
  right_inv p := Prod.ext (sub_sub_cancel a p.1) rfl
  continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd

private theorem reflectTime_twice (a : ℝ) (p : ℝ × ℝ) :
    reflectTime a (reflectTime a p) = p :=
  (reflectTime a).left_inv p

private theorem reflectTime_smooth (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (reflectTime a) :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

private theorem reflectTime_jet (a : ℝ) (Z : ℝ × ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) :
    stationWaveTime (Z ∘ reflectTime a) j p =
      (-1 : ℝ)^j • stationWaveTime Z j (reflectTime a p) :=
  congrFun (iteratedDeriv_comp_const_sub j (fun s => Z (s,p.2)) a) p.1

private theorem reflectTime_radial (a : ℝ) (Z : ℝ × ℝ → ℝ) :
    radialSliceDeriv (Z ∘ reflectTime a) = radialSliceDeriv Z ∘ reflectTime a :=
  rfl

private theorem reflectTime_residual (a : ℝ) (V Z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stationWaveResidual (V ∘ reflectTime a) (Z ∘ reflectTime a) p =
      stationWaveResidual V Z (reflectTime a p) := by
  have hTwo (U : ℝ × ℝ → ℝ) :
      stationWaveTime U 2 = angularSliceDeriv (angularSliceDeriv U) := by
    calc
      stationWaveTime U 2 = angularSliceDeriv (stationWaveTime U 1) := stationWaveTime_succ U 1
      _ = angularSliceDeriv (angularSliceDeriv (stationWaveTime U 0)) := by
        rw [show stationWaveTime U 1 = _ from stationWaveTime_succ U 0]
      _ = _ := by rw [stationWaveTime_zero]
  have hSecond := reflectTime_jet a Z 2 p
  norm_num [hTwo] at hSecond
  simp only [stationWaveResidual, hSecond, reflectTime_radial, Function.comp_apply]

theorem stationWaveRetarded {a b : ℝ} (ha : a < b) {Ω : Set (ℝ × ℝ)}
    (ho : IsOpen Ω) (hΩ : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (m : ModeIndex) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hs : ∀ p ∈ tsupport f, a < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < b) :
    ∃ Y : ℝ × ℝ → ℝ,
      (∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
        ContDiffAt ℝ 2 Y p ∧ stationWaveResidual (stationWavePotential id u v m) Y p = f p) ∧
      (∀ s ∈ Icc a b, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0) ∧
      ∀ x ∈ Ioc 0 (b-a), Y (a,x) = 0 ∧ stationWaveTime Y 1 (a,x) = 0 := by
  let R := b-a
  have hR : 0 < R := sub_pos.mpr ha
  obtain ⟨χ, _, _, _, hOne, hExtend⟩ := stationWavePatch ho hΩ
  let q (p : ℝ × ℝ) := χ p * (angular m * u p + v p)
  have hRegular : ContDiffOn ℝ ∞ (fun p => angular m * u p + v p) Ω :=
    (contDiffOn_const.mul hu).add hv
  obtain ⟨hq, hqc⟩ := hExtend _ hRegular
  have hReflectSupport (p : ℝ × ℝ) (hp : f (reflectTime a p) ≠ 0) :
      p.1 < 0 ∧ 0 < p.2 ∧ p.1+p.2 < R := by
    have h := hs _ (subset_tsupport f hp)
    change a < a-p.1 ∧ 0 < p.2 ∧ (a-p.1)+p.2 < b at h
    refine ⟨by linarith [h.1], h.2.1, ?_⟩
    dsimp only [R]
    linarith [h.1, h.2.2]
  have hfNegative (p : ℝ × ℝ) (hp : p.2 < 0) : (f ∘ reflectTime a) p = 0 := by
    by_contra h
    exact hp.not_gt (hReflectSupport p h).2.1
  have hfFuture (p : ℝ × ℝ) (hp : R ≤ p.1+p.2) : (f ∘ reflectTime a) p = 0 := by
    by_contra h
    exact hp.not_gt (hReflectSupport p h).2.2
  have hfQuiet (p : ℝ × ℝ) (hp : 0 ≤ p.1) : (f ∘ reflectTime a) p = 0 := by
    by_contra h
    exact hp.not_gt (hReflectSupport p h).1
  let V (p : ℝ × ℝ) := (m.degree:ℝ)*(m.degree+1)/p.2^2 + (q ∘ reflectTime a) p
  obtain ⟨Z, hEquation, hAxis, hTrace⟩ := stationRadialAdvanced (d := 0) (b := R) (l := -R)
    (q := q ∘ reflectTime a) m.degree (by linarith)
    (by simpa using hf.comp (reflectTime_smooth a)) (hfc.comp_homeomorph (reflectTime a))
    ((hq.comp (reflectTime_smooth a)).of_le (by simp)) (hqc.comp_homeomorph (reflectTime a))
    hfNegative hfFuture
  have hReversed (p : ℝ × ℝ) (ht : 0 ≤ p.1) (hc : p.1+p.2 ≤ R) (hx : 0 < p.2) :=
    hEquation p (by linarith) (by linarith) hx
  have hQuiet : StationWaveField R 0 0
      (stationWavePotential id 0 (q ∘ reflectTime a) m) Z 0 := by
    constructor
    · intro p ht hc hx
      exact (hReversed p ht hc hx).1
    · intro p ht hc hx j hj
      have hj₀ : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simpa only [stationWaveTime_zero, stationWaveResidual, stationWavePotential, id,
        Pi.zero_apply, mul_zero, add_zero, mul_one, angular] using
        (hReversed p ht hc hx).2.trans (hfQuiet p ht)
    · intro s hs j hj
      simpa only [stationWaveTime_zero, Nat.eq_zero_of_le_zero hj] using
        hAxis s (by linarith [hs.1]) 0 (Nat.zero_le _)
    · intro x hx j hj
      have hxR : x ≤ R := by simpa using hx.2
      simpa only [stationWaveTime_zero, Nat.eq_zero_of_le_zero hj, Pi.zero_apply] using
        hTrace (R-x,x) (by dsimp only; linarith) (by simp) hx.1.le 0 (Nat.zero_le _)
  refine ⟨Z ∘ reflectTime a, ?_, ?_, ?_⟩
  · intro p hp hc hx
    have hStart : -R ≤ (reflectTime a p).1 := by
      change -(b-a) ≤ a-p.1
      linarith
    have hRadius : (reflectTime a p).2 ≤ R - -R := by
      change p.2 ≤ b-a - -(b-a)
      linarith
    obtain ⟨hReg, hEq⟩ := hEquation (reflectTime a p) hStart hRadius hx
    refine ⟨(by simpa using hReg.comp p (reflectTime_smooth a).contDiffAt), ?_⟩
    have hχ : χ p = 1 := (hOne p hp hc hx.le).eq_of_nhds
    have hV : stationWavePotential id u v m p = (V ∘ reflectTime a) p := by
      simp only [stationWavePotential, id, V, Function.comp_apply, reflectTime_twice,
        stationWavePotential_principal _ _ _ hx.ne', angular, q, hχ, one_mul, add_assoc]
      rfl
    change stationWaveResidual V Z (reflectTime a p) = f (reflectTime a (reflectTime a p)) at hEq
    rw [reflectTime_twice] at hEq
    rw [← reflectTime_residual a V Z p] at hEq
    simpa only [stationWaveResidual, hV] using hEq
  · intro s hs
    have hStart : -R ≤ a-s := by
      dsimp only [R]
      linarith [hs.2]
    obtain ⟨hReg, hZero⟩ := hAxis (a-s) hStart 0 (Nat.zero_le _)
    simp only [stationWaveTime_zero] at hReg hZero
    exact ⟨hReg.comp (s,0) (reflectTime_smooth a).contDiffAt, hZero⟩
  · intro x hx
    obtain ⟨hZero, hVelocity⟩ := stationWaveQuiet hR (hq.comp (reflectTime_smooth a)) m hQuiet x hx
    constructor
    · change Z (a-a,x) = 0
      rwa [sub_self]
    · rw [reflectTime_jet]
      change (-1 : ℝ)^1 • stationWaveTime Z 1 (a-a,x) = 0
      rw [sub_self, hVelocity, smul_zero]

end QG.Scalar.Measurements.Stations
