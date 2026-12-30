import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitch
import QG.Scalar.Measurements.Stations.Waves.StationWavePaths
import QG.Scalar.Measurements.Stations.Waves.StationWaveLast

/-! The physical switch representative and the common radial support of its jets. -/

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveSwitch_jets stationWaveSwitch_iteratedDeriv_smul
  from QG.Scalar.Measurements.Stations.Waves.StationWaveSwitch
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- The time switch has the zero-extended physical representative, and all
its strong time jets vanish almost everywhere beyond the same radial interval. -/
theorem StationWavePaths.switch_support {b t r : ℝ} {d : ℕ} {u v : ℝ × ℝ → ℝ}
    {m : ModeIndex} {Y : ℝ × ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (h : StationWavePaths b t r d u v m Y F U) (hr : 0 ≤ r)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioo t (b-r)) :
    (∀ s : ℝ, ⇑(stationWaveSwitch g U s) =ᵐ[volume] fun x =>
      if 0 < x ∧ s+x < b then 2*g s*stationWaveTime Y 1 (s,x) + deriv g s*Y (s,x) else 0) ∧
    ∀ j ≤ d, ∀ s : ℝ, ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc 0 (b-t) →
      (iteratedDeriv j (stationWaveSwitch g U) s) x = 0 := by
  have hRep (j : ℕ) (hj : j ≤ d+1) (s : ℝ) (hsI : s ∈ Ioo t (b-r)) :
      ⇑(U j s) =ᵐ[volume] fun x => if 0 < x ∧ s+x < b then stationWaveTime Y j (s,x) else 0 := by
    have hs' : s ∈ Ioo t b := ⟨hsI.1, hsI.2.trans_le (sub_le_self b hr)⟩
    exact (h.representative j hj s hsI).trans ((h.field.last s hs').1 j).symm
  constructor
  · intro s
    by_cases hsI : s ∈ Ioo t (b-r)
    · filter_upwards [Lp.coeFn_add ((2*g s) • U 1 s) (deriv g s • U 0 s),
        Lp.coeFn_smul (2*g s) (U 1 s), Lp.coeFn_smul (deriv g s) (U 0 s),
        hRep 1 (by omega) s hsI, hRep 0 (Nat.zero_le _) s hsI] with x hadd hfirst hsecond h1 h0
      simp only [stationWaveSwitch, hadd, Pi.add_apply, hfirst, hsecond, Pi.smul_apply,
        h1, h0, smul_eq_mul, stationWaveTime_zero]
      by_cases hx : 0 < x ∧ s+x < b <;> simp [hx]
    · have hOff : s ∉ tsupport g := fun hgs => hsI (hs hgs)
      have hZero : g s = 0 := image_eq_zero_of_notMem_tsupport hOff
      have hDeriv : deriv g s = 0 := deriv_of_notMem_tsupport hOff
      simp only [stationWaveSwitch, hZero, hDeriv, mul_zero, zero_smul, add_zero, zero_mul, ite_self]
      exact Lp.coeFn_zero ℝ 2 volume
  · let K : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
      { carrier := {W | ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc 0 (b-t) → W x = 0}
        zero_mem' := by
          filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx
          exact fun _ => hx
        add_mem' := by
          intro W Z hW hZ
          change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc 0 (b-t) → (W+Z) x = 0
          filter_upwards [Lp.coeFn_add W Z, hW, hZ] with x hadd hw hz hx
          simp only [hadd, Pi.add_apply, hw hx, hz hx, add_zero]
        smul_mem' := by
          intro c W hW
          change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc 0 (b-t) → (c • W) x = 0
          filter_upwards [Lp.coeFn_smul c W, hW] with x hsmul hw hx
          simp only [hsmul, Pi.smul_apply, hw hx, smul_zero] }
    have hMem (j : ℕ) (hj : j ≤ d+1) (s : ℝ) (hsI : s ∈ Ioo t (b-r)) : U j s ∈ K := by
      change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc 0 (b-t) → U j s x = 0
      filter_upwards [hRep j hj s hsI] with x he hx
      have hcut : ¬(0 < x ∧ s+x < b) := fun hpos =>
        hx ⟨hpos.1.le, by linarith only [hpos.2,hsI.1]⟩
      simpa only [ite_eq_right hcut] using he
    obtain ⟨_,_,hBound⟩ := stationWaveSwitch_bounds (d := d) hg hc
    have hSupport := (hBound isOpen_Ioo hs U h.continuous h.derivative).2
    intro j hj s
    change iteratedDeriv j (stationWaveSwitch g U) s ∈ K
    by_cases hgs : s ∈ tsupport g
    · have hsI := hs hgs
      have hJets := stationWaveSwitch_jets isOpen_Ioo h.continuous h.derivative
      have hRegular (i : ℕ) (hi : i ≤ 1) : ContDiffAt ℝ (↑j : WithTop ℕ∞) (U i) s :=
        ((hJets j i (by omega)).1 s hsI).contDiffAt (isOpen_Ioo.mem_nhds hsI)
      have hTerm {a : ℝ → ℝ} (ha : ContDiffAt ℝ (↑j : WithTop ℕ∞) a s) (i : ℕ) (hi : i ≤ 1) :
          iteratedDeriv j (fun z => a z • U i z) s ∈ K := by
        rw [stationWaveSwitch_iteratedDeriv_smul ha (hRegular i hi)]
        refine K.sum_mem fun k _ => ?_
        rw [(hJets (j-k) i (by omega)).2 hsI, ← Nat.cast_smul_eq_nsmul ℝ]
        exact K.smul_mem _ (K.smul_mem _ (hMem _ (by omega) s hsI))
      let a (z : ℝ) := 2*g z
      let c := deriv g
      have ha : ContDiffAt ℝ (↑j : WithTop ℕ∞) a s :=
        (contDiff_const.mul hg).contDiffAt.of_le (by simp)
      have hc' : ContDiffAt ℝ (↑j : WithTop ℕ∞) c s := (hg.deriv' (n := ∞)).contDiffAt.of_le (by simp)
      have hFirst : ContDiffAt ℝ (↑j : WithTop ℕ∞) (fun z => a z • U 1 z) s :=
        ha.smul (hRegular 1 le_rfl)
      have hSecond : ContDiffAt ℝ (↑j : WithTop ℕ∞) (fun z => c z • U 0 z) s :=
        hc'.smul (hRegular 0 zero_le_one)
      change iteratedDeriv j (fun z => a z • U 1 z + c z • U 0 z) s ∈ K
      rw [iteratedDeriv_fun_add hFirst hSecond]
      exact K.add_mem (hTerm ha 1 le_rfl) (hTerm hc' 0 zero_le_one)
    · rw [image_eq_zero_of_notMem_tsupport (fun hjet => hgs ((hSupport j hj).1 hjet))]
      exact K.zero_mem

end QG.Scalar.Measurements.Stations
