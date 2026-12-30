import QG.Scalar.Measurements.Stations.Waves.StationWaveBall
import QG.Scalar.Measurements.Stations.Waves.StationWaveCompact

/-! The same bound on every interior cut of the original cone. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {d : ℕ} {b a t B : ℝ} {u v Y : ℝ × ℝ → ℝ} {m : ModeIndex} {f : ℕ → ℝ → ℝ}

theorem stationWaveControl_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hu : ∀ p ∈ K, ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) u p)
    (hv : ∀ p ∈ K, ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) v p)
    (hk : ∀ p ∈ K, 0 < 1+p.2^2*u p) {A : ℝ} (hA : 0 < A) :
    ∃ B ≥ (1:ℝ), B⁻¹ ≤ A ∧ ∀ b a : ℝ, (∀ p : ℝ × ℝ,
      a ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ K) → StationWaveControl b a B d u v := by
  obtain ⟨B,hB,hBA,h⟩ := stationWaveCompact hK hu hv hk hA
  exact ⟨B,hB,hBA,fun _ _ hS =>
    ⟨fun p ht hb hx => ⟨hu _ (hS p ht hb hx),hv _ (hS p ht hb hx)⟩,
      fun p ht hb hx => h p (hS p ht hb hx)⟩⟩

private def shift (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1+t,p.2)

private theorem shift_smooth (t : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (shift t) :=
  (contDiff_fst.add contDiff_const).prodMk contDiff_snd

private theorem shift_time (t : ℝ) (g : ℝ × ℝ → ℝ) (i : ℕ) :
    stationWaveTime (g ∘ shift t) i = stationWaveTime g i ∘ shift t := by
  funext p
  exact congrFun (iteratedDeriv_comp_add_const i (fun s => g (s,p.2)) t) p.1

private theorem shift_angular (t : ℝ) (W : ℝ × ℝ → ℝ) :
    angularSliceDeriv (W ∘ shift t) = angularSliceDeriv W ∘ shift t := by
  funext p
  simpa only [stationWaveTime,iteratedDeriv_one,angularSliceDeriv,Function.comp_apply] using
    congrFun (shift_time t W 1) p

private theorem shift_wave (t : ℝ) (V g : ℝ × ℝ → ℝ) :
    stationWaveResidual (V ∘ shift t) (g ∘ shift t) = stationWaveResidual V g ∘ shift t := by
  funext p
  simp only [stationWaveResidual,shift_angular]
  rfl

private theorem shift_control (h : StationWaveControl b a B d u v) (hat : a ≤ t) :
    StationWaveControl (b-t) 0 B d (u ∘ shift t) (v ∘ shift t) := by
  constructor
  · intro p hs hr hx
    obtain ⟨hu,hv⟩ := h.regular (shift t p) (hat.trans (le_add_of_nonneg_left hs))
      (by dsimp only [shift]; linarith) hx
    exact ⟨hu.comp p (shift_smooth _).contDiffAt,hv.comp p (shift_smooth _).contDiffAt⟩
  · intro p hs hr hx
    simp only [shift_time]
    exact h.bounds (shift t p) (hat.trans (le_add_of_nonneg_left hs))
      (by dsimp only [shift]; linarith) hx

private theorem shift_field
    (h : StationWaveField b a d (stationWavePotential id u v m) Y f) (hat : a ≤ t) :
    StationWaveField (b-t) 0 d (stationWavePotential id (u ∘ shift t) (v ∘ shift t) m)
      (Y ∘ shift t) f := by
  constructor
  · intro p hs hr hx
    exact (h.regular (shift t p) (hat.trans (le_add_of_nonneg_left hs))
      (by dsimp only [shift]; linarith) hx).comp p (shift_smooth t).contDiffAt
  · intro p hs hr hx i hi
    change stationWaveTime (stationWaveResidual (stationWavePotential id u v m ∘ shift t)
      (Y ∘ shift t)) i p = 0
    rw [shift_wave,shift_time]
    exact h.equation (shift t p) (hat.trans (le_add_of_nonneg_left hs))
      (by dsimp only [shift]; linarith) hx i hi
  · intro s hs i hi
    rw [shift_time]
    obtain ⟨hc,hz⟩ := h.axis (s+t) ⟨hat.trans (le_add_of_nonneg_left hs.1),
      le_sub_iff_add_le.mp hs.2⟩ i hi
    exact ⟨hc.comp (s,0) (shift_smooth t).contDiffAt,hz⟩
  · intro x hx i hi
    rw [shift_time,Function.comp_apply,shift]
    dsimp only
    rw [show b-t-x+t = b-x by ring]
    exact h.trace x ⟨hx.1,by linarith only [hx.2,hat]⟩ i hi

private theorem shift_cut (t b : ℝ) (m : ModeIndex) (Y u : ℝ × ℝ → ℝ) (j : ℕ) :
    stationWaveCut (b-t) 0 (u ∘ shift t) m (Y ∘ shift t) j = stationWaveCut b t u m Y j := by
  simp only [stationWaveCut,sub_zero,shift_time,stationWaveDensity,shift_angular]
  simp only [stationWaveMass,radialSliceDeriv,Function.comp_apply,shift,zero_add]

/-- Start before the equator to include both sides of a wave switch.
The constant is uniform over the cone and the entire coefficient box. -/
theorem stationWaveInterior {B : ℝ} (hB : 1 ≤ B) (d : ℕ) :
    ∃ L > (0:ℝ), ∀ {a b : ℝ} {u v : ℝ × ℝ → ℝ}, StationWaveControl b a B d u v →
      ∀ (m : ModeIndex) (Y : ℝ × ℝ → ℝ) (f : ℕ → Profile),
        StationWaveField b a d (stationWavePotential id u v m) Y (fun i => f i m) →
        (∀ i ≤ d, ContDiff ℝ ∞ (f i m) ∧ HasCompactSupport (f i m) ∧
          tsupport (f i m) ⊆ Ici B⁻¹) →
        ∀ t ∈ Ico a b, ∀ j ≤ d,
          IntegrableOn (fun r => stationWaveDensity (stationWaveMass id u m) (stationWaveTime Y j)
            (t,r)) (Ioc 0 (b-t)) ∧
          0 ≤ stationWaveCut b t u m Y j ∧
          stationWaveCut b t u m Y j ≤ L * stationWaveWeight (1+(m.degree:ℝ)) j
            (fun i => stationCellTraceEnergy (f i) m) := by
  obtain ⟨L,hL,h⟩ := stationWaveBall hB d
  refine ⟨L,hL,?_⟩
  intro a b u v hBox m Y f hY hf t ht j hj
  have hCut := h (sub_pos.mpr ht.2) (shift_control hBox ht.1) m (Y ∘ shift t) f
    (shift_field hY ht.1) hf j hj
  rw [shift_cut] at hCut
  refine ⟨?_,hCut.2⟩
  have hi := hCut.1
  simp only [shift_time,stationWaveDensity,shift_angular] at hi
  simpa only [stationWaveDensity,stationWaveMass,radialSliceDeriv,Function.comp_apply,shift,zero_add] using hi

end QG.Scalar.Measurements.Stations
