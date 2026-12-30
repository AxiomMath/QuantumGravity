import QG.Scalar.Measurements.Stations.Waves.StationSwitched
import QG.Scalar.Measurements.Stations.Waves.StationWaveReadEarly
import QG.Scalar.Measurements.Stations.Waves.StationWaveGraphAxes

/-! Momentum graphs of the incident axes from the physical switch. -/

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Synthesize the incident axes with an early switch in a common, longer Fourier period. -/
theorem stationWaveAxesOn {E R A B δ C₀ : ℝ}
    (hE : 0 < E) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hC : 0 ≤ C₀) :
    ∃ L > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {z : Label} {b C : ℝ} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
      (V : Canonical.Null.Inverse H D true C)
      {a l t r : ℝ} {I : Band} {X g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
      (ha : a < l) {d : ℝ}, a < d → d ≤ l → Icc a d ⊆ Ioo t (b-r) → 0 ≤ r →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a d →
      (∫ s in a..d, g s) = 1 → StrictMonoOn X (Icc I.A I.B) →
      (∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s) → 0 < X I.A → X I.B ≤ r →
      ∀ (T : Tangent) (K : StationWaveColumns) (P : StationWaveProbes I X b t a l u v g),
        StationWaveFrame b R T → StationWaveOffTime b (l-a) A δ K → StationWaveSigned B K →
        P.tests c T ha K → StationOddReading V I P.trace →
      ∀ {N : ℕ}, 0 < N → ∀ {ι : Type} [Fintype ι] (F : ι → Bool → Profile),
        (∀ i s, completed D.B (F i s)) →
        (∀ i s m, m.type ≠ .odd → F i s m = 0) →
        stationAxisEnergy N b E (fun i s => V.f (F i s)) →
        (∀ y : ι → Bool → ℝ, let Y := ∑ i, ∑ s, y i s • F i s
          (∀ m, ContDiff ℝ ∞ (Y m) ∧ tsupport (Y m) ⊆ I.range) ∧
          StationSwitched I X b t r u v g N C₀ (∑ i, ∑ s, (y i s)^2) Y) →
        stationBoundedAxesOn N b L (fun i s => V.f (F i s)) := by
  obtain ⟨M,hM,hBound⟩ := stationWaveOffTime_bound hA hB hC hδ
  obtain ⟨L,hL,hAxes⟩ := stationWaveGraphAxes hE hM.le hR
  refine ⟨L,hL,?_⟩
  intro c x e z b C D H V a l t r I X g u v ha d had hdl ht hr hg hc hs hOne hX hd hx hXr
    T K P hT hOff hSign hTest hRead N hN ι _ F hF ho hEnergy hSwitch
  have hb : 0 < b := D.regular.2.2.2.2.1
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  apply hAxes hN hb.le hT hEnergy
  intro y H₀ hH
  let Y := ∑ i, ∑ s, y i s • F i s
  let f := ∑ i, ∑ s, y i s • V.f (F i s)
  have hQ : 0 ≤ ∑ i, ∑ s, (y i s)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hY,he⟩ := stationAxes_sum V F hF y
  have hOdd (m : ModeIndex) (hm : m.type ≠ .odd) : Y m = 0 := by
    simp only [Y,Finset.sum_apply,Pi.smul_apply,ho _ _ m hm,smul_zero,Finset.sum_const_zero]
  obtain ⟨hReg,J,Z,U,hTrace,hFace,_,hU,hCost⟩ := hSwitch y
  have hPeriod : tsupport g ⊆ Ioo a l := hs.trans (Ioo_subset_Ioo le_rfl hdl)
  have hStrip : tsupport g ⊆ Ioo t (b-r) := hs.trans (Ioo_subset_Icc_self.trans ht)
  obtain ⟨hCont,h₀,h₉⟩ := stationWaveMoments_on ha hg hc hPeriod hStrip hU hCost
  let h := fun m => stationWaveSwitch g (U m)
  obtain ⟨hSum,hShell⟩ := hBound hOff hSign h₁ hQ (stationWaveCoeff ha h) h₀ h₉
  have hf : Amplitude f := (hEnergy.2 y).1
  have hIdentify := stationWaveIdentify ha T K P.path P.continuous hTest h hCont hf
    (fun w => by
      rw [← realFrame_pair_congr EventuallyEq.rfl he]
      exact P.read_early V hRead had hdl ht hr hg hs hOne hX hd hx hXr hY hReg hOdd
        hTrace (fun m => hFace m 0 (by decide)) hU w) hSum
  have hGeometric := hShell _ hIdentify H₀ hH
  rw [← stationWaveProjection_norm b H₀ (mapValid T.continuous.1 hf)]
  exact hGeometric

/-- A single constant for all real coefficient lists and all marked
members. The geometric frame is applied after the physical inverse and
removed before evaluating the station graphs. -/
theorem stationWaveAxes {E R A B δ C₀ : ℝ}
    (hE : 0 < E) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hC : 0 ≤ C₀) :
    ∃ L > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {z : Label} {b C : ℝ} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
      (V : Canonical.Null.Inverse H D true C)
      {a l t r : ℝ} {I : Band} {X g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
      (ha : a < l), Icc a l ⊆ Ioo t (b-r) → 0 ≤ r →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a l →
      (∫ s in a..l, g s) = 1 → StrictMonoOn X (Icc I.A I.B) →
      (∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s) → 0 < X I.A → X I.B ≤ r →
      ∀ (T : Tangent) (K : StationWaveColumns) (P : StationWaveProbes I X b t a l u v g),
        StationWaveFrame b R T → StationWaveOffTime b (l-a) A δ K → StationWaveSigned B K →
        P.tests c T ha K → StationOddReading V I P.trace →
      ∀ {N : ℕ}, 0 < N → ∀ {ι : Type} [Fintype ι] (F : ι → Bool → Profile),
        (∀ i s, completed D.B (F i s)) →
        (∀ i s m, m.type ≠ .odd → F i s m = 0) →
        stationAxisEnergy N b E (fun i s => V.f (F i s)) →
        (∀ y : ι → Bool → ℝ, let Y := ∑ i, ∑ s, y i s • F i s
          (∀ m, ContDiff ℝ ∞ (Y m) ∧ tsupport (Y m) ⊆ I.range) ∧
          StationSwitched I X b t r u v g N C₀ (∑ i, ∑ s, (y i s)^2) Y) →
        stationBoundedAxesOn N b L (fun i s => V.f (F i s)) := by
  obtain ⟨L,hL,hAxes⟩ := stationWaveAxesOn hE hR hA hB hδ hC
  refine ⟨L,hL,?_⟩
  intro c x e z b C D H V a l t r I X g u v ha ht
  exact hAxes V ha ha le_rfl ht

end QG.Scalar.Measurements.Stations
