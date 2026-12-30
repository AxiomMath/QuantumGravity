import QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum
import QG.Scalar.Measurements.Stations.Waves.StationWaveDirichlet
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan

/-! Finite Dirichlet traces and the physical form on the larger cone. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWickIncident_zero from QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b B C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}

/-- Affine representative before zero extension at the two ends. -/
structure StationWaveEdge (B : ℝ) (f : ℝ → ℝ) : Prop where
  regular : ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 f s
  left : f 0 = 0
  right : f B = 0

def stationWaveSingle (m : ModeIndex) (B : ℝ) (f : ℝ → ℝ) : Profile :=
  fun j => if j = m then (Ioo 0 B).indicator f else 0

theorem StationWaveEdge.single {f : ℝ → ℝ} (h : StationWaveEdge B f)
    (hB : 0 < B) (m : ModeIndex) :
    energyDomain true B (stationWaveSingle m B f) := by
  unfold stationWaveSingle
  simpa only [Finset.mem_singleton] using
    (stationWaveDirichlet hB {m} (fun _ => f) (fun _ _ => h.regular)
      (fun _ _ => ⟨h.left,h.right⟩)).1

private theorem stationWaveFinite_read (V : Canonical.Null.Inverse H D true C)
    (S : Finset ModeIndex) (f : Profile) (hf : ∀ m ∈ S, StationWaveEdge D.B (f m)) :
    let F : Profile := fun m => if m ∈ S then (Ioo 0 D.B).indicator (f m) else 0
    energyDomain true D.B F ∧ ∀ w : Label,
      2 * (pairAmp (amplitude c.hbar w) (V.f F)).im =
        ∑ m ∈ S, 2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B (f m)))).im := by
  intro F
  have hF := (stationWaveDirichlet D.regular.2.2.2.2.2.2.1 S f (fun m hm => (hf m hm).regular)
    (fun m hm => ⟨(hf m hm).left,(hf m hm).right⟩)).1
  refine ⟨hF,fun w => ?_⟩
  rw [← (stationWaveModeSum V hF.1 w).tsum_eq]
  refine (tsum_eq_sum (s := S) fun m hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
  · have hZero : (fun j => if j = m then F m else 0) = (0 : Profile) := by
      funext j
      simp [F,hm]
    rw [hZero,realFrame_pair_congr EventuallyEq.rfl (stationWickIncident_zero V)]
    simp [pairAmp]
  · unfold stationWaveSingle
    simp only [ite_eq_left hm]

/-- The inverse of the two finite traces gives the two physical labels
on *all* incident tests. The negative sign is the orientation of faceSigma. -/
theorem stationWaveFinite (V : Canonical.Null.Inverse H D true C)
    (S : Finset ModeIndex) (f g : Profile)
    (hf : ∀ m ∈ S, StationWaveEdge D.B (f m)) (hg : ∀ m ∈ S, StationWaveEdge D.B (g m)) :
    ∃ p q : Amp, Amplitude p ∧ Amplitude q ∧
      (∀ w : Label, (2 * (pairAmp (amplitude c.hbar w) p).im =
        ∑ m ∈ S, 2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B (f m)))).im) ∧
        (2 * (pairAmp (amplitude c.hbar w) q).im =
        ∑ m ∈ S, 2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B (g m)))).im)) ∧
      -4 * (pairAmp p q).im = 2 * ∑ m ∈ S, ∫ s in (0:ℝ)..D.B,
        f m s * deriv (g m) s - deriv (f m) s * g m s := by
  let F : Profile := fun m => if m ∈ S then (Ioo 0 D.B).indicator (f m) else 0
  let G : Profile := fun m => if m ∈ S then (Ioo 0 D.B).indicator (g m) else 0
  obtain ⟨hF,h₁⟩ := stationWaveFinite_read V S f hf
  obtain ⟨hG,h₂⟩ := stationWaveFinite_read V S g hg
  refine ⟨V.f F,V.f G,(V.norm F hF.1).1,(V.norm G hG.1).1,fun w => ⟨h₁ w,h₂ w⟩,?_⟩
  have hForm : 2 * (pairAmp (V.f F) (V.f G)).im = faceSigma D.B F G := by
    apply mul_left_cancel₀ c.quantum.ne'
    rw [← mul_assoc,mul_comm c.hbar]
    exact V.form F G hF hG
  have hSum : faceSigma D.B F G = -(∑ m ∈ S, ∫ s in (0:ℝ)..D.B,
      f m s * deriv (g m) s - deriv (f m) s * g m s) := by
    unfold faceSigma
    congr 1
    refine (tsum_eq_sum (s := S) fun m hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
    · simp [F,G,hm]
    · have hB := D.regular.2.2.2.2.2.2.1
      rw [intervalIntegral.integral_of_le hB.le,intervalIntegral.integral_of_le hB.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have h₃ : F m =ᶠ[𝓝 s] f m := by
        filter_upwards [isOpen_Ioo.eventually_mem hs] with r hr
        simp only [F,ite_eq_left hm,indicator_of_mem hr]
      have h₄ : G m =ᶠ[𝓝 s] g m := by
        filter_upwards [isOpen_Ioo.eventually_mem hs] with r hr
        simp only [G,ite_eq_left hm,indicator_of_mem hr]
      rw [h₃.eq_of_nhds,h₄.eq_of_nhds,h₃.deriv_eq,h₄.deriv_eq]
  linarith only [hForm,hSum]

end QG.Scalar.Measurements.Stations
