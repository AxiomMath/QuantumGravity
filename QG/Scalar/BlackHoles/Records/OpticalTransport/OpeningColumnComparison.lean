import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactOccupationWaves
import QG.Canonical.BlackHoles.RelayBank
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupationWaveOverlap
import QG.Scalar.BlackHoles.Records.OpticalTransport.Optics

/-! Application of the ordinary pure-sector law to the actual compact
flight opening and its moving projected packet. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Classical

namespace QG.Scalar.Records

open ScalarModel Boson ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.CompactModes QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
variable {δ : ℝ} {C : Control x δ} {axis : ι → Amp} {U : Algebra x.H}
variable {F : Columns x.H (ι → ℕ)}

theorem compactOccupation_nWave (I : Installed C axis U F) {v₀ : F.rem.E}
    (hv₀ : F.V 0 v₀ = C.put x.F.o) (i : ι) {H : Harmonics} {j : ModeIndex} {w : Wave}
    (hw : axis i =ᵐ[volume] dilate c.length (mode H j w)) (n : ℕ) :
    ∃ a, nWave x H j w n a ∧
      ‖F.V (axisOccupation i n) v₀ - a‖ ≤ δ * (Real.sqrt ((1 + (n : ℝ)) ^ 3) * ‖v₀‖) := by
  let v := C.put.symm (F.V (axisOccupation i n) v₀)
  let a := x.J v
  have ho : ordinary x a = v := x.J.symm_apply_apply _
  obtain ⟨hzero, hwave⟩ := compactOccupation_axis_wave I v₀ hv₀ i n
  refine ⟨a, ?_, compactOccupation_axis_unplaced_bound I v₀ hv₀ i n⟩
  unfold nWave
  rw [ho]
  refine ⟨hzero, ?_⟩
  have hall (b : Fin n) :
      ∀ᵐ k : Shell n ∂volume, axis i (k b) = dilate c.length (mode H j w) (k b) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) b).ae hw
  filter_upwards [hwave, ae_all_iff.mpr hall] with k h₁ h₂
  intro σ
  rw [h₁]
  unfold productSector
  exact Finset.prod_congr rfl fun a _ => congrFun (h₂ a) (σ a)

variable {d : Mesh} {R : ℝ} {B : Barrier} {s₀ : ℕ} {t : Schedule B d R s₀}
variable {L : Route t} {H : Harmonics} {u : t.Port} {q y : ℝ}

/-- The normalized radial coefficient used to define the active field axis. -/
def openingRadialWave (A : Opening x H L u q y δ) (a : ℝ) : Wave :=
  a • ∑ j, waveGram (A.basis j) (projected L u q) • A.basis j

open private positiveBandSubmodule from QG.Scalar.BlackHoles.Records.OpticalTransport.Optics

private theorem openingRadialWave_band (A : Opening x H L u q y δ) (a : ℝ) :
    positiveBand (openingRadialWave A a) := by
  change openingRadialWave A a ∈ positiveBandSubmodule
  rw [openingRadialWave, ← algebraMap_smul ℂ]
  refine positiveBandSubmodule.smul_mem _ (positiveBandSubmodule.sum_mem fun j _ => ?_)
  exact positiveBandSubmodule.smul_mem _ (A.unit j j).1

/-- The compact active column has unit radial norm and one underlying
vacuum spectator for all occupations. -/
theorem compactOpening_activeWave (A : Opening x H L u q y δ) :
    ∃ a : ℝ, 0 < a ∧ ∃ _hf : unitWave (openingRadialWave A a), ∃ v₀ : A.frame.rem.E,
      A.frame.V 0 v₀ = A.control.put x.F.o ∧ ‖v₀‖ = ‖x.F.o‖ ∧
      ∀ n, ∃ v, nWave x H (t.lineAt u) (openingRadialWave A a) n v ∧
        ‖A.frame.V (axisOccupation A.active n) v₀ - v‖ ≤
          δ * (Real.sqrt ((1 + (n : ℝ)) ^ 3) * ‖v₀‖) := by
  obtain ⟨a, ha, haxis⟩ := A.packet
  obtain ⟨v₀, hv₀⟩ := A.installed.vacuum
  have hAxis : A.axis A.active =ᵐ[volume] dilate c.length
      (mode H (t.lineAt u) (openingRadialWave A a)) := by
    apply haxis.trans
    refine ae_of_all _ fun k => funext fun i => ?_
    simp only [openingRadialWave, Pi.smul_apply, Complex.real_smul, dilate, mode]
    ring
  have hlen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hf : unitWave (openingRadialWave A a) := by
    refine ⟨openingRadialWave_band A a, ?_⟩
    have hp := realFrame_pair_congr hAxis hAxis
    rw [dilate_pair hlen, QG.Scalar.Evaporation.mode_pair, ite_eq_left rfl] at hp
    have hUnit := (A.orthogonal A.active A.active).2
    rw [ite_eq_left rfl] at hUnit
    exact hp.symm.trans hUnit
  have hnorm : ‖v₀‖ = ‖x.F.o‖ := by
    simpa only [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map] using congrArg norm hv₀
  refine ⟨a, ha, hf, v₀, hv₀, hnorm, fun n => compactOccupation_nWave A.installed hv₀ A.active hAxis n⟩

/-- Compare every compact active occupation with the same specified
aperture wave. The two terms are the full number-graph conjugation
cost and the corresponding radial Lebesgue L² distance. -/
theorem compactOpening_activeCompare (A : Opening x H L u q y δ) :
    ∃ a : ℝ, 0 < a ∧ ∃ hf : unitWave (openingRadialWave A a), ∃ v₀ : A.frame.rem.E,
      A.frame.V 0 v₀ = A.control.put x.F.o ∧ ‖v₀‖ = ‖x.F.o‖ ∧
      ∀ {f : Wave} (hg : unitWave f) (n : ℕ), ∃ v, nWave x H (t.lineAt u) f n v ∧
        ‖A.frame.V (axisOccupation A.active n) v₀ - v‖ ≤
          δ * (Real.sqrt ((1 + (n : ℝ)) ^ 3) * ‖v₀‖) +
            (n : ℝ) * ‖radialLp hf.1 - radialLp hg.1‖ := by
  obtain ⟨a, ha, hf, v₀, hv₀, hn, hw⟩ := compactOpening_activeWave A
  refine ⟨a, ha, hf, v₀, hv₀, hn, ?_⟩
  intro f hg n
  obtain ⟨w, hwave, hclose⟩ := hw n
  obtain ⟨v, hv⟩ := nWave_exists x H (t.lineAt u) hg.1 n
  exact ⟨v, hv, (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
    (add_le_add hclose (nWave_sub_norm_le_radial hwave hv hf hg))⟩

end QG.Scalar.Records
