import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningMesh
import QG.Scalar.Laboratory.Controls.LabDiagonal
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! A shared cofinal choice of the actual stationary designs. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PartnerPorts
open QG.Scalar.Records (degreeLines degreeLines_complete mem_degreeLines refiningMesh)
open scoped Classical Topology

namespace QG.Scalar.Microscopic

open private meshReciprocal meshReciprocal_bounds meshReciprocal_tendsto
  from QG.Scalar.BlackHoles.Records.Histories.Mesh
open private admissibleStage admissibleStage_le admissibleStage_tendsto admissibleStage_ready
  controller_subpower from QG.Scalar.Laboratory.Controls.LabDiagonal

/-- The stages depend on the fixed-design readiness thresholds. A
single common stage applies to every key at each dyad, with its degree
growing slower than any positive power of the physical radius. -/
theorem exists_stationaryStages (ready : ℕ → ℕ → Prop)
    (hready : ∀ k, ∀ᶠ j in atTop, ready j k) :
    ∃ stage : ℕ → ℕ, Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ j, stage j ≤ j) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
      ∀ᶠ j in atTop, ready j (stage j) := by
  choose lower hlower using fun k => eventually_atTop.mp (hready k)
  let stage := admissibleStage lower
  have hle := admissibleStage_le lower
  refine ⟨stage, ?_, admissibleStage_tendsto lower, hle, ?_,
    (admissibleStage_ready lower).mono fun j hj => hlower (stage j) j hj⟩
  · intro j k hjk
    show Nat.findGreatest (fun q => lower q ≤ j) j ≤
      Nat.findGreatest (fun q => lower q ≤ k) k
    exact Nat.findGreatest_mono (fun q hq => hq.trans hjk) hjk
  · have h := controller_subpower stage (fun j => (hle j).trans (by omega))
    intro ε hε
    exact (h ε hε).mono fun j hj => by
      simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (stage j)), zero_add, QG.ScalarModel.physicalS, r] using hj

/-- The physical stationary port keeps the unmodified rounded reserve
price at this key. Its rate is exactly the rate of the same stage of the
driven mesh, and its bins use every full multiplet up to that stage. -/
def stagedStationaryMesh {S : Schedule} {s : IdleLaw.Setting} (L : LivePartnerLayout S s)
    (k : ℕ) (C A : ℝ) (hC₁ : 1 < C) (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C)
    (hA : 8 * Real.pi + 2 < A) : Mesh s :=
  L.stationaryOpeningMesh (degreeLines k) (meshReciprocal k) ((k : ℝ) + 2)
    (meshReciprocal k / 2) (refiningMesh k).rate (meshReciprocal k / 4) C A
    (by
      obtain ⟨hq, hq₁⟩ := meshReciprocal_bounds k
      have hk := Nat.cast_nonneg (α := ℝ) k
      refine ⟨degreeLines_complete k, hq, by linarith, ⟨by positivity, by linarith⟩,
        (refiningMesh k).positive.2.2.2.2.2, ⟨by positivity, by linarith⟩, hC₁, hA⟩)
    hC

/-- The shell entropy is the original driven mesh entropy at the fixed
stage, before selecting the common area mixers. -/
theorem stagedStationaryMesh_rate {S : Schedule} {s : IdleLaw.Setting} (L : LivePartnerLayout S s)
    (k : ℕ) (C A : ℝ) (hC₁ : 1 < C) (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C)
    (hA : 8 * Real.pi + 2 < A) :
    (stagedStationaryMesh L k C A hC₁ hC hA).rate = (refiningMesh k).rate := rfl

/-- Uniform exhaustion of the actual main lists and scalar mesh margins.
The parameters C, A and the partner layout can vary at every live key. -/
theorem stagedStationaryMesh_eventually_dense {stage : ℕ → ℕ}
    (hstage : Tendsto stage atTop atTop) (i : ModeIndex) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ {S : Schedule} {s : IdleLaw.Setting},
      ∀ (L : LivePartnerLayout S s) (C A : ℝ) (hC₁ : 1 < C)
        (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C) (hA : 8 * Real.pi + 2 < A),
      let d := stagedStationaryMesh L (stage j) C A hC₁ hC hA
      i ∈ d.list ∧ d.low ≤ ε ∧ 1 / ε ≤ d.high ∧ 0 < d.x₀ ∧ d.x₀ ≤ ε ∧
        d.ε ≤ ε ∧ 4 * Real.pi - d.rate ≤ ε := by
  have hq := meshReciprocal_tendsto.comp hstage
  have hrate : Tendsto (fun j => 4 * Real.pi - (refiningMesh (stage j)).rate) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 4 * Real.pi)).sub
      (QG.Scalar.Records.refiningMesh_refines.2.2.2.2.2.2.comp hstage)
    simpa only [Function.comp_def, sub_self] using h
  have hk : Tendsto (fun j => (stage j : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hstage)
  filter_upwards [tendsto_atTop.mp hstage i.degree, hq.eventually_lt_const hε,
    hk.eventually_ge_atTop (1 / ε), hrate.eventually_lt_const hε] with j hi hsmall hhigh hrate'
  intro S s L C A hC₁ hC hA
  change i ∈ degreeLines (stage j) ∧ meshReciprocal (stage j) ≤ ε ∧
    1 / ε ≤ (stage j : ℝ) + 2 ∧ 0 < meshReciprocal (stage j) / 2 ∧
    meshReciprocal (stage j) / 2 ≤ ε ∧ meshReciprocal (stage j) / 4 ≤ ε ∧
    4 * Real.pi - (refiningMesh (stage j)).rate ≤ ε
  change meshReciprocal (stage j) < ε at hsmall
  have hp := (meshReciprocal_bounds (stage j)).1
  exact ⟨(mem_degreeLines _ _).mpr hi, hsmall.le, hhigh, by positivity,
    by linarith, by linarith, hrate'.le⟩

/-- The selected degree bound controls every original physical mode,
uniformly at all live keys on the same dyad. -/
theorem stagedStationaryMesh_eventually_degree {stage : ℕ → ℕ}
    (hstage : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ {S : Schedule} {s : IdleLaw.Setting},
      ∀ (L : LivePartnerLayout S s) (C A : ℝ) (hC₁ : 1 < C)
        (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C) (hA : 8 * Real.pi + 2 < A),
      ∀ i ∈ (stagedStationaryMesh L (stage j) C A hC₁ hC hA).list,
        (i.degree : ℝ) ≤ r j ^ ε :=
  (hstage ε hε).mono fun j hj _ _ _ _ _ _ _ _ i hi =>
    (Nat.cast_le.mpr ((mem_degreeLines (stage j) i).mp hi)).trans hj

end QG.Scalar.Microscopic
