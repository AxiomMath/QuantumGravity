import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesisSum

/-! Each angular projection selects its physical column, including the
absent columns and the zero angular factors at the exceptional degrees. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private SeedMasterAmplitudeFamily.sum_scalar SeedMasterAmplitudeFamily.sum_vector
  SeedMasterAmplitudeFamily.sum_shear from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesisSum
open private SeedMasterAmplitude.projection_mode_eq
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjection

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

private theorem amplitudeIndex_even {k : ModeIndex} (hk : k.type ≠ .odd) :
    (seedMasterAmplitudeIndex k).type = .scalar ∧
    (seedMasterAmplitudeIndex k).degree = k.degree ∧
    (seedMasterAmplitudeIndex k).component.val = k.component.val := by
  cases k with
  | mk t d i h =>
    cases t with
    | scalar => exact ⟨rfl,rfl,rfl⟩
    | odd => exact (hk rfl).elim
    | polar => exact ⟨rfl,rfl,rfl⟩

private theorem amplitudeIndex_match {k : ModeIndex} (hk : k.type ≠ .odd) (j : ModeIndex) :
    ((j.degree = k.degree ∧ j.component.val = k.component.val) ∧ j.type = .scalar) ↔
      j = seedMasterAmplitudeIndex k := by
  obtain ⟨ht,hd,hc⟩ := amplitudeIndex_even hk
  rw [← SeedMasterAmplitude.projection_mode_eq,ht]
  exact ⟨fun h => ⟨h.2,h.1.1.trans hd.symm,h.1.2.trans hc.symm⟩,
    fun h => ⟨⟨h.2.1.trans hd,h.2.2.trans hc⟩,h.1⟩⟩

namespace SeedMasterAmplitudeFamily

private def extended (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (j : ModeIndex) : SeedMasterAmplitude :=
  if j ∈ U.modes then U.amplitude j else ⟨0,0,0,0,0⟩

private theorem select (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (k : ModeIndex) (f : SeedMasterAmplitude → ℝ) (hf : f ⟨0,0,0,0,0⟩ = 0)
    {g : ModeIndex → ℝ} (hg : ∀ j ∈ U.modes, g j = if j = k then f (U.amplitude j) else 0) :
    (∑ j ∈ U.modes, g j) = f (U.extended k) := by
  rw [Finset.sum_congr rfl hg, Finset.sum_ite_eq',extended]
  split <;> simp [hf]

private theorem oddShift (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) {k : ModeIndex} (hk : k.type = .odd)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    seedMasterReadOddShift (P.realize hχ hz) H k (U.physical H).1 p =
      (U.extended k).shift p := by
  rw [(SeedMasterAmplitudeFamily.sum_vector U H k hp).2]
  exact U.select k (fun v => v.shift p) rfl fun j _ =>
    (U.amplitude j).metric_readOddShift P hχ hz H j hk hp

private theorem scalar_select (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    {k : ModeIndex} (hk : k.type ≠ .odd) (f : SeedMasterAmplitude → ℝ)
    (hf : f ⟨0,0,0,0,0⟩ = 0)
    (ho : ∀ j ∈ U.modes, j.type = .odd → f (U.amplitude j) = 0)
    {g : ModeIndex → ℝ}
    (hg : ∀ j, g j = f (U.amplitude j) *
      (if j.degree = k.degree ∧ j.component.val = k.component.val then 1 else 0)) :
    (∑ j ∈ U.modes, g j) = f (U.extended (seedMasterAmplitudeIndex k)) := by
  refine U.select _ f hf fun j hj => ?_
  rw [hg,← amplitudeIndex_match hk]
  cases he : j.type with
  | odd => simp [ho j hj he]
  | polar => exact (U.indices j hj he).elim
  | scalar => by_cases h : j.degree = k.degree ∧ j.component.val = k.component.val <;> simp [h]

private theorem evenRead (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) {k : ModeIndex} (hk : k.type ≠ .odd) {r : ℝ} (hr : r ∈ Ioo 0 P.rim)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let v := U.extended (seedMasterAmplitudeIndex k)
    seedMasterReadScalar D H k (U.physical H).2 p = v.scalar p ∧
    seedMasterReadLapse D H k (U.physical H).1 p = v.lapse p ∧
    seedMasterReadClock D H k (U.physical H).1 p = v.clock p ∧
    seedMasterReadShift D H k (U.physical H).1 p =
      (if 0 < k.degree then v.shift p else 0) ∧
    seedMasterReadShear D H k (U.physical H).1 p =
      (if 2 ≤ k.degree then v.shear p else 0) := by
  intro D v
  have ho (j : ModeIndex) (hj : j ∈ U.modes) (h : j.type = .odd) :
      (U.amplitude j).scalar = 0 ∧ (U.amplitude j).lapse = 0 ∧ (U.amplitude j).clock = 0 := by
    have h' := (U.realizes j hj r hr).1.self_of_nhds.2
    rw [ite_eq_left h] at h'
    exact ⟨h'.1.1,h'.1.2.1,h'.1.2.2.1⟩
  obtain ⟨hψ,hℓ,hw⟩ := SeedMasterAmplitudeFamily.sum_scalar U H k hp
  rw [hψ,hℓ,hw,(SeedMasterAmplitudeFamily.sum_vector U H k hp).1,
    SeedMasterAmplitudeFamily.sum_shear U H k hp]
  refine ⟨U.scalar_select hk (fun u => u.scalar p) rfl
    (fun j hj h => congrFun (ho j hj h).1 p)
    (fun j => (U.amplitude j).metric_readScalar P hχ hz H j k hp),
    U.scalar_select hk (fun u => u.lapse p) rfl (fun j hj h => congrFun (ho j hj h).2.1 p)
      (fun j => (U.amplitude j).metric_readLapse P hχ hz H j k hp),
    U.scalar_select hk (fun u => u.clock p) rfl (fun j hj h => congrFun (ho j hj h).2.2 p)
      (fun j => (U.amplitude j).metric_readClock P hχ hz H j k hp),?_,?_⟩
  · refine U.select _ (fun u => if 0 < k.degree then u.shift p else 0)
      (by simp) fun j hj => ?_
    rw [(U.amplitude j).metric_readShift P hχ hz H k (U.indices j hj) hp]
    simp only [← and_assoc,amplitudeIndex_match hk j]
    by_cases h : j = seedMasterAmplitudeIndex k <;> simp [h]
  · refine U.select _ (fun u => if 2 ≤ k.degree then u.shear p else 0)
      (by simp) fun j hj => ?_
    rw [(U.amplitude j).metric_readShear P hχ hz H k (U.indices j hj) hp]
    simp only [← and_assoc,amplitudeIndex_match hk j]
    by_cases h : j = seedMasterAmplitudeIndex k <;> simp [h]

end SeedMasterAmplitudeFamily

end QG.Scalar.Measurements.Stations
