import QG.Scalar.Fields.Probes.Moments.ResponsePostProbePartition

/-! Spin-resolved events on the original symmetric Fock sectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Fields

set_option autoImplicit false

variable {H : Hilbert} {c : Constants} {x : Realized c}
variable {X : Type} [MeasurableSpace X]

/-- A diagonal observable whose value may depend on which legs are TT.
The TT screen requires equal values on every polarization at a single TT slot. -/
structure SpinShellObservable (X : Type) [MeasurableSpace X] where
  value : ∀ {n : ℕ}, Shell n → Spins n → X
  measurable : ∀ {n : ℕ} (j : Spins n), Measurable (fun k => value k j)
  perm : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Shell n) (j : Spins n),
    value (k ∘ π) (j ∘ π) = value k j
  tt : ∀ {n : ℕ} (k : Shell n) (j : Spins n) (i : Fin n) (p q : Fin 3),
    value k (Function.update j i (QG.ScalarModel.tt p q)) =
      value k (Function.update j i (QG.ScalarModel.tt 0 0))

namespace SpinShellObservable

variable (A : SpinShellObservable X) (S : Sectors H)

private def mask {n : ℕ} (U : Set X) (v : Sector n) : Sector n :=
  fun k j => if A.value k j ∈ U then v k j else 0

private theorem mask_valid {n : ℕ} {U : Set X} (hU : MeasurableSet U)
    {v : Sector n} (hv : SymmetricSector v) : SymmetricSector (A.mask U v) := by
  refine ⟨fun j => (hv.1 j).indicator ((A.measurable j) hU).nullMeasurableSet, fun π => ?_, ?_⟩
  · filter_upwards [hv.2.1 π] with k hk j
    simp only [mask, A.perm, hk]
  · filter_upwards [hv.2.2] with k hk j i
    have h := hk j i
    unfold Screen mask at *
    simp_rw [A.tt]
    split_ifs
    · exact h
    · simp

private theorem mask_exists (U : Set X) (hU : MeasurableSet U) (v : H.E) :
    ∃ w, ∀ n, S.wave n w =ᵐ[volume] A.mask U (S.wave n v) := by
  let hu n := A.mask_valid hU (S.valid n v)
  apply S.full _ hu
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (Complex.hasSum_re (S.inner v v)).summable
  · rw [← sectorMass_univ (hu n)]
    exact measureReal_nonneg
  · rw [← sectorMass_univ (hu n), ← sectorMass_univ (S.valid n v),
      sectorMass_real (hu n) MeasurableSet.univ, sectorMass_real (S.valid n v) MeasurableSet.univ,
      Measure.restrict_univ]
    exact integral_mono (sectorMass_integrable (hu n)) (sectorMass_integrable (S.valid n v))
      fun k => Finset.sum_le_sum fun j _ => by
        by_cases hk : A.value k j ∈ U <;> simp [mask, hk]

private theorem spectral_exists :
    ∃ P : Spectral H X, ∀ U, MeasurableSet U → ∀ v n, ∀ᵐ k ∂volume, ∀ j,
      S.wave n (P.P U v) k j = if A.value k j ∈ U then S.wave n v k j else 0 := by
  let label (q : WaveIndex) (k : Shell q.1) := A.value k q.2
  obtain ⟨P, hP⟩ := QG.Spectral.sectorSpectral waveMeasure S.coordinate S.coordinate_sum label
    (fun q => A.measurable q.2) (by
      intro U hU v
      obtain ⟨w, hw⟩ := A.mask_exists S U hU v
      refine ⟨w, fun q => ?_⟩
      filter_upwards [S.coordinate_ae q w, S.coordinate_ae q v, hw q.1] with k hW hV hm
      rw [hW, hV]
      rw [hm]
      rfl)
  refine ⟨P, fun U hU v n => ae_all_iff.mpr fun j => ?_⟩
  filter_upwards [hP U hU v ⟨n,j⟩, S.coordinate_ae ⟨n,j⟩ (P.P U v),
    S.coordinate_ae ⟨n,j⟩ v] with k h hw hv
  rw [hw, hv] at h
  exact h

/-- The spectral resolution defined by the individual squared spin waves. -/
def spectral : Spectral H X := (A.spectral_exists S).choose

theorem event (U : Set X) (hU : MeasurableSet U) (v : H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ j,
      S.wave n ((A.spectral S).P U v) k j = if A.value k j ∈ U then S.wave n v k j else 0 :=
  (A.spectral_exists S).choose_spec U hU v n

theorem contract {U : Set X} (hU : MeasurableSet U) (v : H.E) :
    ‖(A.spectral S).P U v‖ ≤ ‖v‖ := by
  rw [← boundedInd _ hU, ← one_mul ‖v‖]
  exact ((A.spectral S).bounded (ind U)).le_of_opNorm_le
    (boundedNorm _ (indBB hU) zero_le_one fun r => by by_cases hr : r ∈ U <;> simp [ind, hr]) v

/-- Diagonal spin events commute with every ordinary energy multiplier. -/
theorem energy_graph {hbar : ℝ} {g : ℝ → ℂ} (hg : Measurable g)
    {U : Set X} (hU : MeasurableSet U) {v z : H.E}
    (hz : Graph ((S.fock hbar).energy.mult g) v z) :
    Graph ((S.fock hbar).energy.mult g) ((A.spectral S).P U v) ((A.spectral S).P U z) := by
  apply (S.energy_graph hg _ _).mpr
  intro n
  filter_upwards [A.event S U hU v n, A.event S U hU z n, (S.energy_graph hg v z).mp hz n]
    with k hv hz' hk
  funext j
  rw [hz' j]
  change _ = g (freeTotal hbar k).1 * S.wave n ((A.spectral S).P U v) k j
  rw [hv j, congrFun hk j]
  by_cases he : A.value k j ∈ U <;> simp [he]

theorem energy_graphBound {hbar p K : ℝ} {U : Set X} (hU : MeasurableSet U)
    {v : H.E} (hv : (S.fock hbar).energy.graphBound p v K) :
    (S.fock hbar).energy.graphBound p ((A.spectral S).P U v) K := by
  obtain ⟨z, hz, hzN⟩ := hv
  exact ⟨(A.spectral S).P U z, A.energy_graph S (powerMeas p) hU hz,
    (A.contract S hU z).trans hzN⟩

/-- A zero projected vector is exactly coefficientwise vanishing on the event. -/
theorem event_zero_iff {U : Set X} (hU : MeasurableSet U) (v : H.E) :
    (A.spectral S).P U v = 0 ↔
      ∀ n, ∀ᵐ k ∂volume, ∀ j, A.value k j ∈ U → S.wave n v k j = 0 := by
  have hzero (n : ℕ) : S.wave n (0 : H.E) =ᵐ[volume] 0 := by
    simpa using S.wave_smul n (0 : ℂ) (0 : H.E)
  constructor
  · intro h n
    filter_upwards [A.event S U hU v n, hzero n] with k hk h0 j hj
    simpa [h, h0, hj] using (hk j).symm
  · intro h
    apply S.ext
    intro n
    filter_upwards [A.event S U hU v n, hzero n, h n] with k hk h0 hs
    funext j
    rw [hk, h0]
    by_cases hj : A.value k j ∈ U <;> simp [hj, hs]

end SpinShellObservable

end QG.Scalar.Fields
