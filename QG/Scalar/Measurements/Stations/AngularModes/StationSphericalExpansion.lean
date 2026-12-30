import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeTensor
import QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularColumn
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Finite odd-mode synthesis through the inverse and a bounded real return. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (boundedReal_congr)
open QG.Scalar.Geometry.DifferenceProof (amplitudeReal amplitudeSum mapRealSum)
open private faceSigma_test_energy from QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation

set_option autoImplicit false

abbrev StationOddDegrees (q : Finset ℕ) := ↥(q.filter (fun n => 2 ≤ n))

def stationOddMode {q : Finset ℕ} (l : StationOddDegrees q)
    (i : Fin (2*l.val+1)) : ModeIndex :=
  ⟨.odd,l.val,i,fun _ => (Finset.mem_filter.mp l.property).2⟩

private abbrev StationOddIndex (q : Finset ℕ) := (l : StationOddDegrees q) × Fin (2*l.val+1)

private theorem stationOddMode_injective (q : Finset ℕ) :
    Function.Injective (fun a : StationOddIndex q => stationOddMode a.1 a.2) := by
  rintro ⟨⟨l, hl⟩, i⟩ ⟨⟨k, hk⟩, j⟩ h
  simp only [stationOddMode, ModeIndex.mk.injEq] at h
  obtain ⟨_, rfl, hij⟩ := h
  cases eq_of_heq hij
  rfl

/-- Finite real synthesis of amplitudes commutes almost everywhere with a
bounded real map. -/
theorem stationSpherical_map_sum {U : Amp → Amp} (hU : BoundedReal U)
    {α : Type} [Fintype α] (f : α → Amp) (hf : ∀ i, Amplitude (f i)) (v : α → ℝ) :
    Amplitude (∑ i, v i • f i) ∧
      U (∑ i, v i • f i) =ᵐ[volume] ∑ i, v i • U (f i) :=
  ⟨amplitudeSum Finset.univ (fun i _ => amplitudeReal (v i) (hf i)),
    mapRealSum hU Finset.univ v (fun i _ => hf i)⟩

/-- The inverse of a finite odd column, followed by the actual return,
is the weighted sum of the returned single-mode columns. -/
theorem stationSpherical_expansion {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) {U : Amp → Amp} (hU : BoundedReal U)
    (q : Finset ℕ) (v : ModeIndex → ℝ) (hv : ∀ m, m.type ≠ .odd ∨ m.degree ∉ q → v m = 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo 0 D.B) :
    let Y := fun m : ModeIndex => V.f (fun k => if k = m then g else 0)
    Amplitude (V.f (stationColumnProfile v g)) ∧
      U (V.f (stationColumnProfile v g)) =ᵐ[volume]
        ∑ l : StationOddDegrees q, ∑ i, v (stationOddMode l i) • U (Y (stationOddMode l i)) := by
  classical
  intro Y
  let J (a : StationOddIndex q) := stationOddMode a.1 a.2
  let F (a : StationOddIndex q) : Profile := fun m => if m = J a then g else 0
  have hExpansion : (∑ a, v (J a) • F a) = stationColumnProfile v g := by
    funext m t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stationColumnProfile]
    by_cases hm : m.type = .odd ∧ m.degree ∈ q
    · let a : StationOddIndex q :=
        ⟨⟨m.degree, Finset.mem_filter.mpr ⟨hm.2, m.high (by rw [hm.1]; decide)⟩⟩,
          m.component⟩
      have ha : J a = m := by
        obtain ⟨s, l, i, h⟩ := m
        have he : s = .odd := hm.1
        subst s
        rfl
      rw [Finset.sum_eq_single a]
      · simp only [F, ha, ite_true]
      · intro a' _ hne
        have hne' : m ≠ J a' := fun he => hne (stationOddMode_injective q (he.symm.trans ha.symm))
        simp only [F, ite_eq_right hne', Pi.zero_apply, mul_zero]
      · simp
    · rw [hv m (not_and_or.mp hm), zero_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : m ≠ J a := fun he => hm (he.symm ▸
        (show (J a).type = .odd ∧ (J a).degree ∈ q from
          ⟨rfl, (Finset.mem_filter.mp a.1.property).1⟩))
      simp only [F, ite_eq_right hne, Pi.zero_apply, mul_zero]
  have hF (a : StationOddIndex q) : completed D.B (F a) :=
    (faceSigma_test_energy (positive := true) D.regular.2.2.2.2.2.2.1 (J a) hg hs).1
  have hSum : completed D.B (stationColumnProfile v g) ∧
      V.f (stationColumnProfile v g) =ᵐ[volume] ∑ a, v (J a) • Y (J a) := by
    simpa only [Fintype.sum_bool, reduceCtorEq, ite_true, ite_false, zero_smul, zero_add,
      hExpansion] using stationAxes_sum V (fun a _ => F a) (fun a _ => hF a)
        (fun a s => if s then 0 else v (J a))
  have hAmp := (V.norm _ hSum.1).1
  obtain ⟨hValid, hMap⟩ := stationSpherical_map_sum hU (fun a => Y (J a))
    (fun a => (V.norm _ (hF a)).1) (fun a => v (J a))
  refine ⟨hAmp, ?_⟩
  simpa only [Fintype.sum_sigma, J] using (boundedReal_congr hU hAmp hValid hSum.2).trans hMap

end QG.Scalar.Measurements.Stations
