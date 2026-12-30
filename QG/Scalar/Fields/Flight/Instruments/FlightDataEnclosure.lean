import QG.Scalar.Fields.Flight.Instruments.FlightDataOrbit

/-! Compact enclosures for data orbits and their first and second operator images. -/

noncomputable section

open Set
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem flight_data_enclosure {Y : Hilbert} {D : Set (Op Y)}
    (hD : FlightCompactOperators D) (ι : Type) [Fintype ι] (H : ℝ)
    {V : Set Y.E} (hV : IsCompact V) :
    ∃ W : Set Y.E, IsCompact W ∧ ∀ {c : Constants} {x : Realized c}
      (lab : Apparatus x) {K : Hilbert} (J : Split lab.H K Y)
      (l a b : ℝ) (h : ℝ → ℝ) (t : ι → ℝ) (A : ι → Op lab.H)
      (R : ι → ℝ → Unitary lab.H lab.H) (enabled : ι → Prop)
      (U : ℝ → Unitary Y Y),
      StationSolution (fun s => ∑ i, J.left.pull
        (stationOrdinaryCommand lab l a (t i) h (A i) (R i) (enabled i) s)) a U →
      (∀ i, enabled i → ∀ s ∈ Icc a b, s - t i ∈ tsupport h →
        (b-a) * |h (s-t i)| ≤ H ∧
        J.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp (R i s) (A i))) ∈ D) →
      let good := fun v => ∀ s ∈ Icc a b, U s v ∈ W ∧
        ∀ A ∈ D, A (U s v) ∈ W ∧ (A^2) (U s v) ∈ W
      ∀ v ∈ V, good v ∧ ∀ t ∈ Icc a b, good ((U t).symm v) ∧
        ∀ A ∈ D, good (pullOp (U t) A v) ∧ good (pullOp (U t) (A^2) v) := by
  obtain ⟨O, hO, hOrbit⟩ := flight_data_orbit hD ι H hV
  obtain ⟨P₁, hP₁, hFirstImage⟩ := hD.image hO
  obtain ⟨P₂, hP₂, hSecondImage⟩ := hD.image hP₁
  obtain ⟨O', hO', hOrbit'⟩ := flight_data_orbit hD ι H (hP₁.union hP₂)
  let C := O ∪ O'
  have hC : IsCompact C := hO.union hO'
  obtain ⟨C₁, hC₁, hImage₁⟩ := hD.image hC
  obtain ⟨C₂, hC₂, hImage₂⟩ := hD.image hC₁
  refine ⟨(C ∪ C₁) ∪ C₂, (hC.union hC₁).union hC₂, ?_⟩
  intro c x lab K J l a b h t A R enabled U hSolution hBound good
  have hReached := hOrbit lab J l a b h t A R enabled U hSolution hBound
  have hReached' := hOrbit' lab J l a b h t A R enabled U hSolution hBound
  have hGood (u : Y.E) (hu : ∀ s ∈ Icc a b, U s u ∈ C) : good u := by
    intro s hs
    have hMem := hu s hs
    refine ⟨mem_union_left _ (mem_union_left _ hMem), fun B hB => ?_⟩
    have hOne := hImage₁ B hB _ hMem
    have hTwo : (B ^ 2) (U s u) ∈ C₂ := by
      rw [pow_two, mul_apply_eq_comp]
      exact hImage₂ B hB _ hOne
    exact ⟨mem_union_left _ (mem_union_right _ hOne), mem_union_right _ hTwo⟩
  have hInitial (u : Y.E) : (U a).symm u = u :=
    (hSolution.1 ((U a).symm u)).symm.trans ((U a).apply_symm_apply u)
  have hDirect (u : Y.E) (hu : u ∈ V) (s : ℝ) (hs : s ∈ Icc a b) : U s u ∈ O := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
    simpa only [hInitial] using hReached a ha s hs u hu
  intro v hv
  refine ⟨hGood v (fun s hs => mem_union_left _ (hDirect v hv s hs)), ?_⟩
  intro t₀ ht
  refine ⟨hGood _ (fun s hs => mem_union_left _ (hReached t₀ ht s hs v hv)), ?_⟩
  have hPulled (B : Op Y) (hB : B (U t₀ v) ∈ P₁ ∪ P₂) :
      good (pullOp (U t₀) B v) := by
    apply hGood
    intro s hs
    exact mem_union_right O (hReached' t₀ ht s hs _ hB)
  intro B hB
  have hOne := hFirstImage B hB _ (hDirect v hv t₀ ht)
  have hTwo : (B ^ 2) (U t₀ v) ∈ P₂ := by
    rw [pow_two, mul_apply_eq_comp]
    exact hSecondImage B hB _ hOne
  exact ⟨hPulled B (mem_union_left _ hOne), hPulled (B ^ 2) (mem_union_right _ hTwo)⟩

end QG.Scalar.Fields
