import QG.Scalar.Measurements.Stations.Pulses.StationOccupation

/-! Finite flags and bounded occupations span the occupied equipment when
the residual incoming Hilbert space is one-dimensional. -/

noncomputable section
open Set Module
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Recognition QG.Canonical FlagStock

set_option autoImplicit false

abbrev StationOccupationLabels {ι Key Group : Type} (groups : Group → Finset ι)
    (cap : Group → ℕ) (key : Group → Key) :=
  {n : ι → ℕ // StationOccupation groups cap n} × {y : Key → Bool // Valid key y}

theorem stationOccupation_finite {ι Group : Type} [Finite ι] [Fintype Group]
    (groups : Group → Finset ι) (cap : Group → ℕ) (hCover : ∀ i, ∃ g, i ∈ groups g) :
    Finite {n : ι → ℕ // StationOccupation groups cap n} := by
  let D := ∑ g, cap g
  have h n (hn : StationOccupation groups cap n) i : n i < D+1 := by
    obtain ⟨g, hg⟩ := hCover i
    have h₁ : n i ≤ ∑ j ∈ groups g, n j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) hg
    have h₂ : cap g ≤ D := Finset.single_le_sum (fun j _ => Nat.zero_le (cap j)) (Finset.mem_univ g)
    exact Nat.lt_succ_of_le (h₁.trans ((hn g).trans h₂))
  let f (n : {n : ι → ℕ // StationOccupation groups cap n}) (i : ι) : Fin (D+1) :=
    ⟨n.val i, h n.val n.property i⟩
  exact Finite.of_injective f fun n m he => Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i))

theorem stationSpace_log_mono {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : log2 n ≤ log2 m :=
  div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h))
    (Real.log_nonneg (by norm_num))

theorem stationProjector_eq {H K : Hilbert} (V : Iso H K) (S : Submodule ℂ K.E)
    [S.HasOrthogonalProjection] (hS : Set.range V = (S : Set K.E)) :
    projector V = S.starProjection := by
  ext v
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← SetLike.mem_coe, ← hS]
    exact ⟨_, rfl⟩
  intro y hy
  rw [← SetLike.mem_coe, ← hS] at hy
  obtain ⟨u, rfl⟩ := hy
  change ⟪v - V (V.toContinuousLinearMap.adjoint v), V u⟫_ℂ = 0
  rw [inner_sub_left, V.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  exact sub_self _

theorem stationSpan_isometry {H : Hilbert} {α : Type} [Finite α] (f : α → H.E)
    (S : Submodule ℂ H.E) [S.HasOrthogonalProjection] (hS : S = Submodule.span ℂ (range f))
    (hNZ : ∃ i, f i ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card α ∧
      ∃ V : Iso (Dits n) H, projector V = S.starProjection := by
  let : Fintype α := Fintype.ofFinite α
  let : FiniteDimensional ℂ S := hS ▸ FiniteDimensional.span_of_finite ℂ (finite_range f)
  let b := (stdOrthonormalBasis ℂ S).repr
  let V : Iso (Dits (finrank ℂ S)) H := S.subtypeₗᵢ.comp b.symm.toLinearIsometry
  have hpos : 0 < finrank ℂ S := by
    obtain ⟨i, hi⟩ := hNZ
    have hfi : f i ∈ S := hS ▸ Submodule.subset_span (mem_range_self i)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨f i, hfi⟩,
      fun h => hi (congrArg Subtype.val h)⟩
  have hcard : finrank ℂ S ≤ Nat.card α := by
    rw [hS, Nat.card_eq_fintype_card]
    exact finrank_range_le_card f
  refine ⟨finrank ℂ S, hpos, hcard, V, stationProjector_eq V S ?_⟩
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact (b.symm u).property
  · intro hv
    exact ⟨b ⟨v, hv⟩, by simp [V]⟩

private theorem stationStarProjection_of_closedSpan {H : Hilbert} {s : Set H.E}
    [Finite s] : (Submodule.span ℂ s).topologicalClosure = Submodule.span ℂ s := by
  let : FiniteDimensional ℂ (Submodule.span ℂ s) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite s)
  exact (Submodule.span ℂ s).closed_of_finiteDimensional.submodule_topologicalClosure_eq

variable {c : Constants} {x : Realized c}
  {ι Key Group : Type} [Fintype Group]
  {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))}
  {L : ℝ} {A : Incoming R} {key : Group → Key}
  {F : ∀ i, StationFlags.Flag P R (key i) L} {E : ∀ i, StationFlags.Exit (F i)}

def stationOccupationGenerator (B : Bank A key F E) {groups : Group → Finset ι}
    {cap : Group → ℕ} (z : A.idle.E) (i : StationOccupationLabels groups cap key) :
    P.equipment.E :=
  B.column i.1.val i.2.val z

theorem stationOccupation_span (B : Bank A key F E) (groups : Group → Finset ι)
    (cap : Group → ℕ) [Finite (StationOccupationLabels groups cap key)]
    (hIdle : finrank ℂ A.idle.E = 1) {z : A.idle.E} (hz : z ≠ 0) :
    stationOccupationSpace B groups cap =
      Submodule.span ℂ (range (stationOccupationGenerator (groups := groups) (cap := cap) B z)) := by
  let f := stationOccupationGenerator (groups := groups) (cap := cap) B z
  have h : Submodule.span ℂ (stationOccupationColumns B groups cap) = Submodule.span ℂ (range f) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, y, u, hn, hy, rfl⟩
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hIdle hz u
      have hm : B.column n y z ∈ Submodule.span ℂ (range f) :=
        Submodule.subset_span ⟨(⟨n, hn⟩, ⟨y, hy⟩), rfl⟩
      change B.column n y (a • z) ∈ Submodule.span ℂ (range f)
      simpa only [Bank.column, map_smul] using (Submodule.span ℂ (range f)).smul_mem a hm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1.val, i.2.val, z, i.1.property, i.2.property, rfl⟩
  unfold stationOccupationSpace
  rw [h]
  exact stationStarProjection_of_closedSpan

theorem stationOccupationGenerator_nonzero (B : Bank A key F E) {groups : Group → Finset ι}
    {cap : Group → ℕ} {z : A.idle.E} (hz : z ≠ 0) :
    ∃ i : StationOccupationLabels groups cap key, stationOccupationGenerator B z i ≠ 0 := by
  refine ⟨(⟨0, stationOccupation_zero groups cap⟩, ⟨fun _ => true, fun _ _ => rfl⟩), ?_⟩
  simpa only [stationOccupationGenerator, Bank.column, map_ne_zero_iff _ ((R.V _).injective),
    map_ne_zero_iff _ ((B.spectator _).injective)] using hz

end QG.Scalar.Measurements.Stations
