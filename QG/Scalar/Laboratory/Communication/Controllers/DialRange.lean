import QG.Scalar.Laboratory.Communication.Controllers.ExcitedPacket
import QG.Scalar.Laboratory.Communication.Controllers.MatePacket
import QG.Scalar.Laboratory.Dials.LabDialColumns
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! The addressed dial acts into the finite span of its ordinary and reflected rows. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (finitePacket Frequency)
open private dialFinitePackets dial_wave_count_iff from QG.Scalar.Laboratory.Dials.DialPacketDensity
open private mateLinear from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {r : ℕ}

/-- A self-adjoint dial annihilating the orthogonal complement of its
ordinary and reflected bank rows has a finite-packet range, with one
common sharp total-number cutoff for the whole range. -/
theorem conjugateRows_finitePacket_range (B : DialBank x r) {d : Op x.H}
    (hd : conjugateRows B d) :
    Module.Finite ℂ (LinearMap.range d.toLinearMap) ∧
      (∀ v, finitePacket x (d v)) ∧
      ∃ N : ℕ, ∀ v, x.F.number.P (Iic (N : ℝ)) (d v) = d v := by
  let P := LinearMap.range B.Q.toLinearMap
  let : Module.Finite ℂ P := B.finite.2.2.1
  let b := Module.finBasis ℂ P
  let T := x.θ.boundary.symmetry
  let : Finite Preset := Fields.preset_finite
  let : Fintype Preset := Fintype.ofFinite _
  let I := Preset × Frequency r × Fin (Module.finrank ℂ P) × Bool
  let row (a : I) : x.H.E :=
    let v := B.V a.1 a.2.1 (b a.2.2.1)
    if a.2.2.2 then T.mate v else v
  let W := Submodule.span ℂ (range row)
  let : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (finite_range row)
  have hGen (a : I) : row a ∈ W := Submodule.subset_span (mem_range_self a)
  have hPacket (a : I) : finitePacket x (row a) := by
    obtain ⟨s, k, i, m⟩ := a
    have h := finitePacket_excite (B.smooth s k).1 (B.finite.2.2.2 (b i))
      (B.one s k (b i))
    cases m
    · exact h
    · exact finitePacket_mate h
  have hOrdinary (s : Preset) (k : Frequency r) (v : x.H.E) :
      B.V s k v = ∑ i, b.repr (⟨B.Q v, ⟨v, rfl⟩⟩ : P) i • B.V s k (b i) := by
    let z : P := ⟨B.Q v, ⟨v, rfl⟩⟩
    have hz : (∑ i, b.repr z i • (b i : x.H.E)) = B.Q v := by
      change (∑ i, b.repr z i • P.subtype (b i)) = P.subtype z
      simpa only [map_sum, map_smul] using congrArg P.subtype (b.sum_repr z)
    change B.V s k v = ∑ i, b.repr z i • B.V s k (b i)
    rw [← QG.Scalar.Laboratory.labDialColumn_project B s k v, ← hz, map_sum]
    simp only [map_smul]
  have hRows (s : Preset) (k : Frequency r) (v : x.H.E) :
      B.V s k v ∈ W ∧ T.mate (B.V s k v) ∈ W := by
    let z : P := ⟨B.Q v, ⟨v, rfl⟩⟩
    constructor
    · rw [hOrdinary s k v]
      exact W.sum_mem fun i _ => W.smul_mem (b.repr z i) (hGen ⟨s, k, i, false⟩)
    · rw [hOrdinary s k v]
      change (mateLinear T) (∑ i, b.repr z i • B.V s k (b i)) ∈ W
      rw [map_sum]
      exact W.sum_mem fun i _ => by
        rw [map_smulₛₗ]
        exact W.smul_mem _ (hGen ⟨s, k, i, true⟩)
  have hann (v : x.H.E) (hv : v ∈ Wᗮ) : d v = 0 := by
    have hOrth := (W.mem_orthogonal' v).mp hv
    apply hd.2.2.2
    intro s k
    constructor <;> apply ext_inner_right ℂ <;> intro u
    · rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact hOrth _ (hRows s k u).1
    · rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      change ⟪T.mate v, B.V s k u⟫_ℂ = 0
      calc
        _ = ⟪T.mate v, T.mate (T.mate (B.V s k u))⟫_ℂ := by rw [T.involutive]
        _ = _ := by rw [T.anti, hOrth _ (hRows s k u).2, map_zero]
  have hInside (v : x.H.E) : d v ∈ W := by
    have hv : d v ∈ Wᗮᗮ := by
      apply (Wᗮ.mem_orthogonal (d v)).mpr
      intro u hu
      rw [← ContinuousLinearMap.adjoint_inner_left, hd.1.adjoint_eq, hann u hu, inner_zero_left]
    rwa [Submodule.orthogonal_orthogonal_eq_closure,
      (Submodule.closed_of_finiteDimensional W).submodule_topologicalClosure_eq] at hv
  have hRange : LinearMap.range d.toLinearMap ≤ W := by
    rintro _ ⟨v, rfl⟩
    exact hInside v
  have hPackets : W ≤ dialFinitePackets x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hPacket a
  refine ⟨Module.Finite.of_injective (Submodule.inclusion hRange)
    (Submodule.inclusion_injective hRange), fun v => hPackets (hInside v), ?_⟩
  have hCaps (a : I) : ∃ N : ℕ, x.F.number.P (Iic (N : ℝ)) (row a) = row a := by
    obtain ⟨N, hN, _⟩ := hPacket a
    exact ⟨N, hN⟩
  choose n hn using hCaps
  let N := ∑ a : I, n a
  let Q := x.F.number.P (Iic (N : ℝ))
  have hBound (a : I) : n a ≤ N :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ a)
  have hCut (a : I) : Q (row a) = row a := by
    apply (dial_wave_count_iff x _ _).mpr
    intro m hm
    exact (dial_wave_count_iff x _ _).mp (hn a) m ((hBound a).trans_lt hm)
  let K := LinearMap.ker (Q - 1).toLinearMap
  have hWK : W ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change Q (row a) - row a = 0
    exact sub_eq_zero.mpr (hCut a)
  refine ⟨N, fun v => ?_⟩
  have hv := hWK (hInside v)
  change Q (d v) - d v = 0 at hv
  exact sub_eq_zero.mp hv

end QG.Scalar.Measurements.Laboratory
