import QG.Scalar.Measurements.Stations.Readout.StationIdleCoordinates
import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

/-! Realize an arbitrary extension by a channel on the finite Schmidt span. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression
open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
open private left_mul from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

set_option autoImplicit false

private theorem included_product_pull {H F M X W : Hilbert} (S : Split H F X)
    (C : Split H M W) (U : Iso F M) (V : Iso X W)
    (hV : ∀ x y, V (S.pair x y) = C.pair x (U y)) (P : Op H) (T : Op M) :
    (inclusionChannel V).pull (C.left.pull P * C.right.pull T) =
      S.left.pull P * S.right.pull ((inclusionChannel U).pull T) := by
  apply onTotal (pairTotal S)
  rintro ⟨x, y⟩
  apply eqByTotal (pairTotal S)
  rintro ⟨z, w⟩
  simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero, sandwichEntry,
    LinearIsometry.coe_toContinuousLinearMap, hV, mul_apply_eq_comp, C.second, C.first, S.second, S.first, C.inner, S.inner]

/-- Every mixed joint input is the exact image of a pure input with reference
dimension at most the system dimension, through a normal reference channel. -/
theorem station_finiteReferencePurification {H R A : Hilbert} [FiniteDimensional ℂ H.E]
    (J : Split H R A) (ρ : State A) :
    ∃ (F X : Hilbert) (S : Split H F X) (D : Channel F R) (ω : State X),
      FiniteDimensional ℂ F.E ∧ Module.finrank ℂ F.E ≤ Module.finrank ℂ H.E ∧
        Pure ω ∧ Reduced (compress S J D).pull ω ρ := by
  obtain ⟨W, Q, v, hv, hρ⟩ := station_countablePurification ρ
  obtain ⟨M, ⟨B⟩⟩ := hasSplit R (joint (.mk ℂ) ℕ)
  obtain ⟨C, _, hCL, hCR, _⟩ := reassociateSplit_exists J Q B
  let e := stdOrthonormalBasis ℂ H.E
  let s (i : Fin (Module.finrank ℂ H.E)) := schmidtSlice C v (e i)
  let L := Submodule.span ℂ (Set.range s)
  let : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range s)
  let F : Hilbert := .mk L
  let U : Iso F M := L.subtypeₗᵢ
  let w (i : Fin (Module.finrank ℂ H.E)) : F.E := ⟨s i, Submodule.subset_span (Set.mem_range_self i)⟩
  obtain ⟨X, ⟨S⟩⟩ := hasSplit H F
  obtain ⟨V, hV⟩ := isometryOfGram_exists (fun p : H.E × F.E => C.pair p.1 (U p.2))
    (pairTotal S) (Matrix.ext fun p q => by
      simp only [Matrix.gram_apply, S.inner, C.inner, U.inner_map_map])
  have hPair (x : H.E) (y : F.E) : V (S.pair x y) = C.pair x (U y) := hV (x, y)
  let v₀ : X.E := ∑ i, S.pair (e i) (w i)
  have hImage : V v₀ = v := by
    calc
      V v₀ = ∑ i, C.pair (e i) (s i) := by
        simp only [v₀, map_sum, hPair]
        rfl
      _ = v := (schmidtSlice_reconstruct C e v).symm
  have hv₀ : ‖v₀‖ = 1 := by rw [← V.norm_map, hImage, hv]
  let D := postChannel (inclusionChannel U) B.left
  have hPull (T : Op A) :
      (compress S J D).pull T = (inclusionChannel V).pull (Q.left.pull T) := by
    apply station_finiteLeftTestExt J (compress S J D).pull
      ((inclusionChannel V).pull.comp Q.left.pull) _ T
    intro P T
    rw [ContinuousLinearMap.comp_apply, compress_product, left_mul, ← hCL, ← hCR,
      included_product_pull S C U V hPair, postChannel_pull]
  refine ⟨F, X, S, D, Density.pure v₀ hv₀, inferInstance, ?_,
    ⟨v₀, hv₀, pureRead v₀ hv₀⟩, fun T => ?_⟩
  · let := Fintype.ofFinite (Set.range s)
    change Module.finrank ℂ L ≤ _
    exact (finrank_span_le_card (Set.range s)).trans (by
      rw [Set.toFinset_card]
      simpa only [Fintype.card_fin] using Fintype.card_range_le s)
  · rw [pureRead, hPull]
    simp only [inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero, sandwichEntry, LinearIsometry.coe_toContinuousLinearMap, hImage]
    exact (hρ T).symm

end QG.Scalar.Measurements.Stations
