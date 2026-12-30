import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.ScalarModel.Information

noncomputable section
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition

variable {K L : Hilbert} (V : Iso K L)

private theorem diagonalizes_isometry_forward {ρ : State K} {σ : State L}
    (h : Reduced (isometry V) ρ σ) {r : State K} (hr : Diagonalizes ρ r) :
    ∃ s : State L, Diagonalizes σ s ∧ ∀ i, wt s i = wt r i := by
  let s : State L := ⟨fun i => V (r.vec i), by
    simpa only [V.norm_map] using r.trace_one⟩
  refine ⟨s, ⟨fun T => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · exact (h T).trans ((hr.1 (isometry V T)).trans
      (sandwichSum r V.toContinuousLinearMap T).tsum_eq.symm)
  · change ⟪V (r.vec i), V (r.vec j)⟫_ℂ = 0
    rw [V.inner_map_map, hr.2 i j hij]
  · change ‖V (r.vec i)‖ ^ 2 = ‖r.vec i‖ ^ 2
    rw [V.norm_map]

private theorem diagonalizes_isometry_backward {ρ : State K} {σ : State L}
    (h : Reduced (isometry V) ρ σ) {s : State L} (hs : Diagonalizes σ s) :
    ∃ r : State K, Diagonalizes ρ r ∧ ∀ i, wt r i = wt s i := by
  have hproj : isometry V (projector V) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change V.toContinuousLinearMap.adjoint
      (V (V.toContinuousLinearMap.adjoint (V x))) = x
    rw [adjointIso, adjointIso]
  have hmass : s.read (projector V) = 1 := by
    rw [← hs.1 (projector V), h (projector V), hproj, readOne]
  let W := V.toContinuousLinearMap.adjoint
  have hvec (i : ℕ) : V (W (s.vec i)) = s.vec i := by
    obtain ⟨x, hx⟩ := vec_mem_range_of_read_projector V s hmass i
    rw [← hx]
    change V (V.toContinuousLinearMap.adjoint (V x)) = V x
    rw [adjointIso]
  have hnorm (i : ℕ) : ‖W (s.vec i)‖ = ‖s.vec i‖ :=
    (V.norm_map _).symm.trans (congrArg norm (hvec i))
  let r : State K := ⟨fun i => W (s.vec i), by
    simpa only [hnorm] using s.trace_one⟩
  refine ⟨r, ⟨fun T => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · calc
      ρ.read T = σ.read ((inverseChannel V ρ).pull T) := by
        rw [h ((inverseChannel V ρ).pull T), inverseChannel_left]
      _ = s.read ((inverseChannel V ρ).pull T) := hs.1 _
      _ = r.read T := by
        apply tsum_congr
        intro i
        change ⟪s.vec i, (inverseChannel V ρ).pull T (s.vec i)⟫_ℂ =
          ⟪W (s.vec i), T (W (s.vec i))⟫_ℂ
        calc
          _ = ⟪V (W (s.vec i)), (inverseChannel V ρ).pull T (V (W (s.vec i)))⟫_ℂ :=
            congrArg (fun x : L.E => ⟪x, (inverseChannel V ρ).pull T x⟫_ℂ) (hvec i).symm
          _ = _ := by rw [inverseChannel_on_range, V.inner_map_map]
  · change ⟪W (s.vec i), W (s.vec j)⟫_ℂ = 0
    rw [← V.inner_map_map, hvec, hvec, hs.2 i j hij]
  · change ‖W (s.vec i)‖ ^ 2 = ‖s.vec i‖ ^ 2
    rw [hnorm]

/-- Isometric inclusion preserves the entropy supremum, including infinite entropy. -/
theorem vonNeumann_isometry {ρ : State K} {σ : State L} (h : Reduced (isometry V) ρ σ) :
    vonNeumann σ = vonNeumann ρ := by
  unfold vonNeumann
  apply le_antisymm
  · refine iSup_le fun s => ?_
    obtain ⟨r, hr, hw⟩ := diagonalizes_isometry_backward V h s.property
    calc
      _ = ∑' i, ENNReal.ofReal (entropyWeight (wt r i)) :=
        tsum_congr fun i => congrArg (ENNReal.ofReal ∘ entropyWeight) (hw i).symm
      _ ≤ _ := le_iSup (fun q : {q // Diagonalizes ρ q} =>
        ∑' i, ENNReal.ofReal (entropyWeight (wt q.val i))) ⟨r, hr⟩
  · refine iSup_le fun r => ?_
    obtain ⟨s, hs, hw⟩ := diagonalizes_isometry_forward V h r.property
    calc
      _ = ∑' i, ENNReal.ofReal (entropyWeight (wt s i)) :=
        tsum_congr fun i => congrArg (ENNReal.ofReal ∘ entropyWeight) (hw i).symm
      _ ≤ _ := le_iSup (fun q : {q // Diagonalizes σ q} =>
        ∑' i, ENNReal.ofReal (entropyWeight (wt q.val i))) ⟨s, hs⟩

theorem EntropyRead_isometry {ρ : State K} {σ : State L} (h : Reduced (isometry V) ρ σ)
    (s : ℝ) : EntropyRead σ s ↔ EntropyRead ρ s := by
  unfold EntropyRead
  rw [vonNeumann_isometry V h]
  apply and_congr_left'
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨q, hq, _⟩ := diagonalizes_isometry_backward V h hr
    exact ⟨q, hq⟩
  · rintro ⟨r, hr⟩
    obtain ⟨q, hq, _⟩ := diagonalizes_isometry_forward V h hr
    exact ⟨q, hq⟩

theorem predual_isometry {ρ σ : State K} {ρ' σ' : State L}
    (hρ : Reduced (isometry V) ρ ρ') (hσ : Reduced (isometry V) σ σ') :
    predual ρ' σ' = predual ρ σ := by
  apply le_antisymm
  · have hp (T : Op L) : (inclusionChannel V).pull T = isometry V T := by
      change (sandwich V.toContinuousLinearMap + sandwich (0 : Between K L)) T = _
      rw [add_apply, sandwichZero, add_zero]
      rfl
    exact predual_reduced (inclusionChannel V) (fun T => by rw [hp]; exact hρ T)
      (fun T => by rw [hp]; exact hσ T)
  · exact predual_reduced (inverseChannel V ρ)
      (fun T => by rw [hρ ((inverseChannel V ρ).pull T), inverseChannel_left])
      (fun T => by rw [hσ ((inverseChannel V ρ).pull T), inverseChannel_left])

end QG.Scalar.Records
