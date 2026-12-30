import QG.Scalar.Scattering.Trees.Vertices.WardStationaryStep

/-! Restricting the finite current to a subset of labels commutes with its evaluation. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem mapped_powerset (e : ι ↪ κ) (A : Finset ι) :
    (A.map e).powerset = A.powerset.map (Finset.mapEmbedding e).toEmbedding := by
  rw [Finset.map_eq_image, Finset.powerset_image, Finset.map_eq_image]
  exact congrArg (fun f => A.powerset.image f) (funext fun B => (Finset.map_eq_image e B).symm)

private theorem mapped_ssubsets (e : ι ↪ κ) (A : Finset ι) :
    (A.map e).ssubsets = A.ssubsets.map (Finset.mapEmbedding e).toEmbedding := by
  rw [Finset.ssubsets, Finset.ssubsets, mapped_powerset, Finset.map_erase]
  rfl

private theorem mapped_proper_nonempty (e : ι ↪ κ) (A : Finset ι) :
    (A.map e).ssubsets.erase ∅ =
      (A.ssubsets.erase ∅).map (Finset.mapEmbedding e).toEmbedding := by
  rw [mapped_ssubsets, Finset.map_erase]
  change _ = (A.ssubsets.map (Finset.mapEmbedding e).toEmbedding).erase ((∅ : Finset ι).map e)
  rw [Finset.map_empty]

omit [DecidableEq ι] in
private theorem sum_mapped_powerset {M : Type} [AddCommMonoid M] (e : ι ↪ κ)
    (A : Finset ι) (f : Finset κ → M) :
    (∑ B ∈ (A.map e).powerset, f B) = ∑ B ∈ A.powerset, f (B.map e) := by
  rw [mapped_powerset, Finset.sum_map]
  rfl

private theorem restrict_inverse (e : ι ↪ κ) (g : JetTensor κ ℂ) (A : Finset ι) :
    inverseMetricJet g (A.map e) = inverseMetricJet (fun B => g (B.map e)) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp only [Finset.map_empty, inverseMetricJet_empty]
    rw [inverseMetricJet_nonempty _ _ (hA.map), inverseMetricJet_nonempty _ _ hA,
      mapped_ssubsets, Finset.sum_map]
    apply congrArg (fun H : CTensor => -H * metricEta)
    refine Finset.sum_congr rfl fun B hB => ?_
    change inverseMetricJet g (B.map e) * g (A.map e \ B.map e) = _
    rw [← Finset.map_sdiff, ih B (Finset.mem_ssubsets.mp hB)]

private theorem restrict_determinant (e : ι ↪ κ) (g : JetTensor κ ℂ) (A : Finset ι) :
    metricDeterminantJet g (A.map e) = metricDeterminantJet (fun B => g (B.map e)) A := by
  simp only [metricDeterminantJet, sum_mapped_powerset, ← Finset.map_sdiff]

private theorem restrict_volume (e : ι ↪ κ) (half : ℂ) (d : Finset κ → ℂ) (A : Finset ι) :
    volumeFactorJetWithHalf half d (A.map e) =
      volumeFactorJetWithHalf half (fun B => d (B.map e)) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp only [Finset.map_empty, volumeFactorJetWithHalf_empty]
    rw [volumeFactorJetWithHalf_nonempty _ _ _ (hA.map),
      volumeFactorJetWithHalf_nonempty _ _ _ hA, mapped_proper_nonempty, Finset.sum_map]
    apply congrArg (fun s : ℂ => (-d (A.map e) - s) * half)
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hB₀, hBproper⟩ := Finset.mem_erase.mp hB
    have hBA := Finset.mem_ssubsets.mp hBproper
    have hRest := Finset.sdiff_ssubset hBA.subset (Finset.nonempty_iff_ne_empty.mpr hB₀)
    change volumeFactorJetWithHalf half d (B.map e) *
      volumeFactorJetWithHalf half d (A.map e \ B.map e) = _
    rw [← Finset.map_sdiff, ih B hBA, ih (A \ B) hRest]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem restrict_diff (e : ι ↪ κ) (k : κ → Four) (A : Finset ι) (i : Index) :
    derivativeMultiplier k (A.map e) i = derivativeMultiplier (k ∘ e) A i := by
  simp only [derivativeMultiplier, Finset.sum_map, Function.comp_apply]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem restrict_squareMass (e : ι ↪ κ) (k : κ → Four) (A : Finset ι) :
    squareMass k (A.map e) = squareMass (k ∘ e) A := by
  simp only [squareMass, Finset.sum_map, Function.comp_apply]

private theorem restrict_mul (e : ι ↪ κ) (f g : Finset κ → ℂ) (A : Finset ι) :
    jetMul f g (A.map e) = jetMul (fun B => f (B.map e)) (fun B => g (B.map e)) A := by
  simp only [jetMul, sum_mapped_powerset, ← Finset.map_sdiff]

private theorem restrict_matrix_mul (e : ι ↪ κ) (f g : JetTensor κ ℂ) (A : Finset ι) :
    jetMatrixMul f g (A.map e) =
      jetMatrixMul (fun B => f (B.map e)) (fun B => g (B.map e)) A := by
  simp only [jetMatrixMul, sum_mapped_powerset, ← Finset.map_sdiff]

private theorem restrict_matrix_scale (e : ι ↪ κ) (f : Finset κ → ℂ)
    (g : JetTensor κ ℂ) (A : Finset ι) :
    jetMatrixScale f g (A.map e) =
      jetMatrixScale (fun B => f (B.map e)) (fun B => g (B.map e)) A := by
  simp only [jetMatrixScale, sum_mapped_powerset, ← Finset.map_sdiff]

private theorem restrict_christoffel (e : ι ↪ κ) (half : ℂ) (d : Finset κ → Index → ℂ)
    (g h : JetTensor κ ℂ) (a i j : Index) (A : Finset ι) :
    jetChristoffel half d g h a i j (A.map e) =
      jetChristoffel half (fun B => d (B.map e))
        (fun B => g (B.map e)) (fun B => h (B.map e)) a i j A := by
  simp only [jetChristoffel, restrict_mul, jetD]

private theorem restrict_ricci (e : ι ↪ κ) (d : Finset κ → Index → ℂ)
    (Γ : Index → Index → Index → Finset κ → ℂ) (A : Finset ι) :
    jetRicci d Γ (A.map e) =
      jetRicci (fun B => d (B.map e)) (fun a i j B => Γ a i j (B.map e)) A := by
  simp only [jetRicci, restrict_mul, jetD]

private theorem restrict_gradient (e : ι ↪ κ) (d : Finset κ → Index → ℂ)
    (φ : Finset κ → ℂ) (A : Finset ι) :
    jetGradProduct d φ (A.map e) =
      jetGradProduct (fun B => d (B.map e)) (fun B => φ (B.map e)) A := by
  simp only [jetGradProduct, restrict_mul, jetD]
  rfl

private theorem restrict_box (e : ι ↪ κ) (d : Finset κ → Index → ℂ)
    (h : JetTensor κ ℂ) (Γ : Index → Index → Index → Finset κ → ℂ) (φ : Finset κ → ℂ)
    (A : Finset ι) :
    jetBox d h Γ φ (A.map e) =
      jetBox (fun B => d (B.map e)) (fun B => h (B.map e))
        (fun a i j B => Γ a i j (B.map e)) (fun B => φ (B.map e)) A := by
  simp only [jetBox, restrict_mul, jetD]
  rfl

private theorem restrict_adjust (e : ι ↪ κ) (half : ℂ) (g h R : JetTensor κ ℂ)
    (A : Finset ι) :
    jetTraceAdjust half g h R (A.map e) =
      jetTraceAdjust half (fun B => g (B.map e)) (fun B => h (B.map e))
        (fun B => R (B.map e)) A := by
  simp only [jetTraceAdjust, restrict_matrix_scale, jetTrace, restrict_mul]

private theorem restrict_assembly (e : ι ↪ κ) (vertex α half : ℂ) (g h R T : JetTensor κ ℂ)
    (volume box : Finset κ → ℂ) (A : Finset ι) :
    jetEuler vertex α half g h R T volume box (A.map e) =
      jetEuler vertex α half (fun B => g (B.map e)) (fun B => h (B.map e))
        (fun B => R (B.map e)) (fun B => T (B.map e))
        (fun B => volume (B.map e)) (fun B => box (B.map e)) A := by
  simp only [jetEuler, restrict_matrix_scale, restrict_matrix_mul, restrict_adjust, restrict_mul]

private theorem restrict_euler (e : ι ↪ κ) (c : Constants) (k : κ → Four)
    (U : Finset κ → Mode) (A : Finset ι) :
    wardEuler c k U (A.map e) = wardEuler c (k ∘ e) (fun B => U (B.map e)) A := by
  have hd : (fun B : Finset ι => derivativeMultiplier k (B.map e)) =
      derivativeMultiplier (k ∘ e) :=
    funext fun B => funext (restrict_diff e k B)
  have hg : (fun B : Finset ι => jetMetric (c.vertex : ℂ) U (B.map e)) =
      jetMetric (c.vertex : ℂ) (fun B => U (B.map e)) := by
    funext B
    simp only [jetMetric, Finset.map_eq_empty]
  simp only [wardEuler, jetEulerAt, restrict_assembly, restrict_volume, restrict_determinant,
    restrict_inverse, restrict_ricci, restrict_christoffel, restrict_gradient, restrict_box]
  rw [hd, hg]

variable [Fintype ι] [Fintype κ]

private theorem restrict_seed (e : ι ↪ κ) (u : κ → Mode) (A : Finset ι) :
    jetSeed u (A.map e) = jetSeed (u ∘ e) A := by
  by_cases h : ∃ a, A = {a}
  · obtain ⟨a, rfl⟩ := h
    simp [jetSeed, eq_comm]
  · have hn (a : ι) : A ≠ {a} := fun ha => h ⟨a, ha⟩
    have hm (a : κ) : A.map e ≠ {a} := by
      intro ha
      have hc : A.card = 1 := by simpa only [Finset.card_map, Finset.card_singleton] using
          (congrArg Finset.card ha)
      exact h (Finset.card_eq_one.mp hc)
    simp only [jetSeed, hn, hm, ite_false, Finset.sum_const_zero]

private theorem restrict_partial (e : ι ↪ κ) (c : Constants) (k : κ → Four)
    (u : κ → Mode) (n : ℕ) (A : Finset ι) :
    wardPartial c k u n (A.map e) = wardPartial c (k ∘ e) (u ∘ e) n A := by
  induction n generalizing A with
  | zero => exact restrict_seed e u A
  | succ n ih =>
    change wardPartial c k u n (A.map e) + (if (A.map e).card = n + 2 then
      jetDeDonder (2 : ℂ)⁻¹ (((squareMass k (A.map e))⁻¹ : ℝ) : ℂ)
        (wardEuler c k (wardPartial c k u n) (A.map e)) else 0) =
      wardPartial c (k ∘ e) (u ∘ e) n A + (if A.card = n + 2 then
        jetDeDonder (2 : ℂ)⁻¹ (((squareMass (k ∘ e) A)⁻¹ : ℝ) : ℂ)
          (wardEuler c (k ∘ e) (wardPartial c (k ∘ e) (u ∘ e) n) A) else 0)
    rw [Finset.card_map, ih A, restrict_squareMass, restrict_euler, funext ih]

theorem softRestrict_current {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ↪ κ) (c : Constants) (k : κ → Four) (u : κ → Mode)
    (B : Finset ι) :
    wardEuler c k (wardPartial c k u 1) (B.map e) =
      wardEuler c (k ∘ e) (wardPartial c (k ∘ e) (u ∘ e) 1) B := by
  rw [restrict_euler, funext (restrict_partial e c k u 1)]

end QG.Scalar.Scattering
