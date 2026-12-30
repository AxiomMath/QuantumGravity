import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! The Euler coefficient on a slot uses only the Fourier multipliers of its subsets. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

private theorem jetSumLocal {A B : Finset ι} (hB : B ⊆ A)
    {M N S : Type} [AddCommMonoid S] (op : M → N → S) {f f' : Finset ι → M}
    {g g' : Finset ι → N} (hf : ∀ C ⊆ A, f' C = f C) (hg : ∀ C ⊆ A, g' C = g C) :
    (∑ C ∈ B.powerset, op (f' C) (g' (B \ C))) = ∑ C ∈ B.powerset, op (f C) (g (B \ C)) := by
  apply Finset.sum_congr rfl
  intro C hC
  rw [hf C ((Finset.mem_powerset.mp hC).trans hB), hg _ (Finset.sdiff_subset.trans hB)]

set_option maxHeartbeats 1200000 in
theorem jetEulerAt_local_multiplier (A : Finset ι) (v α half phase : ℂ)
    {d d' : Finset ι → Index → ℂ} (hd : ∀ B ⊆ A, d' B = d B) (u : Finset ι → Mode)
    {B : Finset ι} (hB : B ⊆ A) :
    jetEulerAt v α half phase d' u B = jetEulerAt v α half phase d u B := by
  let g := jetMetric v u
  let h := inverseMetricJet g
  let Γ := jetChristoffel half d g h
  let Γ' := jetChristoffel half d' g h
  let φ := fun C => (u C).2
  let R := fun C => phase • jetRicci d Γ C
  let R' := fun C => phase • jetRicci d' Γ' C
  let T := fun C => phase • jetGradProduct d φ C
  let T' := fun C => phase • jetGradProduct d' φ C
  let V := volumeFactorJetWithHalf half (metricDeterminantJet g)
  let O := fun C => phase * jetBox d h Γ φ C
  let O' := fun C => phase * jetBox d' h Γ' φ C
  have hm {f f' e e' : Finset ι → ℂ} {C : Finset ι} (hC : C ⊆ A)
      (hf : ∀ D ⊆ A, f' D = f D) (he : ∀ D ⊆ A, e' D = e D) :
      jetMul f' e' C = jetMul f e C := jetSumLocal hC (· * ·) hf he
  have hms {f f' : Finset ι → ℂ} {e e' : JetTensor ι ℂ} {C : Finset ι} (hC : C ⊆ A)
      (hf : ∀ D ⊆ A, f' D = f D) (he : ∀ D ⊆ A, e' D = e D) :
      jetMatrixScale f' e' C = jetMatrixScale f e C := jetSumLocal hC (· • ·) hf he
  have hmm {f f' e e' : JetTensor ι ℂ} {C : Finset ι} (hC : C ⊆ A)
      (hf : ∀ D ⊆ A, f' D = f D) (he : ∀ D ⊆ A, e' D = e D) :
      jetMatrixMul f' e' C = jetMatrixMul f e C := jetSumLocal hC (· * ·) hf he
  have hΓ (a i j : Index) (C : Finset ι) (hC : C ⊆ A) : Γ' a i j C = Γ a i j C := by
    dsimp only [Γ', Γ, jetChristoffel]
    congr 1
    refine Finset.sum_congr rfl fun b _ => hm hC (fun _ _ => rfl) ?_
    intro D hD
    simp only [jetD, hd D hD]
  have hR (C : Finset ι) (hC : C ⊆ A) : R' C = R C := by
    dsimp only [R', R]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [jetRicci, Matrix.of_apply, jetD, hd C hC, hΓ _ _ _ C hC]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    exact congrArg₂ Sub.sub (hm hC (hΓ a a b) (hΓ b j i))
      (hm hC (hΓ a j b) (hΓ b a i))
  have hT (C : Finset ι) (hC : C ⊆ A) : T' C = T C := by
    dsimp only [T', T]
    congr 1
    apply Matrix.ext
    intro i j
    exact hm hC
      (fun D hD => by simp only [jetD, hd D hD]) (fun D hD => by simp only [jetD, hd D hD])
  have hO (C : Finset ι) (hC : C ⊆ A) : O' C = O C := by
    dsimp only [O', O, jetBox]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      hm hC (fun _ _ => rfl) ?_
    intro D hD
    simp only [jetD, hd D hD]
    congr 1
    refine Finset.sum_congr rfl fun a _ => hm hD (hΓ a i j) ?_
    intro K hK
    simp only [jetD, hd K hK]
  have htrace {L L' : JetTensor ι ℂ} (hL : ∀ C ⊆ A, L' C = L C) (C : Finset ι)
      (hC : C ⊆ A) : jetTraceAdjust half g h L' C = jetTraceAdjust half g h L C := by
    dsimp only [jetTraceAdjust]
    rw [hL C hC]
    congr 1
    refine hms hC ?_ (fun _ _ => rfl)
    intro D hD
    unfold jetTrace
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      hm hD (fun _ _ => rfl) (fun K hK => by rw [hL K hK])
  let J := fun C => -α • jetTraceAdjust half g h R C + half • jetTraceAdjust half g h T C
  let J' := fun C => -α • jetTraceAdjust half g h R' C + half • jetTraceAdjust half g h T' C
  have hJ (C : Finset ι) (hC : C ⊆ A) : J' C = J C := by
    simp only [J', J, htrace hR C hC, htrace hT C hC]
  change jetEuler v α half g h R' T' V O' B = jetEuler v α half g h R T V O B
  apply Prod.ext
  · change jetMatrixScale V (fun C => v • jetMatrixMul (jetMatrixMul h J') h C) B =
      jetMatrixScale V (fun C => v • jetMatrixMul (jetMatrixMul h J) h C) B
    refine hms hB (fun _ _ => rfl) ?_
    intro C hC
    apply congrArg (v • ·)
    refine hmm hC ?_ (fun _ _ => rfl)
    exact fun D hD => hmm hD (fun _ _ => rfl) hJ
  · exact hm hB (fun _ _ => rfl) hO

theorem derivativeMultiplier_update_off (k : ι → Four) (l : ι) (q : Four) {A : Finset ι}
    (hl : l ∉ A) : derivativeMultiplier (Function.update k l q) A = derivativeMultiplier k A := by
  have he : (∑ i ∈ A, Function.update k l q i) = ∑ i ∈ A, k i := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a ≠ l := fun he => hl (he ▸ ha)
    simp [hne]
  funext i
  simp only [derivativeMultiplier, he]

end QG.Scalar.Scattering
