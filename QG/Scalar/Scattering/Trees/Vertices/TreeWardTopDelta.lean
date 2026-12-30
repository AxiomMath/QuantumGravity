import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearJet

/-! Changes at a top subset of a square-free coefficient calculation. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} {A : Finset ι}

def AgreeBelow {M : Type} (A : Finset ι) (f g : Finset ι → M) : Prop :=
  ∀ B ⊂ A, f B = g B

def TopDelta {M : Type} [Add M] (A : Finset ι) (f g : Finset ι → M) (δ : M) : Prop :=
  AgreeBelow A f g ∧ f A = g A + δ

theorem AgreeBelow.delta {M : Type} [AddCommGroup M] {f g : Finset ι → M}
    (h : AgreeBelow A f g) : TopDelta A f g (f A - g A) := by
  refine ⟨h, ?_⟩
  abel

theorem TopDelta.zero {M : Type} [AddZeroClass M] (f : Finset ι → M) : TopDelta A f f 0 :=
  ⟨fun _ _ => rfl, (add_zero _).symm⟩

theorem TopDelta.map {M N : Type} [Add M] [Add N] (L : M → N)
    (hL : ∀ a b, L (a + b) = L a + L b) {f g : Finset ι → M} {δ : M}
    (h : TopDelta A f g δ) : TopDelta A (L ∘ f) (L ∘ g) (L δ) := by
  refine ⟨fun B hB => congrArg L (h.1 B hB), ?_⟩
  simp only [Function.comp_apply, h.2, hL]

theorem TopDelta.add {M : Type} [AddCommMonoid M] {f f' g g' : Finset ι → M}
    {df dg : M} (hf : TopDelta A f' f df) (hg : TopDelta A g' g dg) :
    TopDelta A (fun B => f' B + g' B) (fun B => f B + g B) (df + dg) := by
  refine ⟨fun B hB => by simp only [hf.1 B hB, hg.1 B hB], ?_⟩
  simp only [hf.2, hg.2]
  abel

theorem TopDelta.sub {M : Type} [AddCommGroup M] {f f' g g' : Finset ι → M}
    {df dg : M} (hf : TopDelta A f' f df) (hg : TopDelta A g' g dg) :
    TopDelta A (fun B => f' B - g' B) (fun B => f B - g B) (df - dg) := by
  refine ⟨fun B hB => by simp only [hf.1 B hB, hg.1 B hB], ?_⟩
  simp only [hf.2, hg.2]
  abel

theorem TopDelta.sum {M τ : Type} [AddCommMonoid M] (s : Finset τ)
    {f g : τ → Finset ι → M} {δ : τ → M}
    (h : ∀ j ∈ s, TopDelta A (f j) (g j) (δ j)) :
    TopDelta A (fun B => ∑ j ∈ s, f j B) (fun B => ∑ j ∈ s, g j B) (∑ j ∈ s, δ j) :=
  ⟨fun B hB => Finset.sum_congr rfl fun j hj => (h j hj).1 B hB,
    (Finset.sum_congr rfl fun j hj => (h j hj).2).trans Finset.sum_add_distrib⟩

theorem TopDelta.jetD {d : Finset ι → Index → ℂ} (i : Index)
    {f' f : Finset ι → ℂ} {δ : ℂ} (h : TopDelta A f' f δ) :
    TopDelta A (jetD d i f') (jetD d i f) (d A i * δ) :=
  ⟨fun B hB => congrArg (d B i * ·) (h.1 B hB),
    by change d A i * f' A = _; rw [h.2, mul_add]; rfl⟩

variable [DecidableEq ι]

theorem TopDelta.convolution {M N R : Type} [Add M] [Add N] [AddCommGroup R]
    (hA : A.Nonempty) (op : M → N → R) (hL : ∀ x y z, op (x + y) z = op x z + op y z)
    (hR : ∀ x y z, op x (y + z) = op x y + op x z)
    {f' f : Finset ι → M} {g' g : Finset ι → N} {df : M} {dg : N}
    (hf : TopDelta A f' f df) (hg : TopDelta A g' g dg) :
    TopDelta A (fun C => ∑ B ∈ C.powerset, op (f' B) (g' (C \ B)))
      (fun C => ∑ B ∈ C.powerset, op (f B) (g (C \ B))) (op (f ∅) dg + op df (g ∅)) := by
  constructor
  · intro C hC
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [hf.1 B ((Finset.mem_powerset.mp hB).trans_ssubset hC),
      hg.1 _ (Finset.sdiff_subset.trans_ssubset hC)]
  · dsimp only
    have h0 : (∅ : Finset ι) ⊂ A := Finset.empty_ssubset.mpr hA
    have he (B : Finset ι) (hB : B ∈ A.powerset) :
        op (f' B) (g' (A \ B)) = op (f B) (g (A \ B)) +
          (if B = ∅ then op (f ∅) dg else 0) + (if B = A then op df (g ∅) else 0) := by
      by_cases hB0 : B = ∅
      · subst B
        simp only [Finset.sdiff_empty, hf.1 _ h0, hg.2, hR, ite_true, hA.ne_empty.symm,
          ite_false, add_zero]
      by_cases hBA : B = A
      · subst B
        simp only [Finset.sdiff_self, hg.1 _ h0, hf.2, hL, hB0, ite_false, ite_true, add_zero]
      have hBs : B ⊆ A := Finset.mem_powerset.mp hB
      have hBp : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hBs, hBA⟩
      have hD : A \ B ⊂ A := Finset.sdiff_ssubset hBs (Finset.nonempty_iff_ne_empty.mpr hB0)
      rw [hf.1 _ hBp, hg.1 _ hD]
      simp [hB0, hBA]
    calc
      _ = ∑ B ∈ A.powerset, (op (f B) (g (A \ B)) +
          (if B = ∅ then op (f ∅) dg else 0) + (if B = A then op df (g ∅) else 0)) :=
        Finset.sum_congr rfl he
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_powerset,
          Finset.empty_subset, Finset.Subset.refl, ite_true]
        abel

theorem TopDelta.jetMul (hA : A.Nonempty) {f' f g' g : Finset ι → ℂ} {df dg : ℂ}
    (hf : TopDelta A f' f df) (hg : TopDelta A g' g dg) :
    TopDelta A (jetMul f' g') (jetMul f g) (f ∅ * dg + df * g ∅) :=
  hf.convolution hA (· * ·) add_mul mul_add hg

theorem TopDelta.jetMatrixMul (hA : A.Nonempty) {f' f g' g : JetTensor ι ℂ}
    {df dg : CTensor} (hf : TopDelta A f' f df) (hg : TopDelta A g' g dg) :
    TopDelta A (jetMatrixMul f' g') (jetMatrixMul f g) (f ∅ * dg + df * g ∅) :=
  hf.convolution hA (· * ·) Matrix.add_mul Matrix.mul_add hg

theorem TopDelta.jetMatrixScale (hA : A.Nonempty) {f' f : Finset ι → ℂ} {g' g : JetTensor ι ℂ}
    {df : ℂ} {dg : CTensor} (hf : TopDelta A f' f df) (hg : TopDelta A g' g dg) :
    TopDelta A (jetMatrixScale f' g') (jetMatrixScale f g) (f ∅ • dg + df • g ∅) :=
  hf.convolution hA (· • ·) add_smul smul_add hg

omit [DecidableEq ι] in
theorem TopDelta.entry {f' f : JetTensor ι ℂ} {df : CTensor}
    (hf : TopDelta A f' f df) (i j : Index) :
    TopDelta A (fun B => f' B i j) (fun B => f B i j) (df i j) :=
  hf.map (fun M : CTensor => M i j) (fun _ _ => rfl)

omit [DecidableEq ι] in
theorem TopDelta.matrix {f' f : JetTensor ι ℂ} {df : CTensor}
    (hf : ∀ i j, TopDelta A (fun B => f' B i j) (fun B => f B i j) (df i j)) :
    TopDelta A f' f df :=
  ⟨fun B hB => Matrix.ext fun i j => (hf i j).1 B hB,
    Matrix.ext fun i j => (hf i j).2⟩

theorem AgreeBelow.inverseMetric {g' g : JetTensor ι ℂ} (h : AgreeBelow A g' g) :
    AgreeBelow A (inverseMetricJet g') (inverseMetricJet g) := by
  intro C
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro hC
    obtain rfl | hne := C.eq_empty_or_nonempty
    · simp
    rw [inverseMetricJet_nonempty g' C hne, inverseMetricJet_nonempty g C hne]
    congr 2
    refine Finset.sum_congr rfl fun B hB => ?_
    have hB' := Finset.mem_ssubsets.mp hB
    rw [ih B hB' (hB'.trans hC), h _ (Finset.sdiff_subset.trans_ssubset hC)]

theorem AgreeBelow.metricDeterminant {g' g : JetTensor ι ℂ} (h : AgreeBelow A g' g) :
    AgreeBelow A (metricDeterminantJet g') (metricDeterminantJet g) := by
  intro B hB
  simp only [metricDeterminantJet]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun D hD =>
    Finset.sum_congr rfl fun E hE => ?_
  have hD' : D ⊆ B := (Finset.mem_powerset.mp hD).trans Finset.sdiff_subset
  have hE' : E ⊆ B := (Finset.mem_powerset.mp hE).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  rw [h _ ((Finset.mem_powerset.mp hC).trans_ssubset hB), h _ (hD'.trans_ssubset hB),
    h _ (hE'.trans_ssubset hB), h _ (Finset.sdiff_subset.trans
      (Finset.sdiff_subset.trans Finset.sdiff_subset) |>.trans_ssubset hB)]

theorem AgreeBelow.volume {d' d : Finset ι → ℂ} (h : AgreeBelow A d' d) (half : ℂ) :
    AgreeBelow A (volumeFactorJetWithHalf half d') (volumeFactorJetWithHalf half d) := by
  intro C
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro hC
    obtain rfl | hne := C.eq_empty_or_nonempty
    · simp
    rw [volumeFactorJetWithHalf_nonempty half d' C hne, volumeFactorJetWithHalf_nonempty half d C hne, h C hC]
    congr 2
    refine Finset.sum_congr rfl fun B hB => ?_
    have hB' := Finset.mem_ssubsets.mp (Finset.mem_erase.mp hB).2
    have hDb : C \ B ⊂ C := Finset.sdiff_ssubset hB'.subset
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1)
    rw [ih B hB' (hB'.trans hC), ih _ hDb (hDb.trans hC)]

end QG.Scalar.Scattering
