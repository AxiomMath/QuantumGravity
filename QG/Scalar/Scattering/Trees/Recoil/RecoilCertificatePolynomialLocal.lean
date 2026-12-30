import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialMasks

/-! Congruence on the subsets used at a single Euler stage. -/
namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel
open RecoilCertificate (Slot Subset)

def Agree {V : Type} (k : ℕ) (f g : Subset → V) : Prop :=
  ∀ A, A.card ≤ k → f A = g A

namespace Agree

variable {V : Type} {k : ℕ} {f g m : Subset → V}

theorem refl (f : Subset → V) : Agree k f f := fun _ _ => rfl

theorem of_eq (h : f = g) : Agree k f g := h ▸ refl f

theorem symm (h : Agree k f g) : Agree k g f := fun A hA => (h A hA).symm

theorem trans (h₁ : Agree k f g) (h₂ : Agree k g m) : Agree k f m :=
  fun A hA => (h₁ A hA).trans (h₂ A hA)

theorem map {W : Type} (h : Agree k f g) (F : V → W) :
    Agree k (fun A => F (f A)) (fun A => F (g A)) := fun A hA => congrArg F (h A hA)

theorem map₂ {W X : Type} {u v : Subset → W} (h : Agree k f g) (h' : Agree k u v)
    (F : V → W → X) :
    Agree k (fun A => F (f A) (u A)) (fun A => F (g A) (v A)) := by
  intro A hA
  change F (f A) (u A) = F (g A) (v A)
  rw [h A hA, h' A hA]

theorem atSubset (h : Agree k f g) {A B : Subset} (hBA : B ⊆ A) (hA : A.card ≤ k) :
    f B = g B := h B ((Finset.card_le_card hBA).trans hA)

end Agree

variable {K : Type} [CommRing K]
variable {k : ℕ}
local notation "Tensor" => JetTensor RecoilCertificate.Slot K

theorem mul_agrees {f f' g g' : Subset → K}
    (hf : Agree k f f') (hg : Agree k g g') :
    Agree k (jetMul f g) (jetMul f' g') := by
  intro A hA
  unfold jetMul
  exact Finset.sum_congr rfl fun B hB => by
    rw [hf.atSubset (Finset.mem_powerset.mp hB) hA, hg.atSubset Finset.sdiff_subset hA]

theorem matrixMul_agrees {f f' g g' : Tensor}
    (hf : Agree k f f') (hg : Agree k g g') :
    Agree k (jetMatrixMul f g) (jetMatrixMul f' g') := by
  intro A hA
  unfold jetMatrixMul
  exact Finset.sum_congr rfl fun B hB => by
    rw [hf.atSubset (Finset.mem_powerset.mp hB) hA, hg.atSubset Finset.sdiff_subset hA]

theorem matrixScale_agrees {f f' : Subset → K} {g g' : Tensor}
    (hf : Agree k f f') (hg : Agree k g g') :
    Agree k (jetMatrixScale f g) (jetMatrixScale f' g') := by
  intro A hA
  unfold jetMatrixScale
  exact Finset.sum_congr rfl fun B hB => by
    rw [hf.atSubset (Finset.mem_powerset.mp hB) hA, hg.atSubset Finset.sdiff_subset hA]

theorem trace_agrees {h h' f f' : Tensor}
    (hh : Agree k h h') (hf : Agree k f f') :
    Agree k (jetTrace h f) (jetTrace h' f') := by
  intro A hA
  unfold jetTrace
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_agrees (hh.map (fun M => M i j)) (hf.map (fun M => M i j)) A hA

theorem det_agrees {g g' : Tensor} (hg : Agree k g g') :
    Agree k (metricDeterminantJet g) (metricDeterminantJet g') := by
  intro A hA
  unfold metricDeterminantJet
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun z : K => ((Equiv.Perm.sign σ : ℤ) : K) * z)
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro C hC
  apply Finset.sum_congr rfl
  intro D hD
  have hdiff₁ : A \ B ⊆ A := Finset.sdiff_subset
  have hdiff₂ : (A \ B) \ C ⊆ A := Finset.sdiff_subset.trans hdiff₁
  rw [hg.atSubset (Finset.mem_powerset.mp hB) hA,
    hg.atSubset ((Finset.mem_powerset.mp hC).trans hdiff₁) hA,
    hg.atSubset ((Finset.mem_powerset.mp hD).trans hdiff₂) hA,
    hg.atSubset (Finset.sdiff_subset.trans hdiff₂) hA]

theorem inverse_agrees {g g' h : Tensor} (hg : Agree k g g')
    (hh : ∀ A, A.card ≤ k → h A =
      if A.Nonempty then -(∑ B ∈ A.ssubsets, h B * g (A \ B)) * metricEta else metricEta) :
    Agree k h (inverseMetricJet g') := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hA
    obtain rfl | hnon := A.eq_empty_or_nonempty
    · rw [inverseMetricJet_empty, hh ∅ hA]
      simp
    rw [hh A hA, ite_eq_left hnon, inverseMetricJet_nonempty g' A hnon]
    apply congrArg (fun M : Matrix Index Index K => -M * metricEta)
    apply Finset.sum_congr rfl
    intro B hB
    have hBA := Finset.mem_ssubsets.mp hB
    rw [ih B hBA ((Finset.card_le_card hBA.subset).trans hA), hg.atSubset Finset.sdiff_subset hA]

theorem volume_agrees (half : K) {d d' v : Subset → K} (hd : Agree k d d')
    (hv : ∀ A, A.card ≤ k → v A =
      if A.Nonempty then (-d A - ∑ B ∈ A.ssubsets.erase ∅, v B * v (A \ B)) * half else 1) :
    Agree k v (volumeFactorJetWithHalf half d') := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hA
    obtain rfl | hnon := A.eq_empty_or_nonempty
    · rw [volumeFactorJetWithHalf_empty, hv ∅ hA]
      simp
    rw [hv A hA, ite_eq_left hnon, volumeFactorJetWithHalf_nonempty half d' A hnon, hd A hA]
    apply congrArg (fun z : K => (-d' A - z) * half)
    apply Finset.sum_congr rfl
    intro B hB
    obtain ⟨hn, hp⟩ := Finset.mem_erase.mp hB
    have hBA := Finset.mem_ssubsets.mp hp
    have hcomp := Finset.sdiff_ssubset hBA.subset (Finset.nonempty_iff_ne_empty.mpr hn)
    rw [ih B hBA ((Finset.card_le_card hBA.subset).trans hA),
      ih (A \ B) hcomp ((Finset.card_le_card hcomp.subset).trans hA)]

theorem christoffel_agrees (half : K) (d : Subset → Index → K) {g g' h h' : Tensor}
    (hg : Agree k g g') (hh : Agree k h h') (a i j : Index) :
    Agree k (jetChristoffel half d g h a i j) (jetChristoffel half d g' h' a i j) := by
  intro A hA
  unfold jetChristoffel
  apply congrArg (fun z : K => half * z)
  apply Finset.sum_congr rfl
  intro b _
  refine mul_agrees (hh.map (fun M => M a b)) (fun B hB => ?_) A hA
  simp only [jetD, hg B hB]

theorem ricci_agrees (d : Subset → Index → K)
    {Γ Γ' : Index → Index → Index → Subset → K}
    (hΓ : ∀ a i j, Agree k (Γ a i j) (Γ' a i j)) :
    Agree k (jetRicci d Γ) (jetRicci d Γ') := by
  intro A hA
  funext i j
  simp only [jetRicci, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [jetD, hΓ a j i A hA, hΓ a a i A hA]
  apply congrArg (fun z : K => (d A a * Γ' a j i A - d A j * Γ' a a i A) + z)
  exact Finset.sum_congr rfl fun b _ => by
    rw [mul_agrees (hΓ a a b) (hΓ b j i) A hA, mul_agrees (hΓ a j b) (hΓ b a i) A hA]

theorem box_agrees (d : Subset → Index → K) (φ : Subset → K)
    {h h' : Tensor} {Γ Γ' : Index → Index → Index → Subset → K}
    (hh : Agree k h h') (hΓ : ∀ a i j, Agree k (Γ a i j) (Γ' a i j)) :
    Agree k (jetBox d h Γ φ) (jetBox d h' Γ' φ) := by
  intro A hA
  unfold jetBox
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_agrees (hh.map (fun M => M i j)) (fun B hB => ?_) A hA
  apply congrArg (fun z : K => jetD d i (jetD d j φ) B - z)
  exact Finset.sum_congr rfl fun a _ => mul_agrees (hΓ a i j) (Agree.refl _) B hB

end QG.Scalar.Scattering.RecoilCertificatePolynomial
