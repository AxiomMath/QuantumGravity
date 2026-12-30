import QG.Scalar.Scattering.LateTime.Angles.LateRestExtension
import QG.Scalar.Scattering.LateTime.Angles.LateRowError

/-! A single regularization gives bounds on both orientations of a
conserving row. The exceptional-set estimate is on the product of the
two unit rest measures, before integration in the moving shell. -/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {r s m l : ℕ} {κ δ ρ B J L : ℝ}

structure LateCutKernel (κ : ℝ) (K : KernelRS r s) : Prop where
  forward : LateLabFloor κ K
  backward : LateLabFloor κ (lateReverse K)
  measurable : ∀ i j, Measurable (fun z : Shell r × Shell s => K z.1 z.2 i j)

theorem LateCutKernel.reverse {K : KernelRS r s} (h : LateCutKernel κ K) :
    LateCutKernel κ (lateReverse K) := by
  have he : lateReverse (lateReverse K) = K := by
    funext p q i j
    exact starRingEnd_self_apply _
  refine ⟨h.backward,by rw [he]; exact h.forward,?_⟩
  exact fun j i => Complex.continuous_conj.measurable.comp ((h.measurable i j).comp measurable_swap)

def LateCutError (K H : KernelRS (2+m) (2+l)) (δ L : ℝ) : Prop :=
  ∃ B ≥ (0 : ℝ), ∃ F : Shell (2+m) × Shell (2+l) → ℝ≥0∞, Measurable F ∧
    (∫⁻ z, F z ∂(occupationRestMeasure m).prod (occupationRestMeasure l)) ≤ ENNReal.ofReal L ∧
    ∀ p q, total p = total q → total p ∈ futureCone → (total p).1 ≤ 1 →
      δ ≤ invariantMass (total p) → (∀ a, p a ≠ 0) → (∀ a, q a ≠ 0) → ∀ i j,
      ‖K p q i j‖ ≤ B ∧ ‖H p q i j‖ ≤ B ∧
        ENNReal.ofReal (‖K p q i j - H p q i j‖^2) ≤ F (restShape p,restShape q)

variable {K H : KernelRS (2+m) (2+l)}

theorem LateCutError.reverse (h : LateCutError K H δ L) :
    LateCutError (lateReverse K) (lateReverse H) δ L := by
  obtain ⟨B,hB,F,hF,hL,h⟩ := h
  refine ⟨B,hB,F ∘ Prod.swap,hF.comp measurable_swap,?_,?_⟩
  · rw [← lintegral_prod_swap]
    exact hL
  intro q p ht hq he hm hq' hp' j i
  have hb := h p q ht.symm (ht ▸ hq) (ht ▸ he) (ht ▸ hm) hp' hq' i j
  simpa only [lateReverse,← map_sub,Complex.norm_conj,Function.comp_apply,Prod.swap] using hb

/-- At mass floor δ and regularization scale ρ, J pays for the
first jets and L for the squared error integrated on rest shapes. -/
def LateCutControl (K : KernelRS (2+m) (2+l)) (κ δ ρ J L : ℝ) : Prop :=
  LateCutKernel κ K ∧ ∃ H R, LateCutKernel κ H ∧ LateRestTransport H R ∧
    LateRestExtension R ρ J ∧ LateCutError K H δ L

theorem LateCutControl.reverse (h : LateCutControl K κ δ ρ J L) :
    LateCutControl (lateReverse K) κ δ ρ J L := by
  obtain ⟨hK,H,R,hH,ht,hj,he⟩ := h
  exact ⟨hK.reverse,lateReverse H,lateReverse R,hH.reverse,ht.reverse,hj.reverse,he.reverse⟩

theorem late_cut_inactive (hk : LateCutKernel κ K) (hJ : 0 ≤ J)
    (h : ∀ p q, total p ∈ futureCone → δ ≤ invariantMass (total p) →
      ∀ i j, K p q i j = 0) :
    LateCutControl K κ δ ρ J L := by
  refine ⟨hk,0,0,?_,?_,?_,?_⟩
  · constructor
    · intro p q _ _ _ i j hn
      exact (hn rfl).elim
    · intro p q _ _ _ i j hn
      exact (hn (map_zero _)).elim
    · exact fun _ _ => measurable_const
  · intro p q _ _ _ i j
    simp
  · intro p q _ _ _ _ _ _ _ _
    exact ⟨fun _ => 0,.of_forall (fun _ _ _ _ _ => rfl),
      LateLabJet.zero (.of_forall fun _ => rfl) hJ⟩
  · refine ⟨0,le_rfl,fun _ => 0,measurable_const,?_,?_⟩
    · simp
    intro p q _ hp _ hm _ _ i j
    simp [h p q hp hm i j]

end QG.Scalar.Scattering
