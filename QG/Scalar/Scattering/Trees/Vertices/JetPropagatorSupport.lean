import QG.Scalar.Scattering.Trees.Vertices.JetTreeMap
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Label-by-label degree bounds in the independent propagator variables. -/

noncomputable section
open scoped BigOperators Pointwise Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering

open ScalarModel MvPolynomial

namespace PropagatorSupport

variable {σ ι : Type} [DecidableEq σ] [DecidableEq ι]

abbrev Poly (σ : Type) := MvPolynomial σ ℂ

/-- Every monomial has weight at most the indicated natural number. -/
def WeightBound (w : σ → ℕ) (n : ℕ) (p : Poly σ) : Prop :=
  ∀ m ∈ p.support, Finsupp.weight w m ≤ n

variable {w : σ → ℕ} {n t : ℕ} {p q : Poly σ}

omit [DecidableEq σ] in
theorem WeightBound.mono (hp : WeightBound w n p) (h : n ≤ t) : WeightBound w t p :=
  fun m hm => (hp m hm).trans h

omit [DecidableEq σ] in
theorem WeightBound.const (z : ℂ) : WeightBound w n (C z) := by
  intro m hm
  have he : m = 0 := Finset.mem_singleton.mp (support_monomial_subset hm)
  rw [he, map_zero]
  exact Nat.zero_le _

omit [DecidableEq σ] in
omit [DecidableEq σ] in
theorem WeightBound.zero : WeightBound w n 0 :=
  by intro m hm; simp only [support_zero, Finset.notMem_empty] at hm

omit [DecidableEq σ] in
theorem WeightBound.var (r : σ) : WeightBound w (w r) (X r) := by
  intro m hm
  rw [support_X, Finset.mem_singleton] at hm
  rw [hm, Finsupp.weight_single, one_smul]

theorem WeightBound.add (hp : WeightBound w n p) (hq : WeightBound w n q) :
    WeightBound w n (p + q) := by
  intro m hm
  exact (Finset.mem_union.mp (support_add hm)).elim (hp m) (hq m)

omit [DecidableEq σ] in
theorem WeightBound.neg (hp : WeightBound w n p) : WeightBound w n (-p) := by
  intro m hm
  apply hp
  simpa only [MvPolynomial.mem_support_iff, coeff_neg, neg_ne_zero] using hm

theorem WeightBound.sub (hp : WeightBound w n p) (hq : WeightBound w n q) :
    WeightBound w n (p - q) := by rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem WeightBound.sum {τ : Type} (s : Finset τ) (f : τ → Poly σ)
    (hf : ∀ r ∈ s, WeightBound w n (f r)) : WeightBound w n (∑ r ∈ s, f r) := by
  intro m hm
  obtain ⟨r, hr, hrm⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact hf r hr m hrm

theorem WeightBound.mul (hp : WeightBound w n p) (hq : WeightBound w t q) :
    WeightBound w (n + t) (p * q) := by
  intro m hm
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  rw [map_add]
  exact Nat.add_le_add (hp i hi) (hq j hj)

theorem WeightBound.mul_zeroWeight_left (hp : WeightBound w 0 p) (hq : WeightBound w n q) :
    WeightBound w n (p * q) := by simpa only [zero_add] using hp.mul hq

theorem WeightBound.mul_zeroWeight_right (hp : WeightBound w n p) (hq : WeightBound w 0 q) :
    WeightBound w n (p * q) := hp.mul hq

def slot (l : ι) (A : Finset ι) : ℕ := if l ∈ A then 1 else 0

private theorem slot_split (l : ι) {A B : Finset ι} (hB : B ⊆ A) :
    slot l B + slot l (A \ B) = slot l A := by
  by_cases h : l ∈ B
  · simp [slot, h, hB h]
  · simp [slot, h]

private abbrev SlotBound (w : σ → ℕ) (l : ι) (f : Finset ι → Poly σ) :=
  ∀ A, WeightBound w (slot l A) (f A)

variable {l : ι}

private theorem SlotBound.add {f g : Finset ι → Poly σ} (hf : SlotBound w l f)
    (hg : SlotBound w l g) : SlotBound w l (fun A => f A + g A) :=
  fun A => (hf A).add (hg A)

private theorem SlotBound.sub {f g : Finset ι → Poly σ} (hf : SlotBound w l f)
    (hg : SlotBound w l g) : SlotBound w l (fun A => f A - g A) :=
  fun A => (hf A).sub (hg A)

private theorem SlotBound.sum {τ : Type} (s : Finset τ) {f : τ → Finset ι → Poly σ}
    (hf : ∀ r ∈ s, SlotBound w l (f r)) : SlotBound w l (fun A => ∑ r ∈ s, f r A) :=
  fun A => WeightBound.sum s _ (fun r hr => hf r hr A)

private theorem SlotBound.convolution {f g : Finset ι → Poly σ} (hf : SlotBound w l f)
    (hg : SlotBound w l g) : SlotBound w l (jetMul f g) := by
  intro A
  unfold jetMul
  apply WeightBound.sum
  intro B hB
  rw [← slot_split l (Finset.mem_powerset.mp hB)]
  exact (hf B).mul (hg (A \ B))

private theorem SlotBound.derivative {d : Finset ι → Index → Poly σ}
    (hd : ∀ A i, WeightBound w 0 (d A i)) {f : Finset ι → Poly σ}
    (hf : SlotBound w l f) (i : Index) : SlotBound w l (jetD d i f) :=
  fun A => (hd A i).mul_zeroWeight_left (hf A)

omit [DecidableEq σ] in
private theorem eta_bound (i j : Index) : WeightBound w n ((metricEta : Matrix Index Index (Poly σ)) i j) := by
  unfold metricEta
  rw [Matrix.diagonal_apply]
  split
  · split
    · simpa only [map_neg, map_one] using (WeightBound.const (w := w) (n := n) (-1))
    · simpa only [map_one] using (WeightBound.const (w := w) (n := n) 1)
  · exact WeightBound.zero

private theorem inverseMetric_bound {g : JetTensor ι (Poly σ)}
    (hg : ∀ i j, SlotBound w l (fun A => g A i j)) :
    ∀ i j, SlotBound w l (fun A => inverseMetricJet g A i j) := by
  suffices ∀ A i j, WeightBound w (slot l A) (inverseMetricJet g A i j) from
    fun i j A => this A i j
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro i j
    obtain rfl | hA := A.eq_empty_or_nonempty
    · rw [inverseMetricJet_empty]
      exact eta_bound i j
    rw [inverseMetricJet_nonempty _ A hA, Matrix.mul_apply]
    apply WeightBound.sum
    intro b _
    apply WeightBound.mul_zeroWeight_right _ (eta_bound b j)
    rw [Matrix.neg_apply, Matrix.sum_apply]
    apply WeightBound.neg
    apply WeightBound.sum
    intro B hB
    rw [Matrix.mul_apply, ← slot_split l (Finset.mem_ssubsets.mp hB).subset]
    apply WeightBound.sum
    intro a _
    exact (ih B (Finset.mem_ssubsets.mp hB) i a).mul (hg a b (A \ B))

private theorem determinant_bound {g : JetTensor ι (Poly σ)}
    (hg : ∀ i j, SlotBound w l (fun A => g A i j)) : SlotBound w l (metricDeterminantJet g) := by
  intro A
  unfold metricDeterminantJet
  apply WeightBound.sum
  intro π _
  apply WeightBound.mul_zeroWeight_left
  · have h : (((Equiv.Perm.sign π : ℤ) : Poly σ)) = C ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      simp
    rw [h]
    exact WeightBound.const _
  apply WeightBound.sum
  intro B hB
  apply WeightBound.sum
  intro C hC
  apply WeightBound.sum
  intro E hE
  have hw : slot l B + slot l C + slot l E + slot l (((A \ B) \ C) \ E) = slot l A := by
    rw [Nat.add_assoc (slot l B + slot l C), slot_split l (Finset.mem_powerset.mp hE),
      Nat.add_assoc (slot l B), slot_split l (Finset.mem_powerset.mp hC),
      slot_split l (Finset.mem_powerset.mp hB)]
  rw [← hw]
  exact (((hg (π 0) 0 B).mul (hg (π 1) 1 C)).mul (hg (π 2) 2 E)).mul
    (hg (π 3) 3 (((A \ B) \ C) \ E))

private theorem volume_bound {v : Finset ι → Poly σ} {half : Poly σ}
    (hv : SlotBound w l v) (hh : WeightBound w 0 half) :
    SlotBound w l (volumeFactorJetWithHalf half v) := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · rw [volumeFactorJetWithHalf_empty]
      simpa only [map_one] using (WeightBound.const (w := w) (n := slot l ∅) 1)
    rw [volumeFactorJetWithHalf_nonempty _ _ A hA]
    apply WeightBound.mul_zeroWeight_right _ hh
    apply WeightBound.sub (hv A).neg
    apply WeightBound.sum
    intro B hB
    have hBproper := Finset.mem_ssubsets.mp (Finset.mem_erase.mp hB).2
    have hBne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1
    rw [← slot_split l hBproper.subset]
    exact (ih B hBproper).mul (ih (A \ B) (Finset.sdiff_ssubset hBproper.subset hBne))

/-- The density coefficient at a slot uses each label in that slot at most
once in every monomial of propagator variables. -/
theorem density_bound (w : σ → ℕ) (l : ι)
    (v α half phase : Poly σ) (hv : WeightBound w 0 v) (hα : WeightBound w 0 α)
    (hh : WeightBound w 0 half) (hphase : WeightBound w 0 phase)
    (d : Finset ι → Index → Poly σ) (hd : ∀ A i, WeightBound w 0 (d A i))
    (u : Finset ι → JetMode (Poly σ))
    (hu : ∀ A i j, WeightBound w (slot l A) ((u A).1 i j))
    (hφ : SlotBound w l (fun A => (u A).2)) (A : Finset ι) :
    WeightBound w (slot l A) (jetLagrangianAt v α half phase d u A) := by
  let g := jetMetric v u
  let h := inverseMetricJet g
  let Γ := jetChristoffel half d g h
  let φ := fun B => (u B).2
  let V := volumeFactorJetWithHalf half (metricDeterminantJet g)
  have hg (i j : Index) : SlotBound w l (fun B => g B i j) := by
    intro B
    simp only [g, jetMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply WeightBound.add _ (hv.mul_zeroWeight_left (hu B i j))
    split
    · exact eta_bound i j
    · simpa only [Matrix.zero_apply] using (WeightBound.zero (w := w) (n := slot l B))
  have hInv (i j : Index) : SlotBound w l (fun B => h B i j) := inverseMetric_bound hg i j
  have hVol : SlotBound w l V := volume_bound (determinant_bound hg) hh
  have hΓ (a i j : Index) : SlotBound w l (Γ a i j) := by
    intro B
    unfold Γ jetChristoffel
    apply WeightBound.mul_zeroWeight_left hh
    apply WeightBound.sum
    intro r _
    exact ((hInv a r).convolution
      ((((hg r j).derivative hd i).add ((hg r i).derivative hd j)).sub
        ((hg i j).derivative hd r))) B
  have hRicci (i j : Index) : SlotBound w l (fun B => jetRicci d Γ B i j) := by
    intro B
    simp only [jetRicci, Matrix.of_apply]
    apply WeightBound.sum
    intro a _
    apply WeightBound.add
    · exact (((hΓ a j i).derivative hd a).sub ((hΓ a a i).derivative hd j)) B
    · apply WeightBound.sum
      intro b _
      exact (((hΓ a a b).convolution (hΓ b j i)).sub
        ((hΓ a j b).convolution (hΓ b a i))) B
  have hT (i j : Index) : SlotBound w l (fun B => jetGradProduct d φ B i j) :=
    (hφ.derivative hd i).convolution (hφ.derivative hd j)
  have htrace : SlotBound w l (fun B => jetTrace h (fun C => α • (phase • jetRicci d Γ C) -
      half • (phase • jetGradProduct d φ C)) B) := by
    intro B
    unfold jetTrace
    apply WeightBound.sum
    intro i _
    apply WeightBound.sum
    intro j _
    refine (hInv i j).convolution (fun C => ?_) B
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hα.mul_zeroWeight_left (hphase.mul_zeroWeight_left (hRicci i j C))).sub
      (hh.mul_zeroWeight_left (hphase.mul_zeroWeight_left (hT i j C)))
  exact (hVol.convolution htrace) A

end PropagatorSupport
end QG.Scalar.Scattering
