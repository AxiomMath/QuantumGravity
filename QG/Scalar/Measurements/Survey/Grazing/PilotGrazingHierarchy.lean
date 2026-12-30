import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOperator

/-! Forced polynomial Gaussian evolution at every order of a finite expansion. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial Set QG.Scalar.Laboratory
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 650000

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

variable {ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]

/-- The operator indexed by `i` contributes at order `i+1`. -/
def pilotGrazingForcing (Z : Matrix ι ι ℂ) (u v : ℕ → κ → List ι) (d : ℕ → κ → Matrix τ τ ℂ)
    (p : ℕ → τ → MvPolynomial ι ℂ) (j : ℕ) (a : τ) :=
  ∑ i ∈ Finset.range j, pilotGrazingOperator Z (u i) (v i) (d i) (p (j-(i+1))) a

omit [DecidableEq ι] in
private theorem grazingForcing_congr (Z : Matrix ι ι ℂ) (u v : ℕ → κ → List ι)
    (D : ℕ → κ → Matrix τ τ ℂ) {p q : ℕ → τ → MvPolynomial ι ℂ} (j : ℕ)
    (h : ∀ l < j, p l = q l) (a : τ) :
    pilotGrazingForcing Z u v D p j a = pilotGrazingForcing Z u v D q j a := by
  unfold pilotGrazingForcing
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [h _ (by omega)]

theorem pilotGrazingHierarchy (ι τ κ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]
    (n r k : ℕ) {T R : ℝ} (hT : 0 < T) (hR : 1 ≤ R) :
    ∃ K ≥ (1:ℝ), ∀ (A B C Z : ℝ → Matrix ι ι ℂ) (d : ℝ → Matrix τ τ ℂ)
      (u v : ℕ → κ → List ι) (D : ℝ → ℕ → κ → Matrix τ τ ℂ)
      (w : ℕ → τ → MvPolynomial ι ℂ),
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T) ∧
      ContinuousOn (fun t => C t i j) (Icc 0 T) ∧ ContinuousOn (fun t => Z t i j) (Icc 0 T)) →
    (∀ a b, ContinuousOn (fun t => d t a b) (Icc 0 T)) →
    (∀ i < k, ∀ j, (u i j).length + (v i j).length ≤ r ∧
      ∀ a b, ContinuousOn (fun t => D t i j a b) (Icc 0 T)) →
    (∀ t ∈ Icc 0 T, (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ a b, ‖d t a b‖ ≤ R) ∧ (∀ i < k, ∀ j a b, ‖D t i j a b‖ ≤ R)) →
    (∀ j ≤ k, ∀ a, (w j a).totalDegree ≤ n+j*r ∧ ∀ m, ‖coeff m (w j a)‖ ≤ R) →
    ∃ p : ℝ → ℕ → τ → MvPolynomial ι ℂ, ∀ j ≤ k, p 0 j = w j ∧
      (∀ t a, (p t j a).totalDegree ≤ n+j*r) ∧
      ∀ t ∈ Icc 0 T, ∀ a m, ‖coeff m (p t j a)‖ ≤ K ∧
        HasDerivAt (fun s => coeff m (p s j a)) (coeff m ((-Complex.I) •
          (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (p t j a) +
            pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (p t j a) +
            (∑ b, d t a b • p t j b) + pilotGrazingForcing (Z t) u v (D t) (p t) j a))) t := by
  induction k with
  | zero =>
    obtain ⟨K, hK, hFlow⟩ := pilotGrazingGaussianFlow ι τ n hT hR
    refine ⟨K, hK, ?_⟩
    intro A B C Z d u v D w hBCZ hd _ hData hw
    let f : ℝ → τ → MvPolynomial ι ℂ := fun _ _ => 0
    have hf (a : τ) (m : ι →₀ ℕ) :
        ContinuousOn (fun t => coeff m (f t a)) (Icc 0 T) := continuousOn_const
    have hInit (a : τ) : (w 0 a).totalDegree ≤ n ∧ ∀ m, ‖coeff m (w 0 a)‖ ≤ R := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hw 0 le_rfl a
    obtain ⟨p, hp₀, hpDegree, hpFlow⟩ :=
      hFlow A B C Z d f (w 0) hBCZ hd hf
        (fun t ht => by
          obtain ⟨hC, hZ, hBCZt, hdt, _⟩ := hData t ht
          exact ⟨hC, hZ, hBCZt, hdt, fun a => by simp [f, zero_le_one.trans hR]⟩) hInit
    refine ⟨fun t _ => p t, ?_⟩
    intro j hj
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [Nat.zero_mul, Nat.add_zero, pilotGrazingForcing, Finset.range_zero,
      Finset.sum_empty, f] using And.intro hp₀ (And.intro hpDegree hpFlow)
  | succ k ih =>
    obtain ⟨Kprev, hKprev, hPrev⟩ := ih
    let S := max R Kprev
    have hRS : R ≤ S := le_max_left _ _
    have hKS : Kprev ≤ S := le_max_right _ _
    obtain ⟨Kop, _, hOperator⟩ := pilotGrazingOperator_bounds ι τ κ (n + k * r) r (hR.trans hRS)
    let Rnext := max S ((↑(k + 1) : ℝ) * Kop)
    have hSR : S ≤ Rnext := le_max_left _ _
    have hRR : R ≤ Rnext := hRS.trans hSR
    obtain ⟨Knext, _, hFlow⟩ :=
      pilotGrazingGaussianFlow ι τ (n + (k + 1) * r) hT (hR.trans hRR)
    refine ⟨max Kprev Knext, hKprev.trans (le_max_left _ _), ?_⟩
    intro A B C Z d u v D w hBCZ hd hWords hData hw
    obtain ⟨p, hp⟩ := hPrev A B C Z d u v D w hBCZ hd
      (fun i hi => hWords i (Nat.lt_succ_of_lt hi))
      (fun t ht => by
        obtain ⟨hC, hZ, hBCZt, hdt, hDt⟩ := hData t ht
        exact ⟨hC, hZ, hBCZt, hdt, fun i hi => hDt i (Nat.lt_succ_of_lt hi)⟩)
      (fun j hj => hw j (Nat.le.step hj))
    let f (t : ℝ) (a : τ) := pilotGrazingForcing (Z t) u v (D t) (p t) (k+1) a
    have hfCont (a : τ) (m : ι →₀ ℕ) :
        ContinuousOn (fun t => coeff m (f t a)) (Icc 0 T) := by
      simp only [f, pilotGrazingForcing, coeff_sum]
      refine continuousOn_finsetSum _ fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hj : k + 1 - (i + 1) ≤ k := by omega
      refine pilotGrazingOperator_continuous Z (u i) (v i) (fun t => D t i)
        (fun t => p t (k+1-(i+1))) (fun l j => (hBCZ l j).2.2)
        (fun l a b => (hWords i hi' l).2 a b) ?_ a m
      intro b m t ht
      exact (hp _ hj).2.2 t ht b m |>.2.continuousAt.continuousWithinAt
    have hEffect (t : ℝ) (ht : t ∈ Icc 0 T) (i : ℕ) (hi : i ∈ Finset.range (k+1))
        (a : τ) :
        let q := pilotGrazingOperator (Z t) (u i) (v i) (D t i) (p t (k+1-(i+1))) a
        q.totalDegree ≤ n + k*r + r ∧ ∀ m, ‖coeff m q‖ ≤ Kop := by
      have hi' := Finset.mem_range.mp hi
      have hj : k + 1 - (i + 1) ≤ k := by omega
      obtain ⟨_, _, hBCZt, _, hDt⟩ := hData t ht
      refine hOperator (Z t) (u i) (v i) (D t i) (p t (k+1-(i+1)))
        (fun l j => ((hBCZt l j).2.2).trans hRS)
        (fun l => (hWords i hi' l).1) (fun j a b => (hDt i hi' j a b).trans hRS)
        (fun b => ⟨?_, fun m => (((hp _ hj).2.2 t ht b m).1).trans hKS⟩) a
      exact ((hp _ hj).2.1 t b).trans (Nat.add_le_add_left (Nat.mul_le_mul_right r hj) n)
    have hfBound (t : ℝ) (ht : t ∈ Icc 0 T) (a : τ) :
        (f t a).totalDegree ≤ n + (k+1)*r ∧ ∀ m, ‖coeff m (f t a)‖ ≤ Rnext := by
      simp only [f, pilotGrazingForcing]
      constructor
      · rw [Nat.succ_mul, ← Nat.add_assoc]
        exact totalDegree_finsetSum_le fun i hi => (hEffect t ht i hi a).1
      · intro m
        rw [coeff_sum]
        calc
          _ ≤ ∑ _i ∈ Finset.range (k+1), Kop :=
            norm_sum_le_of_le _ fun i hi => (hEffect t ht i hi a).2 m
          _ = (↑(k + 1) : ℝ) * Kop := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ Rnext := le_max_right _ _
    obtain ⟨pnext, hnext₀, hnextDegree, hnextFlow⟩ :=
      hFlow A B C Z d f (w (k+1)) hBCZ hd hfCont
        (fun t ht => by
          obtain ⟨hC, hZ, hBCZt, hdt, _⟩ := hData t ht
          exact ⟨hC, hZ, fun i j => ⟨(hBCZt i j).1.trans hRR,
            (hBCZt i j).2.1.trans hRR, (hBCZt i j).2.2.trans hRR⟩,
            fun a b => (hdt a b).trans hRR, hfBound t ht⟩)
        (fun a => ⟨(hw (k+1) le_rfl a).1, fun m => ((hw (k+1) le_rfl a).2 m).trans hRR⟩)
    let q (t : ℝ) (j : ℕ) := if j = k+1 then pnext t else p t j
    have hkeep (t : ℝ) (j : ℕ) (hj : j ≤ k) : q t j = p t j :=
      ite_eq_right (by omega)
    have hlatest (t : ℝ) : q t (k+1) = pnext t := ite_eq_left rfl
    have hForcing (t : ℝ) (j : ℕ) (hj : j ≤ k+1) (a : τ) :
        pilotGrazingForcing (Z t) u v (D t) (q t) j a =
          pilotGrazingForcing (Z t) u v (D t) (p t) j a :=
      grazingForcing_congr (Z t) u v (D t) j (fun l hl => hkeep t l (by omega)) a
    refine ⟨q, ?_⟩
    intro j hj
    by_cases hj' : j = k+1
    · subst j
      refine ⟨by rwa [hlatest], fun t a => by rw [hlatest]; exact hnextDegree t a, ?_⟩
      intro t ht a m
      rw [hForcing t _ le_rfl, hlatest t]
      simpa only [hlatest, f] using
        And.intro ((hnextFlow t ht a m).1.trans (le_max_right Kprev Knext))
          (hnextFlow t ht a m).2
    · have hjk : j ≤ k := by omega
      obtain ⟨hp₀, hpDegree, hpFlow⟩ := hp j hjk
      refine ⟨by rwa [hkeep _ _ hjk], fun t a => by rw [hkeep _ _ hjk]; exact hpDegree t a, ?_⟩
      intro t ht a m
      rw [hForcing t _ hj a, hkeep t j hjk]
      simpa only [hkeep _ _ hjk] using
        And.intro ((hpFlow t ht a m).1.trans (le_max_left Kprev Knext)) (hpFlow t ht a m).2

end QG.Scalar.Measurements.Stations
