import QG.Scalar.Scattering.PhaseSpace.CollisionBoostOriginal
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostPair

/-! Covariance of all three distinguished slots. Transport preserves the
scalar pattern. For a reference mark the only spin sum left is the
screen matrix on the emitted graviton. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass
open private boostSpin_scalar_iff boostSpin_allScalar_iff boostSpin_of_allScalar spinPull_congr
  from QG.Scalar.Scattering.PhaseSpace.CollisionBoostPair
open private markedWindow_tree_regular from QG.Scalar.Scattering.PhaseSpace.CollisionBoostFrame

private def singleMarkSpin (a : Fin 3) (z : Axis × Axis) : Spins 3 :=
  fun b => if b = a then .inl z else sc

private theorem singleMarkSpin_sum (a : Fin 3) (f : Spins 3 → ℂ)
    (h : ∀ b, f b ≠ 0 → b a ≠ sc ∧ ∀ k ≠ a, b k = sc) :
    ∑ b, f b = ∑ i, ∑ j, f (singleMarkSpin a (i,j)) := by
  have hin : Function.Injective (singleMarkSpin a) := by
    intro u v huv
    simpa only [singleMarkSpin, ↓reduceIte, Sum.inl.injEq] using congrFun huv a
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (singleMarkSpin a)))
    (f := f) (by
      intro b _ hb
      by_contra hn
      obtain ⟨ha, hk⟩ := h b hn
      rcases he : b a with z|⟨⟩
      · apply hb
        refine Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩
        funext k
        by_cases ht : k = a
        · subst k
          exact (ite_eq_left rfl).trans he.symm
        · exact (ite_eq_right ht).trans (hk k ht).symm
      · exact ha he), Finset.sum_image hin.injOn, Fintype.sum_prod_type]

private theorem singleMarkSpin_transport (L : Lorentz) (q : Shell 3) (j : Spins 3)
    (a : Fin 3) (u v : Axis) (hj : j a = .inl (u,v)) (hr : ∀ k ≠ a, j k = sc)
    (x y : Axis) :
    boostSpin L q j (singleMarkSpin a (x,y)) =
      (↑(screenMap L (q a) u x * screenMap L (q a) v y) : ℂ) := by
  unfold boostSpin
  rw [Finset.prod_eq_single a]
  · rw [hj, show singleMarkSpin a (x,y) a = .inl (x,y) from ite_eq_left rfl]
    rfl
  · intro k _ hk
    rw [hr k hk, show singleMarkSpin a (x,y) k = sc from ite_eq_right hk]
    rfl
  · simp

private def markEntry (A : CollisionData) (c : Constants) (full : Bool) (a : Fin 3) :
    KernelRS 2 3 := fun p q i j =>
  match j a with
  | .inr _ => 0
  | .inl (u,v) =>
    if allScalar i ∧ (∀ b, b ≠ a → j b = sc) then ↑(originalMark A c p q a u v)
    else if full then markedWindow A c p q a * treeEntry c p q i j / Real.sqrt 12 else 0

private theorem markEntry_boost (A : CollisionData) (c : Constants) (full : Bool) (L : Lorentz)
    (p : Shell 2) (q : Shell 3) (hp : massShell p) (hq : massShell q)
    (hc : total p = total q) (a : Fin 3) :
    KernelBoostAt (markEntry A c full a) L p q := by
  intro i j
  have hP := ordinary_total_future_of_mass_pos p hp.2
  by_cases hj : j a = sc
  · have hz (k : Spins 2) (b : Spins 3) (_ : boostSpin L p i k ≠ 0) (hb : boostSpin L q j b ≠ 0) :
        markEntry A c full a (momentumMap L ∘ p) (momentumMap L ∘ q) k b = 0 := by
      rw [markEntry, (boostSpin_scalar_iff hb a).mpr hj]
      rfl
    rw [spinPull_congr _ _ hz, markEntry, hj]
    simp [sc]
  obtain ⟨u,v,hj'⟩ : ∃ u v, j a = .inl (u,v) := by
    rcases e : j a with ⟨u,v⟩|⟨⟩
    · exact ⟨u,v,rfl⟩
    · exact (hj e).elim
  by_cases hr : allScalar i ∧ ∀ k ≠ a, j k = sc
  · rw [Finset.sum_eq_single i]
    · rw [singleMarkSpin_sum a _ (by
        intro b hb
        have h : boostSpin L q j b ≠ 0 := by
          intro h
          simp [h] at hb
        exact ⟨fun he => hj ((boostSpin_scalar_iff h a).mp he),
          fun k hk => (boostSpin_scalar_iff h k).mpr (hr.2 k hk)⟩)]
      have he (x y : Axis) :
          markEntry A c full a (momentumMap L ∘ p) (momentumMap L ∘ q) i (singleMarkSpin a (x,y)) =
            ↑(originalMark A c (momentumMap L ∘ p) (momentumMap L ∘ q) a x y) := by
        rw [markEntry, show singleMarkSpin a (x,y) a = .inl (x,y) from ite_eq_left rfl]
        exact ite_eq_left ⟨hr.1,fun _ hk => ite_eq_right hk⟩
      simp only [boostSpin_of_allScalar hr.1, ↓reduceIte, mul_one, Complex.conj_ofReal,
        singleMarkSpin_transport L q j a u v hj' hr.2, he]
      rw [markEntry, hj']
      exact (ite_eq_left hr).trans (originalMark_boost A c L p q hp hq hc a u v)
    · intro k _ hk
      simp [boostSpin_of_allScalar hr.1,hk]
    · simp
  · have he (k : Spins 2) (b : Spins 3) (hk : boostSpin L p i k ≠ 0) (hb : boostSpin L q j b ≠ 0) :
        markEntry A c full a (momentumMap L ∘ p) (momentumMap L ∘ q) k b =
          if full then (markedWindow A c p q a : ℂ) *
            treeEntry c (momentumMap L ∘ p) (momentumMap L ∘ q) k b / Real.sqrt 12 else 0 := by
      have hkb : ¬(allScalar k ∧ ∀ l ≠ a, b l = sc) := fun h =>
        hr ⟨(boostSpin_allScalar_iff hk).mp h.1,fun l hl => (boostSpin_scalar_iff hb l).mp (h.2 l hl)⟩
      unfold markEntry
      rcases h : b a with ⟨x,y⟩|⟨⟩
      · simp only [ite_eq_right hkb, markedWindow_momentumMap A c L p q hP]
      · exact (hj ((boostSpin_scalar_iff hb a).mp h)).elim
    rw [spinPull_congr _ _ he, markEntry, hj']
    simp only [ite_eq_right hr]
    by_cases h : full = true ∧ markedWindow A c p q a ≠ 0
    · simp only [ite_eq_left h.1]
      rw [treeEntry_boost c L p q (by decide) hp.1 hq.1 hc
        (markedWindow_tree_regular A c p q a hc hP h.2) i j]
      simp only [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · push Not at h
      cases full <;> simp_all

theorem marked_boost (A : CollisionData) (c : Constants) (full : Bool) (L : Lorentz)
    (p : Shell 2) (q : Shell 3) (hp : massShell p) (hq : massShell q)
    (hc : total p = total q) : KernelBoostAt (marked A c full) L p q := by
  intro i j
  have h (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
      marked A c full p q i j = ∑ a, markEntry A c full a p q i j := rfl
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins 3)))
    (t := (Finset.univ : Finset (Fin 3)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins 2)))
    (t := (Finset.univ : Finset (Fin 3)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact markEntry_boost A c full L p q hp hq hc a i j

end QG.Scalar.Scattering
