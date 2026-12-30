import QG.Boson.Coordinates
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Lifting bounded operators on the spin coordinates of one physical shell. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

variable {H : Hilbert} (S : Sectors H) {n : ℕ}

theorem empty_sector (n : ℕ) : SymmetricSector (0 : Sector n) :=
  ⟨fun _ => MemLp.zero', fun _ => Eventually.of_forall fun _ _ => rfl,
    Eventually.of_forall fun k _ t => screen_zero (k t)⟩

theorem single_sector {f : Sector n} (hf : SymmetricSector f) :
    ∃ v : H.E, S.wave n v =ᵐ[volume] f ∧ ∀ j, j ≠ n → S.wave j v =ᵐ[volume] 0 := by
  let F (j : ℕ) : Sector j := if h : n = j then h ▸ f else 0
  have hv (j : ℕ) : SymmetricSector (F j) := by
    by_cases h : n = j
    · subst j
      simpa [F] using hf
    · simpa [F, h] using empty_sector j
  have hs : Summable (fun j => (sectorInner (F j) (F j)).re) := by
    apply summable_of_ne_finset_zero (s := {n})
    intro j hj
    have h : n ≠ j := by simpa [ne_comm] using hj
    simp [F,h,sectorInner]
  obtain ⟨v,he⟩ := S.full F hv hs
  exact ⟨v, by simpa [F] using he n, fun j hj => by simpa [F,hj.symm] using he j⟩

abbrev SpinWave (n : ℕ) := Lp ℂ 2 (volume : Measure (Shell n))

def spinCoord (n : ℕ) (l : Spins n) : H.E →L[ℂ] SpinWave n :=
  (S.coordinate ⟨n,l⟩).mkContinuous 1 fun v => by
    rw [one_mul]
    exact le_of_sq_le_sq (le_hasSum (S.coordinate_sum v) ⟨n,l⟩ (fun _ _ => sq_nonneg _))
      (norm_nonneg _)

theorem spinCoord_ae (v : H.E) (l : Spins n) :
    ⇑(spinCoord S n l v) =ᵐ[volume] fun k => S.wave n v k l :=
  S.coordinate_ae ⟨n,l⟩ v

theorem sector_pairing (v u : H.E) (n : ℕ) :
    sectorInner (S.wave n v) (S.wave n u) = ∑ l, ⟪spinCoord S n l v, spinCoord S n l u⟫_ℂ := by
  rw [sectorInner, integral_finsetSum]
  · exact Finset.sum_congr rfl fun l _ => (sqInner ((S.valid n v).1 l) ((S.valid n u).1 l)).symm
  exact fun l _ => ((S.valid n v).1 l).star.integrable_mul ((S.valid n u).1 l)

theorem sector_only_pairing {u : H.E} (hu : ∀ m, m ≠ n → S.wave m u =ᵐ[volume] 0) (v : H.E) :
    ⟪v,u⟫_ℂ = sectorInner (S.wave n v) (S.wave n u) := by
  rw [← (S.inner v u).tsum_eq]
  refine tsum_eq_single n fun m hm => ?_
  rw [sectorInner_congr (EventuallyEq.rfl) (hu m hm)]
  simp [sectorInner]

theorem wave_zero (n : ℕ) : S.wave n 0 =ᵐ[volume] 0 := by
  simpa using S.wave_smul n 0 0

theorem wave_sum {ι : Type} (I : Finset ι) (v : ι → H.E) (n : ℕ) :
    S.wave n (∑ i ∈ I, v i) =ᵐ[volume] ∑ i ∈ I, S.wave n (v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using wave_zero S n
  | @insert i I hi h =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (S.wave_add n _ _).trans (EventuallyEq.rfl.add h)

variable (T : ∀ _ : Spins n, SpinWave n →L[ℂ] SpinWave n)

def shellBlock : Op H :=
  ∑ l, (spinCoord S n l).adjoint.comp ((T l).comp (spinCoord S n l))

theorem shellBlock_positive (ht : ∀ l, (T l).IsPositive) : (shellBlock S T).IsPositive :=
  ContinuousLinearMap.isPositive_sum Finset.univ fun l _ => (ht l).adjoint_conj _

/-- The pullback through the isometric coordinates acts exactly when the
output already satisfies the physical screen and permutation constraints. -/
theorem shellBlock_action (v : H.E) {f : Sector n} (hf : SymmetricSector f)
    (ht : ∀ l, ⇑(T l (spinCoord S n l v)) =ᵐ[volume] fun k => f k l) :
    S.wave n (shellBlock S T v) =ᵐ[volume] f ∧
      ∀ m, m ≠ n → S.wave m (shellBlock S T v) =ᵐ[volume] 0 := by
  obtain ⟨u,hu,hzero⟩ := single_sector S hf
  have he (l : Spins n) : T l (spinCoord S n l v) = spinCoord S n l u := by
    apply Lp.ext
    exact (ht l).trans (((spinCoord_ae S u l).trans (hu.mono fun _ h => congrFun h l)).symm)
  have heq : shellBlock S T v = u := by
    apply ext_inner_left ℂ
    intro y
    rw [sector_only_pairing S hzero y, sector_pairing, shellBlock, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he,
      ContinuousLinearMap.adjoint_inner_right]
  rw [heq]
  exact ⟨hu,hzero⟩

end QG.Scalar.Fields
