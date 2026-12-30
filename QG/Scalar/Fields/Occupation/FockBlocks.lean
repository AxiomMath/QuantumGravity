import QG.Scalar.Fields.Occupation.FockSector
import QG.Boson.Diagonal
import QG.Spectral.Translations

/-! Finite particle blocks and their compatible compressions on the given Fock space. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} (S : Sectors H)

def particleCut (N : ℕ) : Op H :=
  (ShellObservable.number.spectral S).P (Set.Iic (N : ℝ))

theorem particleCut_star (N : ℕ) : IsSelfAdjoint (particleCut S N) :=
  (ShellObservable.number.spectral S).symm _ measurableSet_Iic

theorem particleCut_mono (N M : ℕ) (h : N ≤ M) :
    particleCut S M * particleCut S N = particleCut S N := by
  have hi : Set.Iic (N : ℝ) ⊆ Set.Iic (M : ℝ) := Set.Iic_subset_Iic.mpr (by exact_mod_cast h)
  rw [particleCut, particleCut, ← (ShellObservable.number.spectral S).inter _ _
    measurableSet_Iic measurableSet_Iic, Set.inter_eq_self_of_subset_right hi]

theorem particleCut_strong (v : H.E) : Tendsto (fun N => particleCut S N v) atTop (𝓝 v) := by
  let A := ShellObservable.number.spectral S
  have ht := boundedTendsto A (l := atTop) (u := fun n : ℕ => ind (Set.Iic (n : ℝ)))
    (fun _ => indBB measurableSet_Iic) bbOne v (C := 1)
    (Eventually.of_forall fun n => ae_of_all _ fun x => by
      by_cases hx : x ∈ Set.Iic (n : ℝ) <;> simp [ind,hx])
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      exact (Set.indicator_of_mem (show x ∈ Set.Iic (n : ℝ) from hn) _).symm))
  simp only [boundedInd _ measurableSet_Iic, boundedOne] at ht
  exact ht

theorem particleCut_wave (N n : ℕ) (v : H.E) :
    S.wave n (particleCut S N v) =ᵐ[volume] if n ≤ N then S.wave n v else 0 := by
  filter_upwards [ShellObservable.number.spectral_event S (Set.Iic (N : ℝ))
    measurableSet_Iic n v] with k hk
  rw [particleCut, hk]
  by_cases hn : n ≤ N <;> simp [ShellObservable.number,hn]

/-- A sector map that has a positive L² realization in each spin coordinate. -/
structure ShellAction where
  act : ∀ n, Sector n → Sector n
  coord : ∀ n, Spins n → SpinWave n →L[ℂ] SpinWave n
  positive : ∀ n l, (coord n l).IsPositive
  valid : ∀ n v, SymmetricSector v → SymmetricSector (act n v)
  exact_coord : ∀ n v (hv : SymmetricSector v) l,
    ⇑(coord n l ((hv.1 l).toLp (fun k => v k l))) =ᵐ[volume] fun k => act n v k l

namespace ShellAction

variable (A : ShellAction)

theorem agree (n : ℕ) {v u : Sector n} (hv : SymmetricSector v) (hu : SymmetricSector u)
    (he : v =ᵐ[volume] u) : A.act n v =ᵐ[volume] A.act n u := by
  refine (ae_all_iff.mpr fun l : Spins n => ?_).mono fun k hk => funext hk
  have h : (hv.1 l).toLp (fun k => v k l) = (hu.1 l).toLp (fun k => u k l) :=
    MemLp.toLp_congr _ _ (he.mono fun _ hw => congrFun hw l)
  exact (A.exact_coord n v hv l).symm.trans (h ▸ A.exact_coord n u hu l)

theorem zero (n : ℕ) : A.act n 0 =ᵐ[volume] 0 := by
  refine (ae_all_iff.mpr fun l : Spins n => ?_).mono fun k hk => funext hk
  have h := A.exact_coord n 0 (empty_sector n) l
  have hz : ((empty_sector n).1 l).toLp (fun k => (0 : Sector n) k l) = 0 := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (Lp.coeFn_zero ℂ 2 volume).symm
  rw [hz, map_zero] at h
  exact h.symm.trans (Lp.coeFn_zero ℂ 2 volume)

def finite (N : ℕ) : Op H := ∑ n ∈ Finset.range (N+1), shellBlock S (A.coord n)

theorem finite_positive (N : ℕ) : (A.finite S N).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun n _ => shellBlock_positive S _ (A.positive n)

theorem finite_wave (N n : ℕ) (v : H.E) :
    S.wave n (A.finite S N v) =ᵐ[volume] if n ≤ N then A.act n (S.wave n v) else 0 := by
  have he (m : ℕ) := shellBlock_action S (A.coord m) v (A.valid m _ (S.valid m v))
    (fun l => by
      have hh : spinCoord S m l v = ((S.valid m v).1 l).toLp (fun k => S.wave m v k l) :=
        sqRepEq ((S.valid m v).1 l)
      rw [hh]
      exact A.exact_coord m _ (S.valid m v) l)
  rw [finite, sum_apply]
  refine (wave_sum S _ _ n).trans ?_
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn]
    have hsum := eventuallyEq_sum (s := Finset.range (N+1))
      (f := fun i => S.wave n (shellBlock S (A.coord i) v))
      (g := fun i => if i = n then A.act n (S.wave n v) else 0)
      (fun i _ => by
        by_cases hi : i = n
        · subst i
          rw [ite_eq_left rfl]
          exact (he n).1
        rw [ite_eq_right hi]
        exact (he i).2 n (Ne.symm hi))
    simpa [hn] using hsum
  · rw [ite_eq_right hn]
    have hsum := eventuallyEq_sum (s := Finset.range (N+1))
      (f := fun i => S.wave n (shellBlock S (A.coord i) v))
      (g := fun _ => 0) (fun i hi => (he i).2 n (by
        have hle := Finset.mem_range.mp hi
        omega))
    simpa using hsum

theorem finite_consistent (N M : ℕ) (h : N ≤ M) :
    A.finite S M * particleCut S N = A.finite S N := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  rw [mul_apply_eq_comp]
  refine (A.finite_wave S M n _).trans (EventuallyEq.trans ?_ (A.finite_wave S N n v).symm)
  have hv := particleCut_wave S N n v
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn] at hv
    rw [ite_eq_left (hn.trans h), ite_eq_left hn]
    exact A.agree n (S.valid _ _) (S.valid _ _) hv
  rw [ite_eq_right hn] at hv
  rw [ite_eq_right hn]
  split
  · exact (A.agree n (S.valid _ _) (empty_sector n) hv).trans (A.zero n)
  exact EventuallyEq.rfl

end ShellAction
end QG.Scalar.Fields
