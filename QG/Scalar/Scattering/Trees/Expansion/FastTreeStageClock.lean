import QG.Scalar.Scattering.Trees.Expansion.FastTreeStage

/-! The incident scalar pair, arbitrary slot permutations and the
one clock insertion on a chronological prefix. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

namespace FastTreeStage

variable {c : Constants} {D : RareGapCut} {r t : ℕ → ℝ} {U : ℕ → Sector 2}
    {n m : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell m → ℂ}

theorem start (i : Spins 2) (hi : ∀ k, i k = sc) :
    Nonempty (FastTreeStage c D r t U 0 false i
      (fun j k => labTimedSector (r j) (U j) k i)) := by
  have hA : Finset.univ.image fastTreeStart = {0,1} := by decide
  have hs : (fun _ : Fin 7 => sc) ∘ fastTreeStart = i := funext fun k => (hi k).symm
  refine ⟨⟨2,[],fun _ => sc,fastTreeStart,{0,1},0,∅,
    (fun j k _ => labTimedSector (r j) (U j) k i),?_,rfl,rfl,le_rfl,?_,hs,rfl,rfl,
    by simp,?_,by decide,Or.inr rfl,fun _ => rfl,by simp,fun _ _ _ _ => rfl,?_,?_⟩⟩
  · rw [hA]
    exact .start
  · intro k l
    fin_cases k <;> fin_cases l <;> decide
  · intro k
    rw [hi k]
    fin_cases k <;> decide
  · intro he
    omega
  · intro j g _
    simp [hs,cis]

theorem perm (T : FastTreeStage c D r t U n b i v) (σ : Equiv.Perm (Fin m)) :
    Nonempty (FastTreeStage c D r t U n b (i ∘ σ.symm) (fun j k => v j (k ∘ σ))) := by
  have hl : Finset.univ.image (T.l ∘ σ.symm) = Finset.univ.image T.l := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨k,hk⟩ => ⟨σ.symm k,hk⟩,
      fun ⟨k,hk⟩ => ⟨σ k,by simpa only [Equiv.symm_apply_apply] using hk⟩⟩
  refine ⟨⟨T.N,T.H,T.s,T.l ∘ σ.symm,T.S,T.d,T.C,(fun j k p => T.f j (k ∘ σ) p),
    hl.symm ▸ T.trace,T.size,T.length,T.initial,T.inj.comp σ.symm.injective,
    congrArg (· ∘ σ.symm) T.slots,T.zero,T.one,T.even,(fun k => T.scalar (σ.symm k)),
    T.count,T.rank,T.early,T.mark,fun h j k p => T.before h j _ p,
    fun h j k => T.after h j _,?_⟩⟩
  intro j g hg
  have he : (g ∘ T.l ∘ σ.symm) ∘ σ = g ∘ T.l := by funext k; simp
  rw [he]
  exact T.eval j g hg

theorem clock (T : FastTreeStage c D r t U n false i v) :
    Nonempty (FastTreeStage c D r t U n true i
      (fun j k => cis (-((t j-r j) * (total k).1)) * v j k)) := by
  let phase (j : ℕ) (k : Shell m) := cis (-((t j-r j) * (total k).1))
  refine ⟨⟨T.N,T.H,T.s,T.l,T.S,T.d,Finset.univ.image T.l,
    (fun j k p => phase j k * T.f j k p),T.trace,T.size,T.length,T.initial,T.inj,T.slots,
    T.zero,T.one,T.even,T.scalar,T.count,T.rank,by simp,T.mark,?_,?_,?_⟩⟩
  · intro h j k p
    simp only [T.before h,phase]
  · intro h j k
    rw [T.after h,integral_const_mul]
  · intro j g hg
    have h₀ : cis 0 = 1 := by simp [cis]
    rw [T.eval j g hg,T.early rfl,Finset.sum_empty,mul_zero,neg_zero,h₀,mul_one,
      Finset.sum_image T.inj.injOn]
    simp only [phase,fastTreeClock_total,Function.comp_apply]
    ring

end FastTreeStage

end QG.Scalar.Scattering
