import QG.Scalar.Scattering.LateTime.Waves.LateManyWave
import QG.Scalar.Scattering.Products.FieldGroupFlight

/-! Sum independently controlled coefficients and return to the
physical count space. Budget both size and variation additively. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {n N : ℕ}
    {t E D L D' L' : ℝ}

namespace LateManyRow

variable {u v : Sector n}

theorem congr (h : LateManyRow c t E D L u) (e : u =ᵐ[volume] v) :
    LateManyRow c t E D L v := by
  obtain ⟨f,hf,hg,hw⟩ := h
  exact ⟨f,hf,hg,e.symm.trans hw⟩

theorem zero : LateManyRow c t E 0 0 (0 : Sector n) := by
  refine ⟨0,fun _ => ⟨by simp,by simp,by simp⟩,fun _ _ => rfl,?_⟩
  exact Eventually.of_forall fun k => funext fun i => by simp [signedPhaseSector]

theorem add (h : LateManyRow c t E D L u) (h' : LateManyRow c t E D' L' v) :
    LateManyRow c t E (D+D') (L+L') (u+v) := by
  obtain ⟨f,hf,h₁,h₂⟩ := h
  obtain ⟨g,hg,h₃,h₄⟩ := h'
  refine ⟨f+g,?_,?_,?_⟩
  · intro p
    refine ⟨fun k i => (norm_add_le _ _).trans (add_le_add ((hf p).size k i)
      ((hg p).size k i)),?_,?_⟩
    · intro k i hne
      by_cases hz : f p k i = 0
      · exact (hg p).support k i (by simpa only [Pi.add_apply,hz,zero_add] using hne)
      exact (hf p).support k i hz
    intro k l i
    simp only [Pi.add_apply,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hf p).lip k l i) ((hg p).lip k l i))
  · intro p hp
    rw [Pi.add_apply,h₁ p hp,h₃ p hp,add_zero]
  filter_upwards [h₂,h₄] with k hk hl
  funext i
  simp only [Pi.add_apply,hk,hl,signedPhaseSector,mul_add,Finset.sum_add_distrib]

theorem smul (h : LateManyRow c t E D L u) (z : ℂ) :
    LateManyRow c t E (‖z‖*D) (‖z‖*L) (z • u) := by
  obtain ⟨f,hf,hs,hw⟩ := h
  refine ⟨z • f,?_,?_,?_⟩
  · intro p
    refine ⟨fun k i => ?_,fun k i hne => (hf p).support k i
      (fun hz => hne (by simp [hz])),fun k l i => ?_⟩
    · simp only [Pi.smul_apply,norm_smul]
      exact mul_le_mul_of_nonneg_left ((hf p).size k i) (norm_nonneg _)
    simp only [Pi.smul_apply,← smul_sub,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hf p).lip k l i) (norm_nonneg _)
  · intro p hp
    rw [Pi.smul_apply,hs p hp,smul_zero]
  filter_upwards [hw] with k hk
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,hk,signedPhaseSector,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum {ι : Type*} (s : Finset ι) {U : ι → Sector n} {A B : ι → ℝ}
    (h : ∀ i ∈ s, LateManyRow c t E (A i) (B i) (U i)) :
    LateManyRow c t E (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (c:=c) (t:=t) (E:=E) (n:=n))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end LateManyRow

namespace LateManyWave

variable {u v : x.H.E}

theorem zero : LateManyWave x N t E 0 0 0 := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  exact ⟨map_zero _,fun n _ => LateManyRow.zero.congr (Fields.wave_zero S n).symm⟩

theorem add (h : LateManyWave x N t E D L u) (h' : LateManyWave x N t E D' L' v) :
    LateManyWave x N t E (D+D') (L+L') (u+v) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  exact ⟨(map_add _ _ _).trans (congrArg₂ (· + ·) h.1 h'.1), fun n hn =>
    ((h.2 n hn).add (h'.2 n hn)).congr (S.wave_add n u v).symm⟩

theorem smul (h : LateManyWave x N t E D L u) (z : ℂ) :
    LateManyWave x N t E (‖z‖*D) (‖z‖*L) (z • u) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  exact ⟨(map_smul _ _ _).trans (congrArg (z • ·) h.1), fun n hn =>
    ((h.2 n hn).smul z).congr (S.wave_smul n z u).symm⟩

theorem sum {ι : Type*} (s : Finset ι) {U : ι → x.H.E} {A B : ι → ℝ}
    (h : ∀ i ∈ s, LateManyWave x N t E (A i) (B i) (U i)) :
    LateManyWave x N t E (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (x:=x) (N:=N) (t:=t) (E:=E))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem count (h : LateManyWave x N t E D L u) {M : ℕ} (hn : N ≤ M) (hd : 0 ≤ D) (hl : 0 ≤ L) :
    LateManyWave x M t E D L u := by
  refine ⟨finiteCount_mono hn h.1,?_⟩
  intro n _
  rcases le_or_gt n N with h' | h'
  · exact h.2 n h'
  exact (LateManyRow.zero.mono le_rfl hd hl).congr (((finiteCount_iff N u).mp h.1) n h').symm

end LateManyWave

end QG.Scalar.Scattering
