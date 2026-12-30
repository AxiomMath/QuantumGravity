import QG.Scalar.Scattering.LateTime.Waves.LateManySum

/-! Hilbert errors, coefficient sizes and Lipschitz constants through
a finite sum of split rows. The energy cap and the date are common. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {N : ℕ}
    {t E F ε η D L D' L' : ℝ} {u v : x.H.E}

def LateManyApprox (x : Realized c) (N : ℕ) (t E ε D L : ℝ) (u : x.H.E) : Prop :=
  ∃ v, ‖u-v‖ ≤ ε ∧ LateManyWave x N t E D L v

namespace LateManyApprox

theorem mono (h : LateManyApprox x N t E ε D L u)
    (hE : E ≤ F) (he : ε ≤ η) (hd : D ≤ D') (hl : L ≤ L') :
    LateManyApprox x N t F η D' L' u := by
  obtain ⟨w,hw,hj⟩ := h
  exact ⟨w,hw.trans he,hj.mono hE hd hl⟩

theorem error (h : LateManyApprox x N t E ε D L v) (he : ‖u-v‖ ≤ η) :
    LateManyApprox x N t E (η+ε) D L u := by
  obtain ⟨w,hw,hj⟩ := h
  exact ⟨w,(norm_sub_le_norm_sub_add_norm_sub _ v _).trans (add_le_add he hw),hj⟩

theorem small (hu : ‖u‖ ≤ ε) (hd : 0 ≤ D) (hl : 0 ≤ L) :
    LateManyApprox x N t E ε D L u :=
  ⟨0,by rwa [sub_zero],LateManyWave.zero.mono le_rfl hd hl⟩

theorem add (h : LateManyApprox x N t E ε D L u) (h' : LateManyApprox x N t E η D' L' v) :
    LateManyApprox x N t E (ε+η) (D+D') (L+L') (u+v) := by
  obtain ⟨y,hy,hy'⟩ := h
  obtain ⟨z,hz,hz'⟩ := h'
  refine ⟨y+z,?_,hy'.add hz'⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hy hz)

theorem smul (h : LateManyApprox x N t E ε D L u) (z : ℂ) :
    LateManyApprox x N t E (‖z‖*ε) (‖z‖*D) (‖z‖*L) (z • u) := by
  obtain ⟨v,hv,hv'⟩ := h
  refine ⟨z • v,?_,hv'.smul z⟩
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → x.H.E} {e d l : ι → ℝ}
    (h : ∀ i ∈ s, LateManyApprox x N t E (e i) (d i) (l i) (f i)) :
    LateManyApprox x N t E (∑ i ∈ s, e i) (∑ i ∈ s, d i) (∑ i ∈ s, l i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact small norm_zero.le le_rfl le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_const {ι : Type*} (s : Finset ι) {f : ι → x.H.E}
    (h : ∀ i ∈ s, LateManyApprox x N t E ε D L (f i)) :
    LateManyApprox x N t E (s.card*ε) (s.card*D) (s.card*L) (∑ i ∈ s, f i) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    sum s (e:=fun _ => ε) (d:=fun _ => D) (l:=fun _ => L) h

end LateManyApprox

end QG.Scalar.Scattering
