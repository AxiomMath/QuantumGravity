import QG.Scalar.Scattering.LateTime.Waves.LateWave

/-! Finite sums of approximations to conserving columns. Use the very
same energy bound for all terms and sum the two error budgets separately. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {L : ℕ} {E ε η D J : ℝ} {u v : x.H.E}

private theorem late_wave_add (hu : LateWave x L E 0 D u) (hv : LateWave x L E 0 J v) :
    LateWave x L E 0 (D+J) (u+v) := by
  let F : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  refine ⟨(map_add _ _ _).trans (congrArg₂ (· + ·) hu.1 hv.1),fun n hn => ?_⟩
  obtain ⟨U,hU,hj⟩ := hu.2 n hn
  obtain ⟨V,hV,hk⟩ := hv.2 n hn
  refine ⟨U + V,(F.wave_add n u v).trans (hU.add hV),fun i => (hj.smooth i).add (hk.smooth i),
    ?_,fun k i => (norm_add_le _ _).trans (add_le_add (hj.size k i) (hk.size k i)),?_⟩
  · intro k h
    by_cases h' : U k = 0
    · exact hk.support k fun hz => h (by simp [h',hz])
    exact hj.support k h'
  intro k i
  change ‖fderiv ℝ (fun y => U y i + V y i) k‖ ≤ D+J
  rw [fderiv_fun_add ((hj.smooth i).differentiable (by norm_num) k)
    ((hk.smooth i).differentiable (by norm_num) k)]
  exact (norm_add_le _ _).trans (add_le_add (hj.jet k i) (hk.jet k i))

private theorem late_wave_smul (z : ℂ) (h : LateWave x L E 0 D u) :
    LateWave x L E 0 (‖z‖*D) (z • u) := by
  let F : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  refine ⟨(map_smul _ _ _).trans (congrArg (z • ·) h.1),fun n hn => ?_⟩
  obtain ⟨U,hU,hj⟩ := h.2 n hn
  refine ⟨z • U,(F.wave_smul n z u).trans (hU.const_smul z),fun i => (hj.smooth i).const_smul z,
    fun k hk => hj.support k (fun hz => hk (by simp [hz])),?_,?_⟩
  · intro k i
    change ‖z • U k i‖ ≤ ‖z‖*D
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hj.size k i) (norm_nonneg _)
  intro k i
  change ‖fderiv ℝ (fun y => z • U y i) k‖ ≤ ‖z‖*D
  rw [fderiv_fun_const_smul ((hj.smooth i).differentiable (by norm_num) k),norm_smul]
  exact mul_le_mul_of_nonneg_left (hj.jet k i) (norm_nonneg _)

/-- Approximate in Hilbert norm by a Cartesian wave up to the fixed
occupation and energy. The next step supplies its own mass margin. -/
def LateWaveApprox (x : Realized c) (L : ℕ) (E ε D : ℝ) (u : x.H.E) : Prop :=
  ∃ v, ‖u-v‖ ≤ ε ∧ LateWave x L E 0 D v

namespace LateWaveApprox

theorem mono (h : LateWaveApprox x L E ε D u) (he : ε ≤ η) (hd : D ≤ J) :
    LateWaveApprox x L E η J u := by
  obtain ⟨w,hw,hj⟩ := h
  exact ⟨w,hw.trans he,hj.mono le_rfl le_rfl hd⟩

theorem zero (he : 0 ≤ ε) (hd : 0 ≤ D) : LateWaveApprox x L E ε D 0 := by
  let F : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  refine ⟨0,by simpa using he,map_zero _,fun n _ => ⟨0,?_,LateWaveJet.zero c n E 0 hd⟩⟩
  simpa only [F,zero_smul] using F.wave_smul n (0 : ℂ) (0 : x.H.E)

theorem add (h : LateWaveApprox x L E ε D u) (h' : LateWaveApprox x L E η J v) :
    LateWaveApprox x L E (ε+η) (D+J) (u+v) := by
  obtain ⟨y,hy,hy'⟩ := h
  obtain ⟨z,hz,hz'⟩ := h'
  refine ⟨y+z,?_,late_wave_add hy' hz'⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hy hz)

theorem smul (h : LateWaveApprox x L E ε D u) (z : ℂ) :
    LateWaveApprox x L E (‖z‖*ε) (‖z‖*D) (z • u) := by
  obtain ⟨v,hv,hv'⟩ := h
  refine ⟨z • v,?_,late_wave_smul z hv'⟩
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

theorem sum {ι : Type*} (S : Finset ι) {f : ι → x.H.E} {e d : ι → ℝ}
    (h : ∀ i ∈ S, LateWaveApprox x L E (e i) (d i) (f i)) :
    LateWaveApprox x L E (∑ i ∈ S, e i) (∑ i ∈ S, d i) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero le_rfl le_rfl
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem sum_const {ι : Type*} (S : Finset ι) {f : ι → x.H.E}
    (h : ∀ i ∈ S, LateWaveApprox x L E ε D (f i)) :
    LateWaveApprox x L E (S.card*ε) (S.card*D) (∑ i ∈ S, f i) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    sum S (e := fun _ => ε) (d := fun _ => D) h

end LateWaveApprox

end QG.Scalar.Scattering
