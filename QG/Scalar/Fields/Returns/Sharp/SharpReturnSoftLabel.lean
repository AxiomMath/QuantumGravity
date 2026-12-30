import QG.Boson.Annulus
import QG.Scalar.Fields.Returns.Laws.ClosingPulse

/-! A nonzero real TT configuration pulse may be chosen in an arbitrarily
small annulus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.Labels Boson.TensorTests

private theorem annular_of_amplitude_support (c : Constants) (z : Label) {r R : ℝ}
    (hr : 0 < r) (hR : r < R)
    (hzero : ∀ k, ‖k‖ ∉ Icc r R → amplitude c.hbar z k = 0) :
    Annular (amplitude c.hbar z) := by
  refine ⟨amplitude_valid c.quantum z,?_,r,R,hr,hR,hzero⟩
  intro i m
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : Space3)‖ < r by simpa)] with k hk
    exact congrFun (hzero k (fun h => hk.not_ge h.1)) i
  · simp only [amplitude,fourierSlice_component]
    have hn := contDiffAt_norm (𝕜 := ℝ) (n := (m : ℕ∞)) hk
    have hp : 0 < 2 * c.hbar * ‖k‖ :=
      mul_pos (mul_pos (by norm_num) c.quantum) (norm_pos_iff.mpr hk)
    have hs := ((contDiffAt_const (c := 2 * c.hbar)).mul hn).sqrt hp.ne'
    have hsC : ContDiffAt ℝ m (fun l : Space3 => (Real.sqrt (2 * c.hbar * ‖l‖) : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k hs
    have ha : ContDiffAt ℝ m
        (fun l : Space3 => (‖l‖ : ℂ) * transformSchwartz (sliceComponent i z.1) l) k :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp k hn).mul
        ((transformSchwartz (sliceComponent i z.1)).smooth m).contDiffAt
    have hb : ContDiffAt ℝ m
        (fun l : Space3 => Complex.I * transformSchwartz (sliceComponent i z.2) l) k :=
      contDiffAt_const.mul ((transformSchwartz (sliceComponent i z.2)).smooth m).contDiffAt
    simpa only [div_eq_mul_inv] using (ha.add hb).mul
      (hsC.fun_inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'))

private theorem tensor_config_of_commuting (c : Constants) {z : Label} (hz : commutingShift z = 0)
    (q : TT) (hq : q = z.1.1) :
    let u : Label := ((q,0),0)
    commutingShift u = 0 ∧ (∀ k, amplitude c.hbar u k sc = 0) ∧
      ∀ k i j, amplitude c.hbar u k (tt i j) = amplitude c.hbar z k (tt i j) := by
  intro u
  have h0 (k : Space3) : transform (0 : Space3 → ℝ) k = 0 := by simp [transform]
  refine ⟨?_,?_,?_⟩
  · funext k i
    rcases i with ⟨i,j⟩ | ⟨⟨⟩⟩
    · simp [commutingShift,u,fourierSlice,sc,h0]
    · simp [commutingShift,u,fourierSlice,sc,h0]
  · intro k
    simp [amplitude,u,fourierSlice,sc,h0]
  · intro k i j
    have he := congrFun (congrFun hz k) (tt i j)
    change (if tt i j = sc then _ else fourierSlice z.2 k (tt i j)) = 0 at he
    rw [ite_eq_right (by simp [tt,sc])] at he
    simp only [amplitude,he,mul_zero,add_zero]
    simp [u,tt,fourierSlice,hq,h0]

/-- For every upper momentum radius there is a nonzero real TT position
label with smooth Fourier support strictly below that radius. -/
theorem sharpReturn_exists_softTensorLabel (c : Constants) {e : ℝ} (he : 0 < e) :
    ∃ q : TT, let z : Label := ((q,0),0)
      commutingShift z = 0 ∧ Annular (amplitude c.hbar z) ∧
      0 < normAmp (amplitude c.hbar z) ∧ TensorOnly (amplitude c.hbar z) ∧
      ∀ k, e ≤ ‖k‖ → amplitude c.hbar z k = 0 := by
  let k₀ : Space3 := WithLp.toLp 2 ![e/2,0,0]
  have hnorm : ‖k₀‖ = e/2 := by
    rw [EuclideanSpace.norm_eq]
    simp [k₀,Fin.sum_univ_three,Real.sqrt_sq_eq_abs,abs_of_pos (half_pos he)]
  have hk₀ : k₀ ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ half_pos he)
  let D : Fibre := fun i => match i with
    | Sum.inl (i,j) => if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then -1 else 0
    | Sum.inr _ => 0
  have hD : Screen k₀ D := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [D,tt]
    · norm_num [D,tt,Fin.sum_univ_three]
    · intro j
      fin_cases j <;> norm_num [D,tt,k₀,Fin.sum_univ_three]
  let a := tt 1 1
  have hDval : D a = 1 := by rfl
  have hcoord : ∃ i : Axis × Axis, screenCoordinate a k₀ (.inl i) ≠ 0 := by
    by_contra! hh
    have hp := screenCoordinate_pair hk₀ hD a
    rw [hDval,Fintype.sum_sum_type] at hp
    have hT : (∑ i : Axis × Axis, conj (screenCoordinate a k₀ (.inl i)) * D (.inl i)) = 0 := by
      simp [hh]
    have hS : (∑ i : PUnit, conj (screenCoordinate a k₀ (.inr i)) * D (.inr i)) = 0 := by
      simp [D]
    rw [hT,hS,add_zero] at hp
    exact zero_ne_one hp
  obtain ⟨i,hi⟩ := hcoord
  let b : ContDiffBump k₀ := ⟨e/16,e/8,by positivity,by linarith⟩
  let F := fun k : Space3 => (b k : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hFC : HasCompactSupport F := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hb (k : Space3) (hk : k ∈ tsupport F) : ‖k‖ ∈ Icc (e/4) (3*e/4) := by
    have hs : tsupport F ⊆ Metric.closedBall k₀ (e/8) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro k hk
      by_contra hn
      apply hk
      change (b k : ℂ) = 0
      rw [b.zero_of_le_dist (le_of_lt (not_le.mp hn)),Complex.ofReal_zero]
    have hd := Metric.mem_closedBall.mp (hs hk)
    rw [dist_eq_norm] at hd
    obtain ⟨hl,hu⟩ := abs_le.mp ((abs_norm_sub_norm_le k k₀).trans hd)
    exact ⟨by linarith [hnorm],by linarith [hnorm]⟩
  have hF0 : 0 ∉ tsupport F := fun h => by
    have hl := (hb 0 h).1
    rw [norm_zero] at hl
    linarith
  obtain ⟨z,w,hz,hw,hPair,hSupport⟩ := annular_label_with_support c.quantum a F hF hFC hF0
  have hFval : F k₀ = 1 := by
    change (b k₀ : ℂ) = 1
    rw [b.one_of_mem_closedBall,Complex.ofReal_one]
    rw [Metric.mem_closedBall,dist_self]
    exact b.rIn_pos.le
  have hmake (u : Label) (hu : commutingShift u = 0)
      (hout : ∀ k, k ∉ tsupport F → -k ∉ tsupport F → amplitude c.hbar u k = 0)
      (hn : amplitude c.hbar u k₀ (.inl i) ≠ 0) :
      ∃ q : TT, let z : Label := ((q,0),0)
        commutingShift z = 0 ∧ Annular (amplitude c.hbar z) ∧
        0 < normAmp (amplitude c.hbar z) ∧ TensorOnly (amplitude c.hbar z) ∧
        ∀ k, e ≤ ‖k‖ → amplitude c.hbar z k = 0 := by
    let q := u.1.1
    let v : Label := ((q,0),0)
    obtain ⟨hv,ht,htens⟩ := tensor_config_of_commuting c hu q rfl
    have hzero (k : Space3) (hk : ‖k‖ ∉ Icc (e/4) (3*e/4)) : amplitude c.hbar v k = 0 := by
      have hs := hout k (fun h => hk (hb k h)) (fun h => hk (by simpa only [norm_neg] using hb (-k) h))
      funext j
      rcases j with ⟨a,b⟩ | ⟨⟨⟩⟩
      · exact (htens k a b).trans (congrFun hs _)
      · exact ht k
    have hAnn := annular_of_amplitude_support c v (show 0 < e/4 by positivity)
      (show e/4 < 3*e/4 by linarith) hzero
    refine ⟨q,hv,hAnn,?_,ae_of_all _ ht,fun k hk => hzero k fun h => ?_⟩
    · rw [← ampLp_norm hAnn.1]
      apply norm_pos_iff.mpr
      intro hz
      have hae := (frameRep_ampLp hAnn.1).symm.trans (hz ▸ realFrame_rep_zero)
      have hcomp : (fun k => amplitude c.hbar v k (.inl i)) =ᵐ[volume] 0 :=
        hae.mono fun _ hk => congrFun hk _
      have hpt := Measure.eq_of_ae_eq hcomp ((hAnn.2.1 (.inl i) 0).continuous) continuous_const
      exact hn ((htens k₀ i.1 i.2).symm.trans (congrFun hpt k₀))
    · linarith [h.2]
  by_cases h : amplitude c.hbar z k₀ (.inl i) = 0
  · refine hmake w hw (fun k hk hnk => (hSupport k hk hnk).2) ?_
    intro hwz
    have hp := congrFun (congrFun hPair k₀) (.inl i)
    simp [hFval,h,hwz,hi] at hp
  · exact hmake z hz (fun k hk hnk => (hSupport k hk hnk).1) h

end QG.Scalar.Fields
