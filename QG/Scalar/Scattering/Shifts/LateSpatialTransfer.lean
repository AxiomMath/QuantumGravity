import QG.Scalar.Scattering.Shifts.FieldShiftKernel
import QG.Scalar.Scattering.Shifts.LateSpatialFit

/-! Transfer a physical formula on the common spatial-total plane to
the Cartesian kernel of the two field charts. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

theorem late_spatial_transfer {c : Constants} {n : ℕ}
    {H : (Shell n × Space3) × HardShiftOutgoingFibre × Sample → ℂ}
    (F : Shell 3 → Shell 2 → ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : A ≤ D) (hd : A*c.hbar ≤ D)
    (hs : ∀ b o z, H (b,o,z) ≠ 0 →
      (b.2,z) ∈ fieldShiftIn.domain ∧ (b.2,o) ∈ fieldShiftOut.domain)
    (hsize : ∀ k p, (total p).2 = (total k).2 → |F k p| ≤ A)
    (hlip : ∀ k p k' p', (total p).2 = (total k).2 → (total p').2 = (total k').2 →
      |F k p - F k' p'| ≤ A * max ‖k-k'‖ ‖p-p'‖)
    (he : ∀ k p, (total p).2 = (total k).2 → F k p ≠ 0 →
      (total k).1 ≤ 2*(total p).1 ∧ (total p).1 ≤ 2*(total k).1)
    (hf : ∀ b o z, (b.2,z) ∈ fieldShiftIn.domain → (b.2,o) ∈ fieldShiftOut.domain →
      let k := fieldShiftOut.point (b.2,o)
      let p := fieldShiftIn.point (b.2,z)
      H (b,o,z) = (jac c k : ℂ)*(jac c p : ℂ)*(F k p : ℂ)) :
    LateSpatialFit c fieldShiftIn fieldShiftOut H D := by
  let S : Set (Shell 3 × Shell 2) := {q | (total q.2).2 = (total q.1).2}
  let f (q : Shell 3 × Shell 2) : ℂ := F (c.hbar • q.1) (c.hbar • q.2)
  let K (q : Shell 3) (p : Shell 2) : ℂ := S.indicator f (q,p)
  have hclosed : IsClosed S := by
    apply isClosed_eq
    · unfold total nullVec
      fun_prop
    · unfold total nullVec
      fun_prop
  have hplane {q : Shell 3} {p : Shell 2} (h : (∑ i, p i) = ∑ i, q i) : (q,p) ∈ S := by
    simpa only [S, mem_ofPred_eq, total, Prod.snd_sum, nullVec] using h
  have hphys {q : Shell 3} {p : Shell 2} (h : (q,p) ∈ S) :
      (total (c.hbar • p)).2 = (total (c.hbar • q)).2 := by
    change (total p).2 = (total q).2 at h
    simp only [total_smul _ c.quantum.le, Prod.smul_snd, h]
  have hK {q : Shell 3} {p : Shell 2} (h : (q,p) ∈ S) : K q p = f (q,p) :=
    indicator_of_mem h f
  have hLip (q p : Shell 3 × Shell 2) (hq : q ∈ S) (hp : p ∈ S) :
      ‖f q - f p‖ ≤ D * max ‖q.1-p.1‖ ‖q.2-p.2‖ := by
    dsimp only [f]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hlip _ _ _ _ (hphys hq) (hphys hp)).trans ?_
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos c.quantum,
      ← mul_max_of_nonneg _ _ c.quantum.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd ((norm_nonneg _).trans (le_max_left _ _))
  have hL : LipschitzOnWith ⟨D,hA.trans hD⟩ f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq p hp
    change dist (f q) (f p) ≤ D * dist q p
    simpa only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub] using hLip q p hq hp
  have hm : Measurable (Function.uncurry K) := by
    change Measurable (S.indicator f)
    have hp : Measurable (S.piecewise f (0 : Shell 3 × Shell 2 → ℂ)) :=
      hL.continuousOn.measurable_piecewise continuous_const.continuousOn hclosed.measurableSet
    simpa only [piecewise_eq_indicator] using hp
  have henergy {q : Shell 3} {p : Shell 2} (h : (q,p) ∈ S) (hn : K q p ≠ 0) :
      (∑ i, ‖q i‖) ≤ 2 * ∑ i, ‖p i‖ ∧ (∑ i, ‖p i‖) ≤ 2 * ∑ i, ‖q i‖ := by
    have hn' : F (c.hbar • q) (c.hbar • p) ≠ 0 := by
      intro hz
      exact hn (by rw [hK h]; simp [f, hz])
    obtain ⟨hqp,hpq⟩ := he _ _ (hphys h) hn'
    simp only [total_smul _ c.quantum.le, Prod.smul_fst, smul_eq_mul] at hqp hpq
    have h₁ : (total q).1 ≤ 2*(total p).1 :=
      le_of_mul_le_mul_left (by linarith only [hqp]) c.quantum
    have h₂ : (total p).1 ≤ 2*(total q).1 :=
      le_of_mul_le_mul_left (by linarith only [hpq]) c.quantum
    simpa only [total, Prod.fst_sum, nullVec] using And.intro h₁ h₂
  refine ⟨hs,K,hm,⟨?_,?_,?_⟩,?_,?_⟩
  · intro q p h
    rw [hK (hplane h)]
    change ‖(F (c.hbar • q) (c.hbar • p) : ℂ)‖ ≤ D
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hsize _ _ (hphys (hplane h))).trans hD
  · intro q p q' p' h h'
    rw [hK (hplane h), hK (hplane h')]
    exact hLip (q,p) (q',p') (hplane h) (hplane h')
  · exact fun _ _ h hn => (henergy (hplane h) hn).1
  · exact fun _ _ h hn => (henergy (hplane h) hn).2
  · intro b o z hz ho
    let k := fieldShiftOut.point (b.2,o)
    let p := fieldShiftIn.point (b.2,z)
    have hs' : (c.hbar⁻¹ • k,c.hbar⁻¹ • p) ∈ S := by
      change (total (c.hbar⁻¹ • p)).2 = (total (c.hbar⁻¹ • k)).2
      rw [total_smul _ (inv_nonneg.mpr c.quantum.le), total_smul _ (inv_nonneg.mpr c.quantum.le),
        Prod.smul_snd, Prod.smul_snd, fieldShiftIn.total_eq _ hz, fieldShiftOut.total_eq _ ho]
    have hvalue : K (c.hbar⁻¹ • k) (c.hbar⁻¹ • p) = (F k p : ℂ) := by
      rw [hK hs']
      simp only [f, smul_inv_smul₀ c.quantum.ne']
    change H (b,o,z) = (jac c k : ℂ)*(jac c p : ℂ)*K (c.hbar⁻¹ • k) (c.hbar⁻¹ • p)
    rw [hvalue]
    exact hf b o z hz ho

end QG.Scalar.Scattering
