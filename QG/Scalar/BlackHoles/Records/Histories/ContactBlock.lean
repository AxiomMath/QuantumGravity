import QG.Scalar.BlackHoles.Records.Histories.ContactOccupation
import QG.Scalar.BlackHoles.Records.Histories.PassiveContact

/-! Finite two-input contact blocks and their outgoing phases. -/

noncomputable section
open scoped Classical BigOperators ComplexConjugate

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

private def exceptionRow (m : ℕ) : ℕ := if m ≤ 1 then 1 - m else m

private theorem exceptionRow_le {m N : ℕ} (hm : m ≤ N) (hN : 1 ≤ N) :
    exceptionRow m ≤ N := by
  unfold exceptionRow
  split_ifs <;> omega

private theorem exceptionRow_involutive : Function.Involutive exceptionRow := by
  intro m
  by_cases hm : m ≤ 1
  · have h : 1 - m ≤ 1 := Nat.sub_le _ _
    simp only [exceptionRow, ite_eq_left hm, ite_eq_left h]
    omega
  · simp [exceptionRow, hm]

private def exceptionRows (N : ℕ) (hN : 1 ≤ N) : Equiv.Perm (Fin (N+1)) :=
  (show Function.Involutive (fun m : Fin (N+1) =>
    (⟨exceptionRow m.val, Nat.lt_succ_of_le (exceptionRow_le
      (Nat.le_of_lt_succ m.isLt) hN)⟩ : Fin (N+1))) from
    fun m => Fin.ext (exceptionRow_involutive m.val)).toPerm _

/-- The literal contact at fixed total energy and retained internal label. -/
def contactBlock (t : Schedule F d R s₀) (u : t.Port) (a r : ℕ) :
    Matrix (Fin (stored d R a (t.freq u) r + 1)) (Fin (stored d R a (t.freq u) r + 1)) ℂ :=
  fun k m => contact t u (a - m.val * t.freq u) r m.val k.val

/-- The range constraint kills contact amplitudes outside the admissible block,
including the exceptional swap and the identity above the cap. -/
theorem contactBlock_support (t : Schedule F d R s₀) (u : t.Port) {a r m k : ℕ}
    (hr : r < D d R a) (hm : m ≤ stored d R a (t.freq u) r)
    (h : contact t u (a - m * t.freq u) r m k ≠ 0) :
    k ≤ stored d R a (t.freq u) r := by
  let j := t.freq u
  have hj := contact_freq_pos t u
  have hmj := ((contact_occupation_iff hj hr).mp hm).1
  have htotal : a - m * j + j * m = a := by rw [Nat.mul_comm j m, Nat.sub_add_cancel hmj]
  have hstore := contact_stored_add hj hr hm
  change (if s₀ < a - m * j + j * m then _ else _) ≠ 0 at h
  rw [htotal] at h
  by_cases hcap : s₀ < a
  · by_contra hk
    have hne : k ≠ m := fun hkm => hk (hkm ▸ hm)
    exact h (by simp [hcap, hne])
  by_cases he : exception t u a
  · have hN : 1 ≤ stored d R a j r := by
      rw [contact_exception_occupation t u hr he]
      exact he.2.2.1
    have hk : k = exceptionRow m := by
      by_contra hne
      exact h (by simp [hcap, he, exceptionRow] at hne ⊢; exact hne)
    rw [hk]
    exact exceptionRow_le hm hN
  by_contra hk
  exact h (by simp [hcap, he, hstore, hk])

/-- The contact coefficients preserve the Euclidean column inner products on
every admissible block. -/
theorem contactBlock_gram (t : Schedule F d R s₀) (u : t.Port) (hR : 0 < R)
    {a r : ℕ} (hr : r < D d R a) :
    (contactBlock t u a r).conjTranspose * contactBlock t u a r = 1 := by
  let j := t.freq u
  let N := stored d R a j r
  have hj := contact_freq_pos t u
  have htotal (m : Fin (N+1)) : a - m.val * j + j * m.val = a := by
    have hmj := ((contact_occupation_iff hj hr).mp (Nat.le_of_lt_succ m.isLt)).1
    rw [Nat.mul_comm j m.val, Nat.sub_add_cancel hmj]
  have hstore (m : Fin (N+1)) : stored d R (a - m.val * j) j r + m.val = N :=
    contact_stored_add hj hr (Nat.le_of_lt_succ m.isLt)
  have hentry (k m : Fin (N+1)) : contactBlock t u a r k m =
      if s₀ < a then if k.val = m.val then 1 else 0
      else if exception t u a then if k.val = exceptionRow m.val then 1 else 0
      else if a = 0 then 1 else
        passive (scattering F (t.lineAt u) (massLevel d R a * massLevel d R j))
          (N - m.val) m.val k.val := by
    have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    have hn : stored d R (a - m.val * j) j r = N - m.val := by
      have := hstore m
      omega
    change (if s₀ < a - m.val * j + j * m.val then _ else _) = _
    rw [htotal m]
    dsimp only [j] at hstore hn
    rw [hstore m, hn]
    simp only [hk, ite_true, exceptionRow]
    rfl
  by_cases hcap : s₀ < a
  · have hId : contactBlock t u a r = 1 := by
      ext k m
      simp only [hentry, hcap, ite_true, Matrix.one_apply, Fin.ext_iff]
    simp [hId]
  by_cases he : exception t u a
  · have hN : 1 ≤ N := by
      change 1 ≤ stored d R a (t.freq u) r
      rw [contact_exception_occupation t u hr he]
      exact he.2.2.1
    let e := exceptionRows N hN
    have hE : contactBlock t u a r = (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ).submatrix
        (Equiv.refl _) e := by
      ext k m
      simp only [hentry, hcap, ite_false, he, ite_true, Matrix.submatrix_apply,
        Equiv.refl_apply, Matrix.one_apply, Fin.ext_iff]
      rfl
    rw [hE, Matrix.conjTranspose_submatrix]
    simp only [Matrix.conjTranspose_one]
    rw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _, Matrix.one_mul,
      Matrix.submatrix_one_equiv]
  by_cases ha : a = 0
  · have hN : N = 0 := by
      apply Nat.eq_zero_of_le_zero
      change stored d R a j r ≤ 0
      simpa only [ha, Nat.zero_div] using stored_le d R a j r
    have hId : contactBlock t u a r = 1 := by
      ext k m
      have hk : k.val < N + 1 := k.isLt
      have hm : m.val < N + 1 := m.isLt
      have hkm : k = m := Fin.ext (by omega)
      rw [hentry, ite_eq_right hcap, ite_eq_right he, ite_eq_left ha]
      simp only [Matrix.one_apply, hkm, ite_true]
    simp [hId]
  let U := scattering F (t.lineAt u) (massLevel d R a * massLevel d R j)
  have harg : 0 < massLevel d R a * massLevel d R j := by
    have hg : 0 < gap d R := div_pos d.positive.2.1 hR
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) hg)
      (mul_pos (Nat.cast_pos.mpr hj) hg)
  have hU : U.conjTranspose * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (QG.Scalar.Barriers.scattering_unitary F (t.lineAt u) harg)
  have hP : contactBlock t u a r = passiveMatrix U N := by
    ext k m
    simp [hentry, hcap, he, ha, passiveMatrix, U]
  rw [hP, passiveMatrix_gram U N hU]

private theorem contactPhase_gram (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (k : ℕ) : star (Driven.phase t u z k) * Driven.phase t u z k = 1 := by
  change conj (Driven.phase t u z k) * Driven.phase t u z k = 1
  rw [Complex.conj_mul']
  unfold Driven.phase cis
  rw [Complex.norm_exp_I_mul_ofReal]
  norm_num

/-- The outgoing phase is applied only while the installed pulse's total
energy guard is active. -/
def drivenContactBlock (t : Schedule F d R s₀) (u : t.Port) (z : Draw t) (a r : ℕ) :
    Matrix (Fin (stored d R a (t.freq u) r + 1)) (Fin (stored d R a (t.freq u) r + 1)) ℂ :=
  if s₀ < a then 1 else
    Matrix.of (fun k m => contactBlock t u a r k m * Driven.phase t u z k.val)

theorem drivenContactBlock_gram (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (hR : 0 < R) {a r : ℕ} (hr : r < D d R a) :
    (drivenContactBlock t u z a r).conjTranspose * drivenContactBlock t u z a r = 1 := by
  by_cases hcap : s₀ < a
  · simp [drivenContactBlock, hcap]
  simp only [drivenContactBlock, ite_eq_right hcap]
  rw [← contactBlock_gram t u hR hr]
  ext m n
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
  apply Finset.sum_congr rfl
  intro k _
  rw [show star (contactBlock t u a r k m) * star (Driven.phase t u z k.val) *
      (contactBlock t u a r k n * Driven.phase t u z k.val) =
      (star (Driven.phase t u z k.val) * Driven.phase t u z k.val) *
        (star (contactBlock t u a r k m) * contactBlock t u a r k n) by ring,
    contactPhase_gram, one_mul]

end QG.Scalar.Records
