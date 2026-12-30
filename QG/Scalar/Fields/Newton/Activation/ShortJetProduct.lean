import QG.Scalar.Fields.Newton.Activation.ShortJetSplit

/-! Ordered products on the displaced joint graph. Split the remainder
from the right factor before applying the expansion of the left one. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {H : Hilbert} {T Y : Op H} {C D L : ℝ}

/-- The right remainder lies at order m. On its low part the same
weight also pays order m+1, and on its high part it pays the full
operator norm of the left factor. -/
theorem ShortJet.mul {J : Spectrum H} {V : Unitary H H} {a b : ℝ} {m : ℕ}
    (h : ShortJet J V T L b m C) (g : ShortJet J V Y L a m D)
    (hJ : J.nonnegative) (hL : 1 ≤ L) :
    ShortJet J V (T*Y) L (b*a) m (5*C*D) := by
  have hC := (norm_nonneg T).trans h.op
  have hD := (norm_nonneg Y).trans g.op
  have hCD : C*D ≤ 5*C*D := by linarith only [mul_nonneg hC hD]
  refine ⟨(norm_mul_le T Y).trans ((mul_le_mul h.op g.op (norm_nonneg _) hC).trans hCD),?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.scalar g.scalar (abs_nonneg _) hC).trans hCD
  intro v
  obtain ⟨w,hError,hw⟩ := g.step v
  obtain ⟨l,u,split,hi,lo⟩ := short_weight_split hJ hL m w
  obtain ⟨z,e₁,hz⟩ := h.step v
  obtain ⟨r,e₂,hr⟩ := h.step l
  let N := shortWeight J L (m+1) v
  have hN : 0 ≤ N := shortWeight_nonneg hL _ _
  have pos := mul_nonneg hC (mul_nonneg hD hN)
  have high : ‖V u.val‖ ≤ D*N := by rw [V.norm_map]; exact hi.trans hw
  have low : C * shortWeight J L (m+1) l ≤ C * (D*N) :=
    mul_le_mul_of_nonneg_left ((lo _ (Nat.le_succ m)).trans hw) hC
  have left {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ C*N) : |a| * x ≤ C*(D*N) := by
    rw [mul_left_comm C]
    exact mul_le_mul g.scalar hX hx hD
  let A := (a:ℂ) • z
  let B := (b:ℂ) • l
  refine ⟨A + B + r,?_,?_⟩
  · let e := Y (V v.val) - (a • V v.val + V w.val)
    let e' := T (V v.val) - (b • V v.val + V z.val)
    let e'' := T (V l.val) - (b • V l.val + V r.val)
    have p₁ : ‖T e‖ ≤ C*(D*N) :=
      (T.le_of_opNorm_le h.op e).trans (mul_le_mul_of_nonneg_left hError hC)
    have p₂ : ‖T (V u.val)‖ ≤ C*(D*N) :=
      (T.le_of_opNorm_le h.op _).trans (mul_le_mul_of_nonneg_left high hC)
    have p₃ : ‖a • e'‖ ≤ C*(D*N) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact left (norm_nonneg _) e₁
    have eq : (T*Y) (V v.val) - ((b*a) • V v.val + V (A+B+r).val) =
        (T e + T (V u.val)) + (a • e' + e'') := by
      change T (Y (V v.val)) - _ = _
      simp only [e,e',e'',A,B,split,Submodule.coe_add,Submodule.coe_smul,map_add,map_sub,
        ← Complex.coe_smul, Complex.ofReal_mul,map_smul,smul_add,smul_sub,smul_smul]
      rw [mul_comm (b:ℂ) (a:ℂ)]
      abel
    rw [eq]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add p₁ p₂))
      ((norm_add_le _ _).trans (add_le_add p₃ (e₂.trans low)))).trans ?_)
    change _ ≤ 5*C*D*N
    linarith only [pos]
  · have p₁ : shortWeight J L m A ≤ C*(D*N) := by
      unfold A
      rw [shortWeight_smul]
      exact left (shortWeight_nonneg hL _ _) hz
    have p₂ : shortWeight J L m B ≤ C*(D*N) := by
      unfold B
      rw [shortWeight_smul]
      exact mul_le_mul h.scalar ((lo _ le_rfl).trans hw) (shortWeight_nonneg hL _ _) hC
    refine (shortWeight_add hL _ _).trans ((add_le_add
      ((shortWeight_add hL _ _).trans (add_le_add p₁ p₂)) (hr.trans low)).trans ?_)
    change _ ≤ 5*C*D*N
    linarith only [pos]

theorem ShortJets.mul {q : ℕ} {S : Sectors H} {c : Constants} {f : Amp} {t y : Amp → ℝ}
    (h : ShortJets q S c L f T t C) (g : ShortJets q S c L f Y y D) :
    ShortJets q S c L f (T*Y) (t*y) (5*C*D) :=
  ⟨h.1,fun m hm => (h.2 m hm).mul (g.2 m hm) (S.joint_nonnegative c.quantum zero_le_one) h.1⟩

end QG.Scalar.Fields
