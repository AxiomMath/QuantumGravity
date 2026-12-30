import QG.Approximation.Regulators.NumberGraphs

/-! Fixed finite shifts and polynomial entry bounds. Sum over finite rows in the common graph for the insertion, so the difference needs no additional domain assumption. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n w u p : ℕ} {C R δ : ℝ} {T V : Entries n}
    {b : HilbertBasis (Occupation n) ℂ H.E} {A B : Spectrum H} {x y z : H.E}

structure EntryOrder (w u : ℕ) (C : ℝ) (T : Entries n) : Prop where
  nonneg : 0 ≤ C
  width : ∀ i j, T i j ≠ 0 → Shift w i j
  bound : ∀ i j, ‖T i j‖ ≤ C * shiftLevel j ^ u

def sparseCost (n w p : ℕ) : ℝ := (((2*w+1)^n : ℕ) : ℝ) * (1+(w:ℝ))^p

theorem sparseCost_pos (n w p : ℕ) : 0 < sparseCost n w p := by
  unfold sparseCost
  positivity

namespace EntryOrder

theorem mono (h : EntryOrder w u C T) {w' u' : ℕ} {C' : ℝ} (hw : w ≤ w')
    (hu : u ≤ u') (hc : C ≤ C') : EntryOrder w' u' C' T :=
  ⟨h.nonneg.trans hc,fun i j hj => (h.width i j hj).mono hw,fun i j =>
    (h.bound i j).trans (mul_le_mul hc (pow_le_pow_right₀ (shiftLevel_one j) hu)
      (pow_nonneg (shiftLevel_pos _).le _) (h.nonneg.trans hc))⟩

theorem action (h : EntryOrder w u C T) (ha : MatrixColumns A.operator b T)
    (hx : InPower b (p+u) x R) :
    ∃ y, Graph A.operator x y ∧ InPower b p y (sparseCost n w p * C * R) := by
  obtain ⟨z,hz,hz'⟩ := hx
  rw [Nat.cast_add] at hz
  have he (i j) : ‖T i j‖ ≤ C * shiftLevel j ^ (u : ℝ) := by
    rw [Real.rpow_natCast]
    exact h.bound i j
  obtain ⟨v,hv,t,ht,ht'⟩ := (sparse_of_shift h.width).step (multClosed A
    Recognition.freqMeas) ha shiftLevel_one h.nonneg (by positivity : 0 ≤ 1+(w:ℝ))
    he (fun i j hij => (h.width i j hij).shiftLevel_mul) (Nat.cast_nonneg p) hz
  rw [Real.rpow_natCast] at ht'
  refine ⟨v,hv,t,ht,ht'.trans ?_⟩
  rw [show (((2*w+1)^n : ℕ):ℝ) * (C * (1+(w:ℝ))^p) = sparseCost n w p * C by
    unfold sparseCost; ring]
  exact mul_le_mul_of_nonneg_left hz' (mul_nonneg (sparseCost_pos ..).le h.nonneg)

theorem difference (h : EntryOrder w u C (T-V)) (ha : MatrixColumns A.operator b T)
    (hb : MatrixColumns B.operator b V) (hx : InPower b (p+u) x R)
    (hy : Graph A.operator x y) (hz : Graph B.operator x z) :
    InPower b p (y-z) (sparseCost n w p * C * R) := by
  classical
  let K := (1+(w:ℝ))^p * C
  let N := (2*w+1)^n
  have hc := h.nonneg
  have hk : 0 ≤ K := by unfold K; positivity
  have hentry (i j) (hij : (T-V) i j ≠ 0) :
      |shiftLevel i ^ (p:ℝ)| * ‖(T-V) i j‖ ≤ K * |shiftLevel j ^ ((p+u:ℕ):ℝ)| := by
    rw [Real.rpow_natCast,Real.rpow_natCast,abs_of_nonneg (pow_nonneg (shiftLevel_pos _).le _),
      abs_of_nonneg (pow_nonneg (shiftLevel_pos _).le _)]
    refine (mul_le_mul (pow_le_pow_left₀ (shiftLevel_pos i).le
      (h.width i j hij).shiftLevel_mul p) (h.bound i j) (norm_nonneg _) (by
        have := shiftLevel_pos j; positivity)).trans_eq ?_
    rw [mul_pow,pow_add]
    unfold K
    ring
  obtain ⟨v,hv,hv'⟩ := hx
  have hr := (norm_nonneg v).trans hv'
  rw [show sparseCost n w p * C = (N:ℝ) * K by unfold sparseCost K N; ring]
  apply (weightBoundIff b shiftLevel p (y-z) (by positivity)).mpr
  intro t
  let s := t.biUnion fun i => (shift_cover i w).choose
  have hrow (i) (hi : i ∈ t) (j) (hj : (T-V) j i ≠ 0) : j ∈ s :=
    Finset.mem_biUnion.mpr ⟨i,hi,(shift_cover i w).choose_spec.2 j (h.width j i hj)⟩
  have hadj : (A.operator-B.operator).IsFormalAdjoint (A.operator-B.operator) := by
    intro a d
    rw [LinearPMap.sub_apply,LinearPMap.sub_apply,inner_sub_left,inner_sub_right]
    exact congrArg₂ (· - ·)
      (Recognition.realSymmetric A measurable_id ⟨a,a.property.1⟩ ⟨d,d.property.1⟩)
      (Recognition.realSymmetric B measurable_id ⟨a,a.property.2⟩ ⟨d,d.property.2⟩)
  have hd {a d e : H.E} (ha : Graph A.operator a d) (hb : Graph B.operator a e) :
      Graph (A.operator-B.operator) a (d-e) := by
    obtain ⟨ha,rfl⟩ := ha
    obtain ⟨hb,rfl⟩ := hb
    exact ⟨⟨ha,hb⟩,rfl⟩
  have hcol : MatrixColumns (A.operator-B.operator) b (T-V) := by
    intro i
    obtain ⟨a,h₁,h₁'⟩ := ha i
    obtain ⟨d,h₂,h₂'⟩ := hb i
    exact ⟨_,hd h₁ h₂,fun j => by
      rw [map_sub,lp.coeFn_sub,Pi.sub_apply,h₁',h₂']; rfl⟩
  have sp := sparse_of_shift h.width
  have hh := finiteSparseUpper (T-V) N sp.col sp.row (fun i => shiftLevel i ^ (p:ℝ))
    (fun i => shiftLevel i ^ ((p+u:ℕ):ℝ)) K hentry s t (b.repr x)
  have he := (weightBoundIff b shiftLevel (p+u:ℕ) x hr).mp ⟨v,hv,hv'⟩ s
  rw [mul_pow]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (hh.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  rw [hcol.row hadj (hd hy hz) i (hrow i hi)]

end EntryOrder
end QG.Approximation
