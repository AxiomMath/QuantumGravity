import QG.Cutoffs.FamilyPrefix
import QG.Cutoffs.JetSupport

/-! Off-diagonal comparison at a fixed site. The finite prefix is one
band. Each complete later pair contributes its own dyadic estimate.
The wall and subtraction act on the diagonal only. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {P : Expansion n}

private theorem entryNorm (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (A : CoreOp n)
    (i j : Occupation n) :
    ‖coreEntry hh U A i j‖ ≤ ‖core hh U (A (unitPoly hh U j))‖ := by
  apply (norm_inner_le_norm _ _).trans
  rw [unitPoly_norm,one_mul]

namespace RadialTests
variable (R : RadialTests hh U P)

def first : CoreOp n := polyQuant hbar (P.jet (2*R.K))

def remainder (i : ℕ) : CoreOp n :=
  polyQuant hbar (P.jet (2*(R.K+i+1))) - polyQuant hbar (P.jet (2*(R.K+i))) -
    weight hh U (R.part i)

def extended (b : Series) (k : ℕ) (w : Wall) (e : ℝ) : CoreOp n :=
  polyQuant hbar (addWall b (2*(R.K+k)) w (P.jet (2*(R.K+k)))) +
    ((1-e : ℝ) : ℂ) • 1

theorem firstEstimateOf {C a : ℝ} (hC : 0 ≤ C) (hq : R.Prefix C) (ha : 0 < a)
    (hp : ∀ m, a * powerWeight (R.K+0+1) m ≤ R.part 0 m)
    (b : Series) (k : ℕ) (hk : 0 < k) (w : Wall) (i j : Occupation n) :
    ‖coreEntry hh U R.first i j‖ ≤ C / a * R.axis b k w j := by
  have h : a * powerWeight R.K j ≤ R.axis b k w j :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega)) ha.le).trans
        (((hp j).trans (R.present hk b _ w j)).trans (R.axisAbove b w j))
  apply (entryNorm hh U _ _ _).trans
  apply (hq _).trans
  rw [weight_unitPoly, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (powerWeight_pos _ _).le, unitPoly_norm,mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left h hC)

theorem firstEstimate (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Series) (k : ℕ), 0 < k → ∀ (w : Wall) i j,
      ‖coreEntry hh U R.first i j‖ ≤ C * R.axis b k w j := by
  obtain ⟨a,ha,hp⟩ := R.contribution hn 0
  obtain ⟨C,hC,hq⟩ := R.prefixBound
  exact ⟨C / a,by positivity,R.firstEstimateOf hC hq ha hp⟩

theorem remainderEstimate (b : Series) {k t : ℕ} (ht : t < k) (w : Wall) (i j : Occupation n) :
    ‖coreEntry hh U (R.remainder t) i j‖ ≤ dyadic (t+1+4) * R.axis b k w j := by
  apply (entryNorm hh U _ _ _).trans
  rw [remainder,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub]
  apply (R.error t (unitPoly hh U j)).trans
  change dyadic _ * ‖core hh U (weight hh U (R.part t) (unitPoly hh U j))‖ ≤ _
  rw [weight_unitPoly,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (R.partNonneg _ _),unitPoly_norm,mul_one]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    ((R.present ht b _ w j).trans (R.axisAbove b w j)) (R.partNonneg _ _)
    (by unfold dyadic; positivity)

theorem remainderSupport (t : ℕ) (i j : Occupation n)
    (h : coreEntry hh U (R.remainder t) i j ≠ 0) : Shift (2*(R.K+(t+1))) i j := by
  by_contra hx
  have he : i ≠ j := by rintro rfl; exact hx (Shift.refl _ _)
  rw [← Nat.add_assoc] at hx
  apply h
  rw [remainder,coreEntry_sub,coreEntry_sub,coreEntry_weight,diagEntry_ne _ he,
    quantOutside hh U _ _ (P.jetDegree _) _ _ hx,
    quantOutside hh U _ _ (P.jetDegree _) _ _ (fun e => hx (e.mono (by omega))),sub_zero,sub_zero]

def bands (k : ℕ) : ℕ → Entries n
  | 0 => coreEntry hh U R.first
  | t+1 => if t < k then coreEntry hh U (R.remainder t) else 0

theorem bandSupport (k t : ℕ) (i j : Occupation n)
    (h : R.bands k t i j ≠ 0) : Shift (2*(R.K+t)) i j := by
  cases t with
  | zero =>
    by_contra hx
    exact h (quantOutside hh U _ _ (P.jetDegree _) _ _ hx)
  | succ t =>
    rw [bands] at h
    split at h
    · exact R.remainderSupport _ _ _ h
    · exact (h rfl).elim

theorem bandSum (b : Series) (k : ℕ) (w : Wall) (e : ℝ) (i j : Occupation n)
    (he : i ≠ j) :
    HasSum (fun t => R.bands k t i j) (coreEntry hh U (R.extended b k w e) i j) := by
  have hsum : ∑ t ∈ Finset.range k, coreEntry hh U (R.remainder t) i j =
      coreEntry hh U (polyQuant hbar (P.jet (2*(R.K+k)))) i j - coreEntry hh U R.first i j := by
    induction k with
    | zero => simp [first]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih,remainder,coreEntry_sub,coreEntry_sub,coreEntry_weight,
        diagEntry_ne _ he,sub_zero, ← Nat.add_assoc]
      abel
  have ht : HasSum (fun t => R.bands k t i j)
      (∑ t ∈ Finset.range (k+1), R.bands k t i j) :=
    hasSum_sum_of_ne_finset_zero (by
      intro m hm
      cases m with
      | zero => simp at hm
      | succ t =>
        simp only [Finset.mem_range,Nat.succ_lt_succ_iff] at hm
        rw [bands,ite_eq_right hm]
        rfl)
  rw [Finset.sum_range_succ',Finset.sum_congr (s₂ := Finset.range k)
    (g := fun t => coreEntry hh U (R.remainder t) i j) rfl (fun t ht => by
      rw [bands,ite_eq_left (Finset.mem_range.mp ht)]), hsum,bands,sub_add_cancel] at ht
  rw [extended,coreEntry_add,coreEntry_smul,coreEntry_one,ite_eq_right he,mul_zero,add_zero,
    wall_quant hh U,coreEntry_add,coreEntry_weight,diagEntry_ne _ he,add_zero]
  exact ht

end RadialTests
end QG.Cutoffs
