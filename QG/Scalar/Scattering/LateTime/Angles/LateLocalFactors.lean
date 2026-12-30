import QG.Scalar.Scattering.LateTime.Angles.LateLocalAlgebra
import QG.Scalar.Scattering.LateTime.Angles.LateLocalPositive

/-! Finite slot operations and the corresponding denominator floors. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {X Y Z : Type} {S : ℝ → Set X} {a b : ℝ → X → ℝ}

namespace LateFloor

theorem const {c : ℝ} (hc : 0 < c) : LateFloor S (fun _ _ => c) := by
  refine ⟨1,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hc] with η he x _
  exact (pow_one η).trans_le he.2

theorem parameter : LateFloor S (fun η _ => η) :=
  ⟨1,Eventually.of_forall (fun η _ _ => (pow_one η).le)⟩

theorem mono (h : LateFloor S a) (hle : ∀ η, ∀ x ∈ S η, a η x ≤ b η x) :
    LateFloor S b := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  filter_upwards [hn] with η he x hx
  exact (he x hx).trans (hle η x hx)

theorem mul (ha : LateFloor S a) (hb : LateFloor S b) :
    LateFloor S (fun η x => a η x * b η x) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨m+n,?_⟩
  filter_upwards [hm,hn,Ioc_mem_nhdsGT one_pos] with η hu hv he x hx
  rw [pow_add]
  exact mul_le_mul (hu x hx) (hv x hx) (pow_nonneg he.1.le _)
    ((pow_nonneg he.1.le _).trans (hu x hx))

theorem pow (ha : LateFloor S a) (n : ℕ) : LateFloor S (fun η x => a η x ^ n) := by
  obtain ⟨m,hm⟩ := ha
  refine ⟨m*n,?_⟩
  filter_upwards [hm,Ioc_mem_nhdsGT one_pos] with η hu he x hx
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg he.1.le _) (hu x hx) _

theorem sqrt (ha : LateFloor S a) : LateFloor S (fun η x => Real.sqrt (a η x)) := by
  obtain ⟨n,hn⟩ := ha
  refine ⟨n,?_⟩
  filter_upwards [hn,Ioc_mem_nhdsGT one_pos] with η hu he x hx
  exact Real.le_sqrt_of_sq_le ((pow_le_of_le_one (pow_nonneg he.1.le n)
    (pow_le_one₀ he.1.le he.2) (by decide : 2 ≠ 0)).trans (hu x hx))

theorem inv [NormedAddCommGroup X] (ha : LateFloor S a) (hl : LateLocal S a) :
    LateFloor S (fun η x => (a η x)⁻¹) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hl
  refine ⟨n,?_⟩
  filter_upwards [hm,hn,Ioc_mem_nhdsGT one_pos] with η hu hv he x hx
  have h₀ := (pow_pos he.1 _).trans_le (hu x hx)
  have h₁ := (hv x hx x (by rw [sub_self,norm_zero]; exact pow_nonneg he.1.le _)).left
  rw [Real.norm_of_nonneg h₀.le] at h₁
  simpa only [inv_inv] using inv_anti₀ h₀ h₁

theorem div [NormedAddCommGroup X] (ha : LateFloor S a) (hb : LateFloor S b)
    (hl : LateLocal S b) : LateFloor S (fun η x => a η x / b η x) := by
  simpa only [div_eq_mul_inv] using ha.mul (hb.inv hl)

theorem div_const (ha : LateFloor S a) {c : ℝ} (hc : 0 < c) :
    LateFloor S (fun η x => a η x / c) := by
  simpa only [div_eq_mul_inv] using ha.mul (const (inv_pos.mpr hc))

end LateFloor

namespace LateLocal

variable [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

theorem div (ha : LateLocal S a) (hb : LateLocal S b) (hf : LateFloor S b) :
    LateLocal S (fun η x => a η x / b η x) := by
  simpa only [div_eq_mul_inv] using ha.mul (hb.inv hf)

theorem div_const (ha : LateLocal S a) (c : ℝ) : LateLocal S (fun η x => a η x / c) := by
  simpa only [div_eq_mul_inv] using ha.mul (const c⁻¹)

theorem abs (ha : LateLocal S a) : LateLocal S (fun η x => |a η x|) := ha.norm

theorem fst {f : ℝ → X → Y × Z} (h : LateLocal S f) :
    LateLocal S (fun η x => (f η x).1) :=
  h.contraction Prod.fst fun a b => norm_fst_le (a-b)

theorem snd {f : ℝ → X → Y × Z} (h : LateLocal S f) :
    LateLocal S (fun η x => (f η x).2) :=
  h.contraction Prod.snd fun a b => norm_snd_le (a-b)

theorem leg {n : ℕ} {f : ℝ → X → Shell n} (h : LateLocal S f) (i : Fin n) :
    LateLocal S (fun η x => f η x i) :=
  h.contraction (fun u => u i) fun a b => norm_le_pi_norm (a-b) i

theorem coord {f : ℝ → X → Space3} (h : LateLocal S f) (i : Axis) :
    LateLocal S (fun η x => f η x i) :=
  h.contraction (fun u => u i) fun a b => PiLp.norm_apply_le (a-b) i

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℝ → X → Y} (h : ∀ i, LateLocal S (f i)) :
    LateLocal S (fun η x => ∑ i ∈ s, f i η x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (S := S) (0 : Y))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {f : ι → ℝ → X → ℝ} (h : ∀ i, LateLocal S (f i)) :
    LateLocal S (fun η x => ∏ i ∈ s, f i η x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (S := S) (1 : ℝ))
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end LateLocal

theorem LateFloor.prod {ι : Type} (s : Finset ι) {f : ι → ℝ → X → ℝ}
    (h : ∀ i, LateFloor S (f i)) : LateFloor S (fun η x => ∏ i ∈ s, f i η x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (LateFloor.const (S := S) one_pos)
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end QG.Scalar.Scattering
