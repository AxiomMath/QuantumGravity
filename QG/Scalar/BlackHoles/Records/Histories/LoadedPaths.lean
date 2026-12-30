import QG.Scalar.BlackHoles.Records.Histories.LoadCoeff
import QG.Scalar.BlackHoles.Records.Histories.PathSums

/-! The classical history law is the exact first moment of the quantum experiment
with its old register, cell phases, and arbitrary incident letters. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Load)

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

def inputColumn {n : ℕ} (v : Fin n → ℂ) (a : ℕ) : ℂ :=
  if ha : a < n then v ⟨a,ha⟩ else 0

theorem inputColumn_pair (d : Mesh) (R : ℝ) (s : ℕ) (v w : Fin (D d R s) → ℂ) :
    levelPair d R s (inputColumn v) (inputColumn w) = ∑ a, v a * conj (w a) := by
  rw [levelPair,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun a _ => by simp [inputColumn]

theorem pathVector_expand (z : Draw t) (π : Path t) (v : Fin (D d R s₀) → ℂ)
    (m : ℕ) (hm : m ≤ t.slots*t.rounds) (b : ℕ) :
    pathVector t z π m (inputColumn v) b = ∑ a,
      pathVector t z π m (fun i => if i = a.val then 1 else 0) b * v a := by
  induction m generalizing b with
  | zero =>
    by_cases h : b < D d R s₀
    · rw [Finset.sum_eq_single (⟨b,h⟩ : Fin (D d R s₀))]
      · simp [pathVector_zero,inputColumn,h]
      · intro a _ hne
        have h' : b ≠ a.val := fun he => hne (Fin.ext he.symm)
        simp [pathVector_zero,h']
      · simp
    · have hne (a : Fin (D d R s₀)) : b ≠ a.val := fun he => h (he.symm ▸ a.isLt)
      simp [pathVector_zero,hne,inputColumn,h]
  | succ m ih =>
    let u : t.Port := ⟨m,hm⟩
    have hh := ih (Nat.le_of_succ_le hm)
    rw [show m+1 = u.val+1 from rfl]
    simp only [pathVector_succ t z π u]
    simp only [stepVector,show u.val = m from rfl,hh,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm

theorem amplitude_apply (z : Draw t) (π : Path t) (v : Fin (D d R s₀) → ℂ) (b : ℕ) :
    (∑ a, amplitude t z π a.val b * v a) =
      pathVector t z π (t.slots*t.rounds) (inputColumn v) b := by
  simp only [amplitude_eq_pathVector]
  exact (pathVector_expand t z π v _ le_rfl b).symm

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}
variable (L : Load A i h d s₀ ε δ)

def endLevel (π : Path t) := prior t π (t.slots*t.rounds)

def loadedPair (z : Draw t) (π : Path t) (v w : Letters.E) (ρ : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (D d R (endLevel t π)), ∑ a : Fin L.old,
    L.amplitudes t z v a π j ρ * conj (L.amplitudes t z w a π j ρ)

private def row (v : Letters.E) (a : Fin L.old) (ρ : ℝ) :=
  inputColumn (fun j => L.coeff v a j ρ)

theorem amplitudes_eq_pathVector (z : Draw t) (v : Letters.E) (a : Fin L.old)
    (π : Path t) (j : ℕ) (ρ : ℝ) :
    L.amplitudes t z v a π j ρ = pathVector t z π (t.slots*t.rounds)
      (inputColumn (fun b => L.coeff v a b ρ)) j :=
  amplitude_apply t z π _ j

private theorem loadedPair_eq (z : Draw t) (π : Path t) (v w : Letters.E) (ρ : ℝ) :
    loadedPair t L z π v w ρ =
      ∑ a, pathPair t z π (t.slots*t.rounds) (row L v a ρ) (row L w a ρ) := by
  simp only [loadedPair,amplitudes_eq_pathVector]
  exact Finset.sum_comm

theorem loadedPair_sum (hR : 0 < R) (z : Draw t) (v w : Letters.E) (ρ : ℝ) :
    (∑ π, loadedPair t L z π v w ρ) = ⟪w,v⟫_ℂ := by
  simp only [loadedPair_eq]
  rw [Finset.sum_comm]
  simp only [pathPair_sum t hR,row,inputColumn_pair]
  exact load_coeff_pair L v w ρ

theorem loadedPair_average (hR : 0 < R) (π : Path t) (v w : Letters.E) (ρ : ℝ) :
    uniformAverage (fun z => loadedPair t L z π v w ρ) =
      (Driven.probability t π : ℂ) * ⟪w,v⟫_ℂ := by
  simp only [loadedPair_eq,stepAverage_sum,pathPair_average t hR,row,inputColumn_pair]
  rw [← Finset.mul_sum,load_coeff_pair]

/-- For a fixed draw the history amplitudes preserve the squared norm of
any array of coefficients on the initial grid and old slots. -/
theorem path_amplitude_sq_sum (hR : 0 < R) (z : Draw t)
    (c : Fin L.old → Fin (D d R s₀) → ℂ) :
    (∑ π, ∑ j ∈ Finset.range (D d R (endLevel t π)), ∑ a : Fin L.old,
      ‖∑ l, amplitude t z π l.val j * c a l‖ ^ 2) =
      ∑ a, ∑ l, ‖c a l‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, amplitude_apply]
  have hm := fun a => pathPair_sum t hR z (inputColumn (c a)) (inputColumn (c a))
  calc
    _ = ∑ π, ∑ a, pathPair t z π (t.slots*t.rounds) (inputColumn (c a))
        (inputColumn (c a)) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [hm, inputColumn_pair]

theorem loadedPair_shift (hR : 0 < R) (z : Draw t) (v : Letters.E) (hv : ‖v‖ = 1) (ρ σ : ℝ) :
    (∑ π, ∑ j ∈ Finset.range (D d R (endLevel t π)), ∑ a : Fin L.old,
      ‖L.amplitudes t z v a π j ρ - L.amplitudes t z v a π j σ‖^2) ≤
        (ρ-σ)^2 * R^(2*ε) := by
  let c (a : Fin L.old) (j : Fin (D d R s₀)) := L.coeff v a j ρ - L.coeff v a j σ
  have he (a : Fin L.old) (π : Path t) (b : ℕ) :
      L.amplitudes t z v a π b ρ - L.amplitudes t z v a π b σ =
        ∑ l, amplitude t z π l.val b * c a l := by
    simp only [Canonical.BH.Driven.Load.amplitudes, c, mul_sub, Finset.sum_sub_distrib]
  simp only [he, path_amplitude_sq_sum t L hR z c]
  exact load_coeff_shift L v hv ρ σ

/-- For every draw the fourth-moment Taylor estimate propagates with the
same constant through all coherent path amplitudes. -/
theorem loadedPair_symmetric_shift (hR : 0 < R) (z : Draw t) (v : Letters.E) (ρ : ℝ) :
    (∑ π, ∑ j ∈ Finset.range (D d R (endLevel t π)), ∑ a : Fin L.old,
      ‖L.amplitudes t z v a π j ρ + L.amplitudes t z v a π j (-ρ) -
        2 * L.amplitudes t z v a π j 0‖ ^ 2) ≤
      ρ ^ 4 * ∑ j : Fin L.rem, (L.cell j - massLevel d R s₀) ^ 4 *
        (ev (L.ψ v) (L.split.right.pull (diag j))).re := by
  let c (a : Fin L.old) (j : Fin (D d R s₀)) :=
    L.coeff v a j ρ + L.coeff v a j (-ρ) - 2 * L.coeff v a j 0
  have he (a : Fin L.old) (π : Path t) (b : ℕ) :
      L.amplitudes t z v a π b ρ + L.amplitudes t z v a π b (-ρ) -
        2 * L.amplitudes t z v a π b 0 =
        ∑ l, amplitude t z π l.val b * c a l := by
    simp only [Canonical.BH.Driven.Load.amplitudes, c, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [he, path_amplitude_sq_sum t L hR z c]
  exact load_coeff_symmetric_shift L v ρ

/-- The exact path law and nonnegativity eliminate unsupported histories
from each individual draw, not just from the average. -/
theorem loaded_amplitude_eq_zero (hR : 0 < R) (z : Draw t) (π : Path t)
    (hπ : Driven.probability t π = 0) (v : Letters.E) (ρ : ℝ) (j : ℕ)
    (hj : j < D d R (endLevel t π)) (a : Fin L.old) :
    L.amplitudes t z v a π j ρ = 0 := by
  let g (z : Draw t) := ∑ j ∈ Finset.range (D d R (endLevel t π)), ∑ a : Fin L.old,
    ‖L.amplitudes t z v a π j ρ‖ ^ 2
  have hg (z : Draw t) : loadedPair t L z π v v ρ = (g z : ℂ) := by
    simp only [loadedPair, g, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
  have hz := loadedPair_average t L hR π v v ρ
  let : Nonempty (Draw t) := ⟨z⟩
  have hcard : (Fintype.card (Draw t) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hπ, Complex.ofReal_zero, zero_mul, uniformAverage, hg] at hz
  have hsum : (∑ z, g z) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hcard)
  have hg₀ (q : Draw t) : 0 ≤ g q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let f (k : ℕ) (l : Fin L.old) := ‖L.amplitudes t z v l π k ρ‖ ^ 2
  have ha : f j a ≤ ∑ l : Fin L.old, f j l :=
    Finset.single_le_sum (fun l _ => sq_nonneg (‖L.amplitudes t z v l π j ρ‖)) (Finset.mem_univ a)
  have hj' : (∑ l : Fin L.old, f j l) ≤ g z := by
    change _ ≤ ∑ k ∈ Finset.range (D d R (endLevel t π)), ∑ l : Fin L.old, f k l
    exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
      sq_nonneg (‖L.amplitudes t z v l π k ρ‖)) (Finset.mem_range.mpr hj)
  have hterm : f j a ≤ ∑ q, g q :=
    (ha.trans hj').trans (Finset.single_le_sum (fun q _ => hg₀ q) (Finset.mem_univ z))
  rw [hsum] at hterm
  have hzero : ‖L.amplitudes t z v a π j ρ‖ ^ 2 = 0 :=
    le_antisymm hterm (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

end QG.Scalar.Records
