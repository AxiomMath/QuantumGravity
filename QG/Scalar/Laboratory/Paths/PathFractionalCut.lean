
import QG.Scalar.Laboratory.Paths.PathEncodingEndpoint
import QG.Scalar.Laboratory.Paths.PathPeak

/-! Exact fractional columns of the encoder and their capped charges. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel hiding scaled
open ScalarModel.Paths Boson Recognition Witness
open private pathCollar pathCollar_measurable pathCollar_compressed_move pathTurnSymbol
  pathTurnSymbol_borel pathTurnSymbol_off pathCollar_support pathTurnBlock pathTurn_entry from QG.Scalar.Laboratory.Paths.PathStripGates
open private left_mul bounded_constant_on_strip strip_near strip_measurable leg load_product
  from QG.Scalar.Laboratory.Paths.PathExport
open private moveTo_mul_first load_false_first load_first_strips
  from QG.Scalar.Laboratory.Paths.PathEncodingEndpoint

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  {w : Field x} {R : Reset l r c}

private def pathFractionalPhase (t : ℝ) : ℂ := (cis (-Real.pi * t) - 1) / 2

/-- Coefficient of the single noiseless load selected by the output of a
fractional local turn. -/
def pathFractionalWeight (t : ℝ) (a i : Fin 2) : ℂ :=
  if i = 0 then if a = 0 then 1 else 0
  else if a = 0 then -pathFractionalPhase t else 1 + pathFractionalPhase t

/-- A returned zero moves to the input label, while a returned one keeps
the initial label. -/
def pathFractionalLabel (a i : Fin 2) : Fin 2 := if a = 0 then i else 0

private theorem pathTurn_fractional_zero_strip (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    (t : ℝ) (side : Bool) (a i : Fin 2) {u : s.H.E}
    (hu : s.J.left.pull ((pathMeter w R L side).P (PathExport.strip L 0)) u = u) :
    s.J.left.pull (turn w R L t side a i) u =
      pathFractionalWeight t a i • s.J.left.pull (moveTo w l r L side (pathFractionalLabel a i)) u := by
  let M := pathMeter w R L side
  let P := M.P (pathCollar L)
  let U := moveTo w l r L side
  let f := pathTurnSymbol R L t
  let A := M.bounded f
  let F := pathTurnBlock U A
  have hU₀ : U 0 = 1 := by simp [U, moveTo]
  have hf : IsBoundedBorel f := pathTurnSymbol_borel R L t
  have hA : s.J.left.pull A u = pathFractionalPhase t • u := by
    apply bounded_constant_on_strip s M (strip_measurable L 0) hf _ hu
    intro y hy
    have hNear : |y / L| ≤ 1 / 8 := by simpa using strip_near hL hy
    change (cis (-2 * t * R.α (y / L)) - 1) / 2 = (cis (-Real.pi * t) - 1) / 2
    rw [(R.collar.2 _).2.1 hNear, show -2 * t * (Real.pi / 2) = -Real.pi * t by ring]
  have hP : s.J.left.pull P u = u := by
    change s.J.left.pull (M.P (pathCollar L)) u = u
    rw [← boundedInd M (pathCollar_measurable L)]
    have h := bounded_constant_on_strip s M (strip_measurable L 0) (indBB (pathCollar_measurable L))
      (d := 1) (fun y hy => ?_) hu
    · simpa only [one_smul] using h
    have hNear : |y / L| ≤ 1 / 8 := by simpa using strip_near hL hy
    have hy' : y ∈ pathCollar L := hNear.trans_lt (by norm_num)
    simp [ind, hy']
  have hRight : A * P = A :=
    (pathCollar_support (L := L) M hf (pathTurnSymbol_off R L t)).2
  have hCross : P * (U 1).adjoint * P = 0 := by
    have h := pathCollar_compressed_move (w := w) (R := R) (by linarith : 0 < L) side 1 0
    change P * (U 1).adjoint * U 0 * P = (if (1 : Fin 2) = 0 then P else 0) at h
    rw [hU₀, mul_one, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h
    exact h
  have hZero : A * (U 1).adjoint * P = 0 := calc
    _ = A * P * (U 1).adjoint * P := by rw [hRight]
    _ = A * (P * (U 1).adjoint * P) := by noncomm_ring
    _ = _ := by rw [hCross, mul_zero]
  have hF1 (j : Fin 2) : s.J.left.pull (F j 1) u = 0 := calc
    _ = s.J.left.pull (F j 1 * P) u := by rw [left_mul, mul_apply_eq_comp, hP]
    _ = s.J.left.pull (U j * (A * (U 1).adjoint * P)) u := by congr 2
    _ = 0 := by rw [hZero, mul_zero, map_zero, zero_apply]
  have hF0 (j : Fin 2) : s.J.left.pull (F j 0) u = pathFractionalPhase t • s.J.left.pull (U j) u := by
    change s.J.left.pull (U j * A * (U 0).adjoint) u = _
    rw [hU₀, show (1 : Op x.H).adjoint = 1 from ContinuousLinearMap.adjoint_id,
      mul_one, left_mul, mul_apply_eq_comp, hA, map_smul]
  have hT := pathTurn_entry (w := w) (R := R) (L := L) t side a i
  change turn w R L t side a i =
    if a = i then 1 + (if a = 0 then F 1 1 else F 0 0) else -F i a at hT
  change s.J.left.pull (turn w R L t side a i) u =
    pathFractionalWeight t a i • s.J.left.pull (U (pathFractionalLabel a i)) u
  rw [hT]
  fin_cases a <;> fin_cases i <;>
    simp [pathFractionalWeight, pathFractionalLabel, hF0, hF1, hU₀, s.J.left.total,
      one_apply_eq_self, add_apply, neg_apply, add_smul]

/-- On each column of the original stored blank, the exact fractional
encoding has a single noiseless path load for each pair of output controls. -/
theorem pathEncoding_fractional_column (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    (t : Bool → ℝ) (i a : Path) (n : ℕ) :
    Canonical.Paths.encoding s t i a (s.blank.vec n) =
      (pathFractionalWeight (t true) a.2 i.2 * pathFractionalWeight (t false) a.1 i.1) •
        s.J.left.pull (unitaryOp (load w l r L 0
          (pathFractionalLabel a.1 i.1, pathFractionalLabel a.2 i.2))) (s.blank.vec n) := by
  let u := s.blank.vec n
  let j : Path := (pathFractionalLabel a.1 i.1, pathFractionalLabel a.2 i.2)
  let first := s.J.left.pull (unitaryOp (load w l r L 0 (0, 0))) u
  let mid := s.J.left.pull (unitaryOp (load w l r L 0 (0, j.2))) u
  have hPos : 0 < L := by linarith
  have hFirst : s.J.left.pull ((pathMeter w R L true).P (PathExport.strip L 0)) first = first :=
    (PathExport.strips_of_reset s hPos (0, 0) n).1
  have hMid : s.J.left.pull ((pathMeter w R L false).P (PathExport.strip L 0)) mid = mid :=
    load_first_strips s hPos (0, j.2) n
  have hMoveT : s.J.left.pull (moveTo w l r L true j.2) first = mid := by
    change s.J.left.pull (moveTo w l r L true j.2)
      (s.J.left.pull (unitaryOp (load w l r L 0 (0, 0))) u) =
      s.J.left.pull (unitaryOp (load w l r L 0 (0, j.2))) u
    rw [← mul_apply_eq_comp, ← left_mul, load_product hPos (0, 0), ← mul_assoc, moveTo_mul_first,
      load_product hPos (0, j.2)]
  have hMoveF : s.J.left.pull (moveTo w l r L false j.1) mid =
      s.J.left.pull (unitaryOp (load w l r L 0 j)) u := by
    change s.J.left.pull (moveTo w l r L false j.1)
      (s.J.left.pull (unitaryOp (load w l r L 0 (0, j.2))) u) = _
    rw [← mul_apply_eq_comp, ← left_mul, load_false_first hPos (0, j.2), ← mul_assoc,
      moveTo_mul_first, load_false_first hPos j]
  change s.J.left.pull (turn w R L (t false) false a.1 i.1 * turn w R L (t true) true a.2 i.2 *
      leg (l := l) (r := r) w L (false, 0) * leg (l := l) (r := r) w L (true, 0)) u = _
  rw [mul_assoc (turn w R L (t false) false a.1 i.1 * turn w R L (t true) true a.2 i.2),
    ← load_false_first hPos (0, 0), mul_assoc, left_mul, left_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  change s.J.left.pull (turn w R L (t false) false a.1 i.1)
    (s.J.left.pull (turn w R L (t true) true a.2 i.2) first) = _
  rw [pathTurn_fractional_zero_strip s hL (t true) true a.2 i.2 hFirst]
  change s.J.left.pull (turn w R L (t false) false a.1 i.1)
    (pathFractionalWeight (t true) a.2 i.2 • s.J.left.pull (moveTo w l r L true j.2) first) = _
  rw [hMoveT, map_smul, pathTurn_fractional_zero_strip s hL (t false) false a.1 i.1 hMid]
  change pathFractionalWeight (t true) a.2 i.2 •
    (pathFractionalWeight (t false) a.1 i.1 • s.J.left.pull (moveTo w l r L false j.1) mid) = _
  rw [hMoveF, smul_smul]

private theorem pathFractionalWeight_sq_sum (t : ℝ) (i : Fin 2) :
    (∑ a : Fin 2, ‖pathFractionalWeight t a i‖ ^ 2) = 1 := by
  fin_cases i
  · simp [Fin.sum_univ_two, pathFractionalWeight]
  · let z := cis (-Real.pi * t)
    have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hp := parallelogram_law_with_norm ℂ z (1 : ℂ)
    simp only [hz, norm_one] at hp
    have he : 1 + (z - 1) / 2 = (z + 1) / 2 := by ring
    rw [Fin.sum_univ_two]
    change ‖-((z - 1) / 2)‖ ^ 2 + ‖1 + (z - 1) / 2‖ ^ 2 = 1
    rw [norm_neg, he, norm_div, norm_div]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith

private theorem pathFractionalWeight_prod_sq_sum (t : Bool → ℝ) (i : Path) :
    (∑ a : Path, ‖pathFractionalWeight (t true) a.2 i.2 *
      pathFractionalWeight (t false) a.1 i.1‖ ^ 2) = 1 := by
  simp only [norm_mul, mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul,
    pathFractionalWeight_sq_sum, one_mul]

private theorem pathColumn_read_eq {H : Hilbert} (ρ : State H) (A M U : Op H) (z : ℂ)
    (hz : ∀ n, M (ρ.vec n) = z • U (ρ.vec n)) :
    (ρ.read (M.adjoint * A * M)).re = ‖z‖ ^ 2 * (ρ.read (U.adjoint * A * U)).re := by
  have h (n : ℕ) :
      ⟪ρ.vec n, (M.adjoint * A * M) (ρ.vec n)⟫_ℂ =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * ⟪ρ.vec n, (U.adjoint * A * U) (ρ.vec n)⟫_ℂ := by
    change ⟪ρ.vec n, M.adjoint (A (M (ρ.vec n)))⟫_ℂ =
      _ * ⟪ρ.vec n, U.adjoint (A (U (ρ.vec n)))⟫_ℂ
    simp only [ContinuousLinearMap.adjoint_inner_right, hz, map_smul, inner_smul_left,
      inner_smul_right, ← mul_assoc]
    change (z * conj z) * _ = _
    rw [Complex.mul_conj, ← Complex.sq_norm]
  simp only [Density.read, h, tsum_mul_left, Complex.re_ofReal_mul]

/-- Every fractional encoding charge is a convex combination of the four
noiseless loaded charges of the same blank, for any bounded test. -/
theorem pathEncoding_charge_le_of_loaded (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    (t : Bool → ℝ) (i : Path) (T : Op x.H) {B : ℝ}
    (h : ∀ j : Path, let U := s.J.left.pull (unitaryOp (load w l r L 0 j))
      (s.blank.read (U.adjoint * s.J.left.pull T * U)).re ≤ B) :
    (∑ a : Path, let M := Canonical.Paths.encoding s t i a
      (s.blank.read (M.adjoint * s.J.left.pull T * M)).re) ≤ B := by
  let z (a : Path) := pathFractionalWeight (t true) a.2 i.2 * pathFractionalWeight (t false) a.1 i.1
  let U (a : Path) := s.J.left.pull (unitaryOp (load w l r L 0
    (pathFractionalLabel a.1 i.1, pathFractionalLabel a.2 i.2)))
  calc
    _ = ∑ a : Path, ‖z a‖ ^ 2 * (s.blank.read ((U a).adjoint * s.J.left.pull T * U a)).re := by
      apply Finset.sum_congr rfl
      intro a _
      exact pathColumn_read_eq s.blank (s.J.left.pull T) _ (U a) (z a)
        (pathEncoding_fractional_column s hL t i a)
    _ ≤ ∑ a : Path, ‖z a‖ ^ 2 * B := by
      exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (h (pathFractionalLabel a.1 i.1, pathFractionalLabel a.2 i.2)) (sq_nonneg _))
    _ = B := by rw [← Finset.sum_mul, pathFractionalWeight_prod_sq_sum t i, one_mul]

/-- The exact cut-number cap required by the pathwise prefix consumer
follows from the same cap on each noiseless loaded column. -/
theorem pathEncoding_cutNumber_le_of_loaded (s : Canonical.Paths.Stored w R L) (hL : 8 < L)
    {D : ℝ}
    (h : ∀ (j : Path) (k : ℝ), 0 < k →
      let U := s.J.left.pull (unitaryOp (load w l r L 0 j))
      let T := pullOp x.J.symm (x.F.number.bounded (fun e => ↑(max 0 (min e k))))
      (s.blank.read (U.adjoint * s.J.left.pull T * U)).re ≤ D * L ^ 2) :
    ∀ (t : Bool → ℝ) (i : Path) (k : ℝ), 0 < k →
      let T := pullOp x.J.symm (x.F.number.bounded (fun e => ↑(max 0 (min e k))))
      (∑ a : Path, let M := Canonical.Paths.encoding s t i a
        (s.blank.read (M.adjoint * s.J.left.pull T * M)).re) ≤ D * L ^ 2 := by
  intro t i k hk T
  exact pathEncoding_charge_le_of_loaded s hL t i T (fun j => h j k hk)

end QG.Scalar.Laboratory
