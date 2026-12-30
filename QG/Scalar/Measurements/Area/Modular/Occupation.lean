import QG.Scalar.Measurements.Area.Modular.Plane
import QG.Scalar.Measurements.Area.Focusing.AreaSourceActualBlankSquare
import QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! The Hermite occupation mean on the original carrier of a regular plane. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.Boson QG.Recognition QG.Approximation QG.Oscillator QG.Scalar.Fields

namespace QG.Scalar.Measurements.Area.Ground

open private columnMap from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

private theorem column_square_sum_le {H : Hilbert} {n : ℕ} (D : Columns H (Occupation n))
    (v : H.E) (s : Finset (Occupation n)) :
    (∑ m ∈ s, ‖(columnMap D m).adjoint v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  let O : OrthogonalFamily ℂ (fun _ : Occupation n => D.rem.E) D.V := D.orthogonal
  let M := O.linearIsometry.toContinuousLinearMap
  let z := M.adjoint v
  have hz (m : Occupation n) : z m = (columnMap D m).adjoint v := by
    apply ext_inner_left ℂ
    intro u
    calc
      ⟪u, z m⟫_ℂ = ⟪lp.single 2 m u, z⟫_ℂ := (lp.inner_single_left m u z).symm
      _ = ⟪M (lp.single 2 m u), v⟫_ℂ := M.adjoint_inner_right _ _
      _ = ⟪columnMap D m u, v⟫_ℂ := by
        change ⟪O.linearIsometry (lp.single 2 m u), v⟫_ℂ = _
        rw [O.linearIsometry_apply_single]
        rfl
      _ = _ := ((columnMap D m).adjoint_inner_right u v).symm
  have hsq : HasSum (fun m : Occupation n => ‖z m‖ ^ 2) (‖z‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) z
  have hnorm : ‖z‖ ≤ ‖v‖ := by
    change ‖M.adjoint v‖ ≤ ‖v‖
    refine (M.adjoint.le_opNorm v).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      O.linearIsometry.norm_toContinuousLinearMap_le (norm_nonneg v)
  simp only [← hz]
  exact (hsq.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans
    (hsq.tsum_eq.trans_le (pow_le_pow_left₀ (norm_nonneg _) hnorm _))

private theorem split_outer_ev {H K : Hilbert} {n : ℕ} (D : Columns H (Occupation n))
    (J : Split K D.rem H) (b : HilbertBasis (Occupation n) ℂ K.E)
    (hJ : ∀ m u, J.pair (b m) u = D.V m u) (v : H.E) (m : Occupation n) :
    (ev v (J.left.pull (outer (b m) (b m)))).re = ‖(columnMap D m).adjoint v‖ ^ 2 := by
  let M := QG.Witness.pairWith (QG.Scalar.Records.swapLegs J) (b m)
  have he : columnMap D m = M := by
    ext u : 1
    exact (hJ m u).symm
  rw [he]
  change (⟪v, (QG.Scalar.Records.swapLegs J).right.pull (outer (b m) (b m)) v⟫_ℂ).re = _
  rw [QG.Scalar.Records.right_outer]
  change (⟪v, M (M.adjoint v)⟫_ℂ).re = _
  rw [← M.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem raising_rows {c : Constants} {x : Realized c} (w : Field x) {n : ℕ}
    (A : PlaneAction x.H n) (B : Resolution n 0) {q p : Fin n → Amp}
    (hs : Shift q p) (hW : ∀ z, A.W z = w.W (planeAmp q p z))
    (i : Fin n) (m : Occupation n) (u : A.spectator.E) :
    let U := planeCoord n
    let D := A.columns (K := oscillatorSpace n) (g := n) (s := 0) B U (hermiteKet_total one_pos B U)
    ∃ Q P,
      Graph (w.Φ (q i)).operator (D.V m u) Q ∧
      Graph (w.Φ (p i)).operator (D.V m u) P ∧
      Q - Complex.I • P =
        ((2 * scale 1 * Real.sqrt ((m i : ℝ) + 1) : ℝ) : ℂ) • D.V (m + step i) u := by
  intro U D
  have hQ : Stone (w.Φ (q i)) (fun t => A.W (PlaneAction.point B (t • axisKick B i))) := by
    simp_rw [PlaneAction.point_q_axis, hW, planeAmp_q_axis]
    exact w.physical _ (hs.1 i).1
  have hP : Stone (w.Φ (p i))
      (fun t => A.W (PlaneAction.point B (t • phaseTurn (axisKick B i)))) := by
    simp_rw [PlaneAction.point_p_axis, hW, planeAmp_p_axis]
    exact w.physical _ (hs.1 i).2
  obtain ⟨Q, P, hq, hp, he⟩ := raise_graph one_pos B U m i
  let E := A.copy (K := oscillatorSpace n) (g := n) (s := 0) B U u
  refine ⟨E Q, E P, A.copy_graph (K := oscillatorSpace n) (g := n) (s := 0) B U (hermiteKet_total one_pos B U) u _ hQ hq,
    A.copy_graph (K := oscillatorSpace n) (g := n) (s := 0) B U (hermiteKet_total one_pos B U) u _ hP hp, ?_⟩
  rw [← map_smul, ← map_sub]
  have he' : Q - Complex.I • P =
      ((2 * scale 1 * Real.sqrt ((m i : ℝ) + 1) : ℝ) : ℂ) • occupationBasis one_pos U (m + step i) := by
    simpa only [Complex.ofReal_one, one_smul, Nat.cast_add, Nat.cast_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using he
  rw [he', map_smul]
  rfl

private theorem occupation_coordinate_sum_le {H : Hilbert} {n : ℕ}
    (D : Columns H (Occupation n)) (i : Fin n) (v η : H.E) (s : Finset (Occupation n))
    (hrow : ∀ m, (columnMap D m).adjoint η =
      ((2 * scale 1 * Real.sqrt ((m i : ℝ) + 1) : ℝ) : ℂ) •
        (columnMap D (m + step i)).adjoint v) :
    (∑ m ∈ s, (m i : ℝ) * ‖(columnMap D m).adjoint v‖ ^ 2) ≤
      ‖η‖ ^ 2 / (2 * scale 1) ^ 2 := by
  classical
  let t := s.filter fun m => 0 < m i
  let f : Occupation n → Occupation n := fun m => m - step i
  have hadd (m : Occupation n) (hm : m ∈ t) : f m + step i = m := by
    funext j
    change m j - step i j + step i j = m j
    apply Nat.sub_add_cancel
    by_cases h : j = i
    · subst j
      simpa [step] using Nat.succ_le_of_lt (Finset.mem_filter.mp hm).2
    · simp [step, h]
  have hnorm (m : Occupation n) (hm : m ∈ t) : ‖(columnMap D (f m)).adjoint η‖ ^ 2 =
      (2 * scale 1) ^ 2 * ((m i : ℝ) * ‖(columnMap D m).adjoint v‖ ^ 2) := by
    have hcast : ((f m i : ℕ) : ℝ) + 1 = m i := by
      have hh := congrFun (hadd m hm) i
      change f m i + step i i = m i at hh
      rw [show step i i = 1 by simp [step]] at hh
      exact_mod_cast hh
    rw [hrow, hadd m hm, hcast, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  have hscale : 0 < (2 * scale 1) ^ 2 := by unfold scale; positivity
  apply (le_div_iff₀ hscale).mpr
  rw [mul_comm, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not s (fun m => 0 < m i)]
  have hzero : (∑ m ∈ s with ¬0 < m i, (2 * scale 1) ^ 2 *
      ((m i : ℝ) * ‖(columnMap D m).adjoint v‖ ^ 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hz : m i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hm).2
    simp [hz]
  rw [hzero, add_zero]
  change (∑ m ∈ t, _) ≤ _
  rw [Finset.sum_congr rfl (fun m hm => (hnorm m hm).symm)]
  rw [← Finset.sum_image (f := fun m => ‖(columnMap D m).adjoint η‖ ^ 2) (fun m hm l hl h =>
    (hadd m hm).symm.trans ((congrArg (· + step i) h).trans (hadd l hl)))]
  exact column_square_sum_le D η _

set_option maxHeartbeats 800000 in
/-- The actual ground's diagonal in the oscillator factor has a finite total
occupation mean, with no nonemptiness assumption on the finite set of axes. -/
theorem ground_plane_occupation {c : Constants} {x : Realized c} (w : Field x)
    {factors : Factors x} (hAssigned : Assigned x factors) (a : Shear c) (T : Sectors x.H)
    (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    {n : ℕ} (A : PlaneAction x.H n) (B : Resolution n 0)
    (J : Split (oscillatorSpace n) A.spectator x.H)
    (hJ : ∀ u v, J.pair u v = A.copy (K := oscillatorSpace n) (g := n) (s := 0) B (planeCoord n) v u)
    {q p : Fin n → Amp} (hs : Shift q p) (hW : ∀ z, A.W z = w.W (planeAmp q p z)) :
    let e := occupationBasis (H := oscillatorSpace n) one_pos (planeCoord n)
    Summable (fun m => (Oscillator.level m : ℝ) * (ev x.o (J.left.pull (outer (e m) (e m)))).re) := by
  classical
  intro e
  let U := planeCoord n
  let D := A.columns (K := oscillatorSpace n) (g := n) (s := 0) B U (hermiteKet_total one_pos B U)
  have hql (i : Fin n) : ∃ y, Graph (w.Φ (q i)).operator x.o y := by
    obtain ⟨_, _, _, _, _, _, hy⟩ := rareReturn_opening_stone_column hAssigned w a T b hBoundary (hs.1 i).1
    exact ⟨_, hy⟩
  have hpl (i : Fin n) : ∃ y, Graph (w.Φ (p i)).operator x.o y := by
    obtain ⟨_, _, _, _, _, _, hy⟩ := rareReturn_opening_stone_column hAssigned w a T b hBoundary (hs.1 i).2
    exact ⟨_, hy⟩
  choose yq hq using hql
  choose yp hp using hpl
  let η (i : Fin n) := yq i + Complex.I • yp i
  have hrows (i : Fin n) (m : Occupation n) : (columnMap D m).adjoint (η i) =
      ((2 * scale 1 * Real.sqrt ((m i : ℝ) + 1) : ℝ) : ℂ) •
        (columnMap D (m + step i)).adjoint x.o := by
    apply ext_inner_left ℂ
    intro u
    obtain ⟨Q, P, hQ, hP, hR⟩ := raising_rows w A B hs hW i m u
    have hqs := QG.Spectral.symmetricPair (realSymmetric (w.Φ (q i)) (f := id) measurable_id) hQ (hq i)
    have hps := QG.Spectral.symmetricPair (realSymmetric (w.Φ (p i)) (f := id) measurable_id) hP (hp i)
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪D.V m u, yq i + Complex.I • yp i⟫_ℂ = _
    rw [inner_add_right, inner_smul_right,
      ← hqs, ← hps]
    have hh := congrArg (fun z : x.H.E => ⟪z, x.o⟫_ℂ) hR
    change ⟪Q - Complex.I • P, x.o⟫_ℂ = _ at hh
    rw [inner_sub_left, inner_smul_left, Complex.conj_I, neg_mul, sub_neg_eq_add,
      inner_smul_left, Complex.conj_ofReal] at hh
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    exact hh
  have hread (m : Occupation n) := split_outer_ev D J e (fun l u => hJ (e l) u) x.o m
  simp only [hread]
  refine summable_of_sum_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (c := ∑ i, ‖η i‖ ^ 2 / (2 * scale 1) ^ 2) fun s => ?_
  simp only [Oscillator.level, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => occupation_coordinate_sum_le D i x.o (η i) s (hrows i)

end QG.Scalar.Measurements.Area.Ground
