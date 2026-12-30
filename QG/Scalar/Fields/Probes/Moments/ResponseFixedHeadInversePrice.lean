import QG.Scalar.Fields.Probes.Moments.ResponseFixedBodyMoment
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentInitialCut
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! The assigned binding image of the fixed head reads the compressed
price in ordinary cut coordinates, before the final three inverse factors. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open QG.Scalar.Binding.PhysicalBindingShiftGraph (vacancy_fixes_energy fixed_zero_before_start)
open private block_lower_ge from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadSupport
open private cut_norm_le from QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds
open private projection_apply_norm_le rowRanges_orthogonal from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedTableDomain
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private response_moment_graph_spectral from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

/-- The ordinary-energy version of an assigned unit strip, in physical units. -/
def responseFixedPhysicalStrip (c : Constants) (i : ℕ) : Set ℝ :=
  Ico (c.mass * (i : ℝ)) (c.mass * ((i : ℝ) + 1))

private theorem fixedPhysicalStrip_disjoint (c : Constants) :
    Pairwise (fun i j => Disjoint (responseFixedPhysicalStrip c i) (responseFixedPhysicalStrip c j)) := by
  have sep {i j : ℕ} (h : i < j) : Disjoint (responseFixedPhysicalStrip c i) (responseFixedPhysicalStrip c j) := by
    have hij : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    refine Set.disjoint_left.mpr fun e hi hj => ?_
    exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left hij (mass_pos c).le) hj.1)) hi.2
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact sep h
  · exact (sep h).symm

private theorem fixedStripOnBindingImage (D : Binding M) (m i : ℕ) (v : x.H.E) :
    let u := M.compressed.P (stripWindow i) (D.compression.fixed m v)
    x.F.energy.P (responseFixedPhysicalStrip c i) (f.binding u) = f.binding u := by
  intro u
  let C := D.compression
  let P := M.compressed.P (stripWindow i)
  have hP : P * P = P := by
    change _ = M.compressed.P (stripWindow i)
    rw [← M.compressed.inter (stripWindow i) (stripWindow i) measurableSet_Ico measurableSet_Ico,
      inter_self]
  have hC : C.fixed m * C.fixed m = C.fixed m := (C.fixedProjection m).2
  have hPC : P (C.fixed m u) = u := by
    change ((P * C.fixed m) * (P * C.fixed m)) v = (P * C.fixed m) v
    have hComm : C.fixed m * P = P * C.fixed m :=
      (C.blockSpectral m (stripWindow i) measurableSet_Ico).eq
    rw [← mul_assoc, mul_assoc P, hComm, ← mul_assoc P, mul_assoc (P * P), hC, hP]
  exact vacancy_fixes_energy (D.assignedVacancy i m 0) measurableSet_Ico
    (fun d hd => ⟨mul_le_mul_of_nonneg_left hd.1 (mass_pos c).le,
      mul_lt_mul_of_pos_left hd.2 (mass_pos c)⟩) (D.installedWave m i u hPC)

private theorem bindingFixedRow_strip (D : Binding M) (m i : ℕ) (v : x.H.E) :
    x.F.energy.P (responseFixedPhysicalStrip c i) (f.binding (D.compression.fixed m v)) =
      f.binding (M.compressed.P (stripWindow i) (D.compression.fixed m v)) := by
  let E := x.F.energy
  let w : ℕ → x.H.E := fun j => f.binding (M.compressed.P (stripWindow j) (D.compression.fixed m v))
  let P (j : ℕ) := E.P (responseFixedPhysicalStrip c j)
  have hs : HasSum w (f.binding (D.compression.fixed m v)) :=
    (D.assignedCover m v).mapL (unitaryOp f.binding)
  have hFixed (j : ℕ) : P j (w j) = w j := fixedStripOnBindingImage D m j v
  have hz (j : ℕ) (hj : j ≠ i) : P i (w j) = 0 := by
    rw [← hFixed j, ← mul_apply_eq_comp]
    have hI (k : ℕ) : MeasurableSet (responseFixedPhysicalStrip c k) := measurableSet_Ico
    unfold P
    rw [← E.inter _ _ (hI i) (hI j),
      disjoint_iff_inter_eq_empty.mp (fixedPhysicalStrip_disjoint c hj.symm)]
    exact (lawZero E MeasurableSet.empty _).mp measure_empty
  exact ((hs.mapL (P i)).unique (hasSum_single i hz)).trans (hFixed i)

/-- Binding intertwines every assigned compressed strip with the
ordinary physical strip on the entire fixed head, including joint
superpositions of its fourth-power scales. -/
theorem response_binding_fixed_head_strip (D : Binding M) {v : x.H.E} (hv : M.fixed v = v)
    (i : ℕ) :
    x.F.energy.P (responseFixedPhysicalStrip c i) (f.binding v) =
      f.binding (M.compressed.P (stripWindow i) v) := by
  let C := D.compression
  let P := x.F.energy.P (responseFixedPhysicalStrip c i)
  let Q := M.compressed.P (stripWindow i)
  have hs := C.fixedSum v
  rw [hv] at hs
  let U := unitaryOp f.binding
  have h₁ := (hs.mapL U).mapL P
  have h₂ := (hs.mapL Q).mapL U
  exact h₁.unique (h₂.congr_fun fun m => (bindingFixedRow_strip D m i v))

private theorem fixedImageProjection :
    IsStarProjection (pullOp f.binding.symm M.fixed) := by
  have hI : IsStarProjection (projector M.I₂) := by
    refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
    · ext u
      change M.I₂ (M.I₂.toContinuousLinearMap.adjoint
        (M.I₂ (M.I₂.toContinuousLinearMap.adjoint u))) = _
      rw [adjointIso]
      rfl
    · rw [projector, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have h := hI.one_sub
  rw [M.completion.2.1, sub_sub_cancel] at h
  exact h

private theorem fixedHead_idempotent (a : x.H.E) : M.fixed (M.fixed a) = M.fixed a := by
  have h := DFunLike.congr_fun (fixedImageProjection (M := M)).isIdempotentElem.eq (f.binding a)
  change f.binding (M.fixed (f.binding.symm (f.binding (M.fixed (f.binding.symm (f.binding a)))))) =
    f.binding (M.fixed (f.binding.symm (f.binding a))) at h
  simp only [f.binding.symm_apply_apply] at h
  exact f.binding.injective h

private theorem fixedImageProjection_commutes (D : Binding M) (i : ℕ) :
    Commute (pullOp f.binding.symm M.fixed) (x.F.energy.P (responseFixedPhysicalStrip c i)) := by
  let Q := pullOp f.binding.symm M.fixed
  let P := x.F.energy.P (responseFixedPhysicalStrip c i)
  let R := M.compressed.P (stripWindow i)
  let C := D.compression
  have hQ : IsStarProjection Q := fixedImageProjection (M := M)
  have hP : IsSelfAdjoint P := x.F.energy.symm _ measurableSet_Ico
  have hQR (v : x.H.E) : M.fixed (R v) = R (M.fixed v) := by
    apply (C.fixedSum (R v)).unique
    exact ((C.fixedSum v).mapL R).congr_fun fun m =>
      DFunLike.congr_fun (C.blockSpectral m (stripWindow i) measurableSet_Ico).eq v
  have hQPQ : Q * (P * Q) = P * Q := by
    ext w
    let v := M.fixed (f.binding.symm w)
    have hv : M.fixed v = v := fixedHead_idempotent _
    have h := response_binding_fixed_head_strip D hv i
    change P (f.binding v) = f.binding (R v) at h
    change f.binding (M.fixed (f.binding.symm (P (f.binding v)))) = P (f.binding v)
    rw [h, f.binding.symm_apply_apply, hQR, hv]
  have hQPt : Q * (P * Q) = Q * P := by
    simpa only [star_mul, hQ.isSelfAdjoint.star_eq, hP.star_eq, mul_assoc] using congrArg star hQPQ
  exact hQPt.symm.trans hQPQ

/-- The actual compressed strip coefficients of the full fixed head
are square-summable at the original ordinary input price. This estimate
holds for every finite set of (unrounded within-strip) coefficients, with
constant one and an arbitrary nonnegative power. -/
theorem response_binding_fixed_head_projection_weighted_strips (D : Binding M) {w y : x.H.E}
    {q : ℝ} (hq : 0 ≤ q)
    (hy : Graph (x.F.energy.power q) w y) (I : Finset ℕ) :
    let v := M.fixed (f.binding.symm w)
    (∑ i ∈ I, ((1 + c.mass * (i : ℝ)) ^ q * ‖M.compressed.P (stripWindow i) v‖) ^ 2) ≤
      ‖y‖ ^ 2 := by
  intro v
  let Q := pullOp f.binding.symm M.fixed
  have hv : M.fixed v = v := fixedHead_idempotent _
  let E := x.F.energy
  let P (i : ℕ) := E.P (responseFixedPhysicalStrip c i)
  have hMeas (i : ℕ) : MeasurableSet (responseFixedPhysicalStrip c i) := measurableSet_Ico
  have hProj (i : ℕ) : IsStarProjection (P i) := by
    refine ⟨?_, E.symm _ (hMeas i)⟩
    change P i * P i = P i
    dsimp only [P]
    rw [← E.inter _ _ (hMeas i) (hMeas i), inter_self]
  have hApart : Pairwise (fun i j => P i * P j = 0) := by
    intro i j hij
    dsimp only [P]
    rw [← E.inter _ _ (hMeas i) (hMeas j),
      disjoint_iff_inter_eq_empty.mp (fixedPhysicalStrip_disjoint c hij)]
    apply ContinuousLinearMap.ext
    intro w
    exact (lawZero E MeasurableSet.empty w).mp measure_empty
  have hRow (i : ℕ) : (1 + c.mass * (i : ℝ)) ^ q * ‖M.compressed.P (stripWindow i) v‖ ≤ ‖P i y‖ := by
    let lo := c.mass * (i : ℝ)
    let hi := c.mass * ((i : ℝ) + 1)
    have hLo : 0 ≤ lo := by unfold lo; positivity [mass_pos c]
    have hPos : 0 < 1 + lo := by linarith only [hLo]
    have hGraph : Graph (E.power q) (P i w) (P i y) :=
      projectionGraph (hMeas i) (powerMeas q) hy
    have hP : E.P (Icc lo hi) * P i = P i := by
      dsimp only [P]
      rw [← E.inter _ _ measurableSet_Icc (hMeas i),
        inter_eq_right.mpr (show responseFixedPhysicalStrip c i ⊆ Icc lo hi from Ico_subset_Icc_self)]
    have hBound := cut_norm_le E hq hLo (u := hi) hGraph
    rw [← mul_apply_eq_comp, hP] at hBound
    have hEq : P i (f.binding v) = f.binding (M.compressed.P (stripWindow i) v) :=
      response_binding_fixed_head_strip D hv i
    have hContract : ‖M.compressed.P (stripWindow i) v‖ ≤ ‖P i w‖ := by
      rw [← f.binding.norm_map (M.compressed.P (stripWindow i) v), ← hEq]
      change ‖(P i * Q) w‖ ≤ _
      rw [← (fixedImageProjection_commutes D i).eq]
      exact projection_apply_norm_le (fixedImageProjection (M := M)) (P i w)
    change (1 + lo) ^ q * ‖M.compressed.P (stripWindow i) v‖ ≤ _
    calc
      _ ≤ (1 + lo) ^ q * ((1 + lo) ^ (-q) * ‖P i y‖) :=
        mul_le_mul_of_nonneg_left (hContract.trans hBound) (Real.rpow_nonneg hPos.le _)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hPos, add_neg_cancel, Real.rpow_zero, one_mul]
  let a (i : ℕ) : (P i).range := ⟨P i y, ⟨y, rfl⟩⟩
  have hSq : ‖∑ i ∈ I, P i y‖ ^ 2 = ∑ i ∈ I, ‖P i y‖ ^ 2 := (rowRanges_orthogonal P hProj hApart).norm_sum a I
  have hTotal : IsStarProjection (∑ i ∈ I, P i) := by
    classical
    clear hSq a
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using IsStarProjection.zero (Op x.H)
    | insert i J hi ih =>
      rw [Finset.sum_insert hi]
      refine (hProj i).add ih ?_
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => hApart (show i ≠ j from fun h => hi (h ▸ hj))
  have hTotalNorm : ‖∑ i ∈ I, P i y‖ ≤ ‖y‖ := by
    rw [← sum_apply]
    exact projection_apply_norm_le hTotal y
  calc
    _ ≤ ∑ i ∈ I, ‖P i y‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (by positivity [mass_pos c]) (hRow i) _
    _ = ‖∑ i ∈ I, P i y‖ ^ 2 := hSq.symm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hTotalNorm _

theorem response_binding_fixed_head_weighted_strips (D : Binding M) {v y : x.H.E}
    (hv : M.fixed v = v) {q : ℝ} (hq : 0 ≤ q)
    (hy : Graph (x.F.energy.power q) (f.binding v) y) (I : Finset ℕ) :
    (∑ i ∈ I, ((1 + c.mass * (i : ℝ)) ^ q * ‖M.compressed.P (stripWindow i) v‖) ^ 2) ≤
      ‖y‖ ^ 2 := by
  simpa only [f.binding.symm_apply_apply, hv] using
    response_binding_fixed_head_projection_weighted_strips D hq hy I

private theorem compressedStrip_row_price (D : Binding M) (hfirst : 1024 ≤ M.first)
    (m i : ℕ) (v : x.H.E) (h : M.compressed.P (stripWindow i) (D.compression.fixed m v) ≠ 0) :
    scale m / 4 ≤ (i : ℝ) := by
  have hm : M.first ≤ m := by
    by_contra! hm
    exact h (by rw [fixed_zero_before_start D.compression hm, zero_apply, map_zero])
  let A := M.compressed
  let a := scale m
  let W := Icc (a - 8 * a ^ (3 / 4 : ℝ)) (4 * a)
  have hFix : A.P W (D.compression.fixed m v) = D.compression.fixed m v :=
    DFunLike.congr_fun (D.compression.blockSpectrum m) v
  have hMeet : (stripWindow i ∩ W).Nonempty := by
    by_contra! he
    apply h
    rw [← hFix, ← mul_apply_eq_comp, ← A.inter (stripWindow i) W measurableSet_Ico measurableSet_Icc,
      he]
    exact (lawZero A MeasurableSet.empty _).mp measure_empty
  obtain ⟨e, heI, heW⟩ := hMeet
  have hlo := (block_lower_ge (hfirst.trans hm)).trans heW.1
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hfirst.trans hm
  have hA : 4 ≤ a := by
    change 4 ≤ (m : ℝ) ^ 4
    have ha : (4 : ℝ) ≤ m := by linarith only [hm']
    exact ha.trans (le_self_pow₀ (by linarith only [ha]) (by norm_num : 4 ≠ 0))
  linarith only [hlo, heI.2, hA]

/-- The fixed-head coefficients at their original fourth-power prices have
one square-sum bound, uniform over all finite subsets of the actual
fixed compression. This follows from the exact compressed strips,
without summing absolute values over rows in a common physical band. -/
theorem response_binding_fixed_head_projection_weighted_rows (D : Binding M)
    (hfirst : 1024 ≤ M.first) {w y : x.H.E} {q : ℝ} (hq : 0 ≤ q)
    (hy : Graph (x.F.energy.power q) w y) (F : Finset ℕ) :
    let v := M.fixed (f.binding.symm w)
    (∑ m ∈ F, ((scale m) ^ q * ‖D.compression.fixed m v‖) ^ 2) ≤
      (((4 / c.mass) ^ q) * ‖y‖) ^ 2 := by
  intro v
  let C := D.compression
  let P (i : ℕ) := M.compressed.P (stripWindow i)
  let w (m i : ℕ) := P i (C.fixed m v)
  let price m := (scale m) ^ q
  let weight i := (1 + c.mass * (i : ℝ)) ^ q
  let B := (4 / c.mass) ^ q
  have hB : 0 ≤ B := by unfold B; positivity [mass_pos c]
  have hWeight (i : ℕ) : 0 ≤ weight i := by unfold weight; positivity [mass_pos c]
  have hProj (i : ℕ) : IsStarProjection (P i) := by
    refine ⟨?_, M.compressed.symm _ measurableSet_Ico⟩
    change P i * P i = P i
    dsimp only [P]
    rw [← M.compressed.inter (stripWindow i) (stripWindow i) measurableSet_Ico measurableSet_Ico,
      inter_self]
  have hApart : Pairwise (fun i j => P i * P j = 0) := by
    intro i j hij
    have hSep {a b : ℕ} (hab : a < b) : Disjoint (stripWindow a) (stripWindow b) := by
      have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      exact Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge (hle.trans hb.1)) ha.2
    have hSep' : Disjoint (stripWindow i) (stripWindow j) := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hSep h
      · exact (hSep h).symm
    dsimp only [P]
    rw [← M.compressed.inter (stripWindow i) (stripWindow j) measurableSet_Ico measurableSet_Ico,
      disjoint_iff_inter_eq_empty.mp hSep']
    apply ContinuousLinearMap.ext
    intro u
    exact (lawZero M.compressed MeasurableSet.empty u).mp measure_empty
  have hFixedProj (m : ℕ) : IsStarProjection (C.fixed m) :=
    ⟨(C.fixedProjection m).2, (C.fixedProjection m).1⟩
  have hPiece (m i : ℕ) : price m * ‖w m i‖ ≤ B * (weight i * ‖w m i‖) := by
    by_cases hz : w m i = 0
    · simp only [hz, norm_zero, mul_zero, le_refl]
    have hL := compressedStrip_row_price D hfirst m i v hz
    have hp : price m ≤ B * weight i := by
      unfold price B weight
      rw [← Real.mul_rpow (by positivity [mass_pos c] : 0 ≤ 4 / c.mass)
        (by positivity [mass_pos c] : 0 ≤ 1 + c.mass * (i : ℝ))]
      refine Real.rpow_le_rpow (by unfold scale; positivity) ?_ hq
      have he : 4 / c.mass * (1 + c.mass * (i : ℝ)) = 4 / c.mass + 4 * (i : ℝ) := by
        field_simp [ne_of_gt (mass_pos c)]
      rw [he]
      have hp : 0 ≤ 4 / c.mass := by positivity [mass_pos c]
      linarith only [hL, hp]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (by ring)
  have hAcross (i : ℕ) : (∑ m ∈ F, ‖w m i‖ ^ 2) ≤ ‖P i v‖ ^ 2 := by
    have hcomm (m : ℕ) : w m i = C.fixed m (P i v) := by
      exact DFunLike.congr_fun (C.blockSpectral m (stripWindow i) measurableSet_Ico).eq.symm v
    let u (m : ℕ) : (C.fixed m).range := ⟨C.fixed m (P i v), ⟨P i v, rfl⟩⟩
    have hSq := (rowRanges_orthogonal C.fixed hFixedProj C.fixedApart).norm_sum u F
    change ‖∑ m ∈ F, C.fixed m (P i v)‖ ^ 2 = ∑ m ∈ F, ‖C.fixed m (P i v)‖ ^ 2 at hSq
    have hTot : IsStarProjection (∑ m ∈ F, C.fixed m) := by
      classical
      clear hSq u
      induction F using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using IsStarProjection.zero (Op x.H)
      | insert m J hm ih =>
        rw [Finset.sum_insert hm]
        refine (hFixedProj m).add ih ?_
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun k hk => C.fixedApart (show m ≠ k from fun he => hm (he ▸ hk))
    simp only [hcomm, ← sum_apply] at hSq ⊢
    rw [← hSq]
    exact pow_le_pow_left₀ (norm_nonneg _) (projection_apply_norm_le hTot _) 2
  have hAlong (m : ℕ) : HasSum (fun i => (price m * ‖w m i‖) ^ 2)
      ((price m * ‖C.fixed m v‖) ^ 2) := by
    let u (i : ℕ) : (P i).range := ⟨w m i, ⟨C.fixed m v, rfl⟩⟩
    have hs : HasSum (w m) (C.fixed m v) := D.assignedCover m v
    have hn : HasSum (fun i => ‖w m i‖ ^ 2) (‖C.fixed m v‖ ^ 2) := by
      change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ‖w m i‖ ^ 2) _ _
      exact (hs.norm.pow 2).congr (fun s => (rowRanges_orthogonal P hProj hApart).norm_sum u s)
    simpa only [mul_pow] using hn.mul_left (price m ^ 2)
  have hLimit : Tendsto (fun J : Finset ℕ => ∑ m ∈ F, ∑ i ∈ J, (price m * ‖w m i‖) ^ 2)
      atTop (𝓝 (∑ m ∈ F, (price m * ‖C.fixed m v‖) ^ 2)) :=
    tendsto_finsetSum F (fun m _ => hAlong m)
  refine le_of_tendsto' hLimit fun J => ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ J, (B * weight i) ^ 2 * ∑ m ∈ F, ‖w m i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← mul_pow, mul_assoc]
      exact pow_le_pow_left₀ (by unfold price scale; positivity) (hPiece m i) _
    _ ≤ ∑ i ∈ J, (B * weight i) ^ 2 * ‖P i v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hAcross i) (sq_nonneg _)
    _ = B ^ 2 * ∑ i ∈ J, (weight i * ‖P i v‖) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (response_binding_fixed_head_projection_weighted_strips D hq hy J) (sq_nonneg _)

theorem response_binding_fixed_head_weighted_rows (D : Binding M) (hfirst : 1024 ≤ M.first)
    {v y : x.H.E} (hv : M.fixed v = v) {q : ℝ} (hq : 0 ≤ q)
    (hy : Graph (x.F.energy.power q) (f.binding v) y) (F : Finset ℕ) :
    (∑ m ∈ F, ((scale m) ^ q * ‖D.compression.fixed m v‖) ^ 2) ≤
      (((4 / c.mass) ^ q) * ‖y‖) ^ 2 := by
  simpa only [f.binding.symm_apply_apply, hv] using
    response_binding_fixed_head_projection_weighted_rows D hfirst hq hy F

/-- On one fixed row, binding takes the whole row into the ordinary
energy strip hull of its compressed price. The bound is for the actual
binding unitary, including all resolved sub-strips. -/
theorem response_binding_fixed_row_band (D : Binding M) {m : ℕ} (hm : 1024 ≤ m) (v : x.H.E) :
    let lo := c.mass * (scale m / 4)
    let hi := c.mass * (4 * scale m + 1)
    let w := f.binding (D.compression.fixed m v)
    x.F.energy.P (Icc lo hi) w = w := by
  intro lo hi w
  let C := D.compression
  let E := x.F.energy
  let Q := E.P (Icc lo hi)
  let a := scale m
  let W := Icc (a - 8 * a ^ (3/4 : ℝ)) (4 * a)
  have hA : 4 ≤ a := by
    have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
    change 4 ≤ (m : ℝ) ^ 4
    have hb : (4 : ℝ) ≤ m := by linarith only [hm']
    exact hb.trans (le_self_pow₀ (by linarith only [hb]) (by norm_num : 4 ≠ 0))
  have hBlock : M.compressed.P W (C.fixed m v) = C.fixed m v :=
    DFunLike.congr_fun (C.blockSpectrum m) v
  have hSum := (D.assignedCover m v).mapL (unitaryOp f.binding)
  change HasSum (fun i => f.binding (M.compressed.P (stripWindow i) (C.fixed m v))) w at hSum
  apply (hSum.mapL Q).unique
  refine hSum.congr_fun fun i => ?_
  let u := M.compressed.P (stripWindow i) (C.fixed m v)
  change Q (f.binding u) = f.binding u
  by_cases hMeet : (stripWindow i ∩ W).Nonempty
  · obtain ⟨d, hd, hdW⟩ := hMeet
    have hlo : a / 2 ≤ d := (block_lower_ge hm).trans hdW.1
    have hhi : d ≤ 4 * a := hdW.2
    have hI : responseFixedPhysicalStrip c i ⊆ Icc lo hi := by
      intro e he
      change _ ≤ e ∧ e ≤ _
      have hlow : a / 4 ≤ (i : ℝ) := by linarith only [hA, hlo, hd.2]
      have hhigh : (i : ℝ) + 1 ≤ 4 * a + 1 := by linarith only [hhi, hd.1]
      exact ⟨(mul_le_mul_of_nonneg_left hlow (mass_pos c).le).trans he.1,
        he.2.le.trans (mul_le_mul_of_nonneg_left hhigh (mass_pos c).le)⟩
    have hcut := fixedStripOnBindingImage D m i v
    change E.P _ (f.binding u) = f.binding u at hcut
    calc
      _ = Q (E.P _ (f.binding u)) := congrArg Q hcut.symm
      _ = _ := by
        rw [← mul_apply_eq_comp,
          ← E.inter (Icc lo hi) (responseFixedPhysicalStrip c i) measurableSet_Icc measurableSet_Ico,
          inter_eq_right.mpr hI, hcut]
  · have hEmpty : stripWindow i ∩ W = ∅ := not_nonempty_iff_eq_empty.mp hMeet
    have hu : u = 0 := by
      change M.compressed.P (stripWindow i) (C.fixed m v) = 0
      rw [← hBlock, ← mul_apply_eq_comp,
        ← M.compressed.inter (stripWindow i) W measurableSet_Ico measurableSet_Icc, hEmpty]
      exact (lawZero M.compressed MeasurableSet.empty _).mp measure_empty
    rw [hu, map_zero, map_zero]

private theorem fixedRows_decompose (C : Compression M) (m : ℕ) (v : x.H.E) :
    let w := C.fixed m v
    C.row m false w + C.row m true w = w := by
  intro w
  have h₀ : C.row m false * C.row m true = 0 := C.rowApart (by simp : (m, false) ≠ (m, true))
  have h₁ : C.row m true * C.row m false = 0 := C.rowApart (by simp : (m, true) ≠ (m, false))
  have hFalse : C.row m false * C.fixed m = C.row m false := by
    rw [C.fixed_eq, mul_add, mul_sub, ← mul_assoc, h₀, zero_mul, sub_zero, add_zero,
      (C.rowProjection m false).2]
  have hTrue : C.row m true * C.fixed m = C.row m true - C.row m true * M.moving := by
    rw [C.fixed_eq, mul_add, mul_sub, ← mul_assoc, h₁, (C.rowProjection m true).2, zero_add]
  change ((C.row m false * C.fixed m) + (C.row m true * C.fixed m)) v = C.fixed m v
  rw [hFalse, hTrue, ← C.fixed_eq]

/-- The maximal half-energy and clipped moment on a fixed block include
the retained part of the moving copy as well as the whole ordinary copy.
The constant is independent of the surviving subspace within the block. -/
theorem response_fixed_blocks_mixed_price (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ first : ℕ, ∃ K > (0 : ℝ), ∀ (C : Compression M) (m : ℕ), first ≤ m → ∀ v : x.H.E,
      let w := C.fixed m v
      ∃ z y, Graph ((S.fock c.hbar).energy.power (1 / 2)) w z ∧
        ResponseMomentGraph S 2 w y ∧ ‖z‖ + ‖y‖ ≤ K * (scale m) ^ (23 / 15 : ℝ) * ‖w‖ := by
  obtain ⟨first, K, hK, hrows⟩ := response_fixed_body_row_mixed_price x S hF p
  refine ⟨first, 2 * K, by positivity, ?_⟩
  intro C m hm v w
  by_cases hfirst : M.first ≤ m
  · have hmem (copy : Bool) : C.row m copy w ∈ rowSpan x p m copy univ := by
      rw [← C.rowRange m hfirst]
      exact ⟨w, rfl⟩
    obtain ⟨z₀, y₀, hz₀, hy₀, hn₀⟩ := hrows m hm false univ (C.row m false w) (hmem false)
    obtain ⟨z₁, y₁, hz₁, hy₁, hn₁⟩ := hrows m hm true univ (C.row m true w) (hmem true)
    have hsum : C.row m false w + C.row m true w = w := fixedRows_decompose C m v
    have hz : Graph ((S.fock c.hbar).energy.power (1 / 2)) w (z₀ + z₁) := by
      rw [← hsum]
      exact graphMem.mpr (((S.fock c.hbar).energy.power (1 / 2)).graph.add_mem
        (graphMem.mp hz₀) (graphMem.mp hz₁))
    have hy : ResponseMomentGraph S 2 w (y₀ + y₁) := by
      intro n
      rw [← hsum]
      filter_upwards [hy₀ n, hy₁ n, S.wave_add n y₀ y₁,
        S.wave_add n (C.row m false w) (C.row m true w)] with k h₀ h₁ hAddY hAddW
      rw [hAddY, hAddW, Pi.add_apply, Pi.add_apply, h₀, h₁, smul_add]
    have hnorm (copy : Bool) : ‖C.row m copy w‖ ≤ ‖w‖ :=
      projection_apply_norm_le ⟨(C.rowProjection m copy).2, (C.rowProjection m copy).1⟩ w
    have hK' : 0 ≤ K * (scale m) ^ (23 / 15 : ℝ) := by unfold scale; positivity
    refine ⟨z₀ + z₁, y₀ + y₁, hz, hy, ?_⟩
    calc
      _ ≤ (‖z₀‖ + ‖z₁‖) + (‖y₀‖ + ‖y₁‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = (‖z₀‖ + ‖y₀‖) + (‖z₁‖ + ‖y₁‖) := by ring
      _ ≤ K * (scale m) ^ (23 / 15 : ℝ) * ‖w‖ + K * (scale m) ^ (23 / 15 : ℝ) * ‖w‖ :=
        add_le_add (hn₀.trans (mul_le_mul_of_nonneg_left (hnorm false) hK'))
          (hn₁.trans (mul_le_mul_of_nonneg_left (hnorm true) hK'))
      _ = _ := by ring
  · have hw : w = 0 := by simp only [w, fixed_zero_before_start C (lt_of_not_ge hfirst), zero_apply]
    refine ⟨0, 0, ?_, ?_, by simp [hw]⟩
    · rw [hw]
      exact graphMem.mpr (((S.fock c.hbar).energy.power (1 / 2)).graph.zero_mem)
    · rw [hw]
      apply (response_moment_graph_spectral S 2 0 0).mpr
      exact graphMem.mpr (Submodule.zero_mem _)

theorem response_fixed_block_mixed_price (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (C : Compression M) :
    ∃ first : ℕ, ∃ K > (0 : ℝ), ∀ m ≥ first, ∀ v : x.H.E,
      let w := C.fixed m v
      ∃ z y, Graph ((S.fock c.hbar).energy.power (1 / 2)) w z ∧
        ResponseMomentGraph S 2 w y ∧ ‖z‖ + ‖y‖ ≤ K * (scale m) ^ (23 / 15 : ℝ) * ‖w‖ := by
  obtain ⟨first, K, hK, hRows⟩ := response_fixed_blocks_mixed_price (M := M) S hF
  exact ⟨first, K, hK, hRows C⟩

/-- On a fixed block, the literal seven-factor inverse has the two
maximal graph prices at order `23/15` of the ordinary energy after the
inverse particle, regular and placement maps. The factor through the
remaining inverse maps is exact on this block. -/
theorem response_fixed_head_inverse_row (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : Binding M) (hf : Assigned x f) :
    ∃ first : ℕ, ∃ K > (0 : ℝ), ∀ m ≥ first, ∀ (u y : x.H.E),
      let w := f.placement.symm (f.regular.symm (f.particle.symm u))
      Graph (x.F.energy.power (23 / 15)) w y →
      D.compression.fixed m (f.binding.symm w) = f.binding.symm w →
      ∃ z a, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z ∧
        ResponseMomentGraph S 2 (x.J.symm u) a ∧ ‖z‖ + ‖a‖ ≤ K * ‖y‖ := by
  obtain ⟨first, K, hK, hrows⟩ := response_fixed_block_mixed_price S hF D.compression
  let q : ℝ := 23 / 15
  have hq : 0 ≤ q := by unfold q; norm_num
  let B := (4 / c.mass) ^ q
  have hB : 0 < B := Real.rpow_pos_of_pos (div_pos (by norm_num) (mass_pos c)) _
  refine ⟨max 1024 first, K * B, mul_pos hK hB, ?_⟩
  intro m hm u y w hy hrow
  let v := f.binding.symm w
  change D.compression.fixed m v = v at hrow
  have hfV : f.binding v = w := f.binding.apply_symm_apply w
  have hfixed : M.fixed v = v := by
    rw [← hrow, D.compression.fixesBlock, hrow]
  have hInv : x.J.symm u = v := response_initial_fixed_head M hf u hfixed
  let lo := c.mass * (scale m / 4)
  let hi := c.mass * (4 * scale m + 1)
  have hlo : 0 ≤ lo := by unfold lo scale; positivity [mass_pos c]
  have hCut := response_binding_fixed_row_band D ((le_max_left _ _).trans hm) v
  change x.F.energy.P (Icc lo hi) (f.binding (D.compression.fixed m v)) = _ at hCut
  rw [hrow, hfV] at hCut
  have hwN : ‖w‖ ≤ (1 + lo) ^ (-q) * ‖y‖ := by
    simpa only [hCut] using cut_norm_le x.F.energy hq hlo (u := hi) hy
  have hvN : ‖v‖ ≤ (1 + lo) ^ (-q) * ‖y‖ := by simpa only [v, f.binding.symm.norm_map] using hwN
  have hScale : (scale m) ^ q ≤ B * (1 + lo) ^ q := by
    rw [← Real.mul_rpow (by positivity [mass_pos c] : 0 ≤ 4 / c.mass) (by linarith only [hlo])]
    apply Real.rpow_le_rpow (by unfold scale; positivity) _ hq
    have hEq : (4 / c.mass) * lo = scale m := by unfold lo; field_simp [ne_of_gt (mass_pos c)]
    rw [mul_add, mul_one, hEq]
    linarith only [show 0 ≤ 4 / c.mass by positivity [mass_pos c]]
  have hCancel : (1 + lo) ^ q * (1 + lo) ^ (-q) = 1 := by
    rw [← Real.rpow_add (by linarith only [hlo]), add_neg_cancel, Real.rpow_zero]
  obtain ⟨z, a, hz, ha, hn⟩ := hrows m ((le_max_right _ _).trans hm) v
  rw [hrow] at hz ha hn
  refine ⟨z, a, hInv ▸ hz, hInv ▸ ha, hn.trans ?_⟩
  calc
    _ ≤ (K * (scale m) ^ q) * ((1 + lo) ^ (-q) * ‖y‖) :=
      mul_le_mul_of_nonneg_left hvN (by unfold scale; positivity)
    _ ≤ (K * (B * (1 + lo) ^ q)) * ((1 + lo) ^ (-q) * ‖y‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hK.le)
        (by positivity [show 0 ≤ 1 + lo by linarith only [hlo]])
    _ = _ := by
      calc
        _ = (K * B) * ((1 + lo) ^ q * (1 + lo) ^ (-q)) * ‖y‖ := by ring
        _ = _ := by rw [hCancel, mul_one]

/-- At fixed positive dilation, the single-block estimate holds on the
actual finite incident vectors with a common constant over the incident
band widths. The required no-loss order-`23/15` premise is precisely on
the literal inverse particle, regular and placement prefix. -/
theorem response_fixed_head_inverse_row_of_incident_bands (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (D : Binding M) (hf : Assigned x f) {L C : ℝ} (hC : 0 < C)
    (hPrefix : ∀ (n : ℕ) (v y : x.H.E), x.F.energy.P (band freq n) v = v →
      Graph (x.F.energy.power (23 / 15)) v y →
      let u := x.F.scaling L v
      x.F.energy.graphBound (23 / 15)
        (f.placement.symm (f.regular.symm (f.particle.symm u))) (C * ‖y‖)) :
    ∃ first : ℕ, ∃ K > (0 : ℝ), ∀ m ≥ first, ∀ (n : ℕ) (v y : x.H.E),
      x.F.energy.P (band freq n) v = v → Graph (x.F.energy.power (23 / 15)) v y →
      let u := x.F.scaling L v
      let a := f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm u)))
      D.compression.fixed m a = a →
      ∃ z b, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z ∧
        ResponseMomentGraph S 2 (x.J.symm u) b ∧ ‖z‖ + ‖b‖ ≤ K * ‖y‖ := by
  obtain ⟨first, K, hK, hfixed⟩ := response_fixed_head_inverse_row S hF D hf
  refine ⟨first, K * C, mul_pos hK hC, ?_⟩
  intro m hm n v y hband hy u a ha
  obtain ⟨t, ht, htn⟩ := hPrefix n v y hband hy
  obtain ⟨z, b, hz, hb, hn⟩ := hfixed m hm u t ht ha
  exact ⟨z, b, hz, hb, hn.trans ((mul_le_mul_of_nonneg_left htn hK.le).trans_eq (by ring))⟩

end QG.Scalar.Fields
