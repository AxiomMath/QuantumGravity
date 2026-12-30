import QG.Scalar.BlackHoles.Records.Release.ReleasedDatedShiftTail

/-! The translated occupied-orbit residual bounds the error in the
original load blocks after extracting them by the orthogonal adjoints. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding LineFibre bandProject blockVector
open QG.Canonical.BH QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven
open scoped Classical ComplexConjugate ENNReal InnerProductSpace SchwartzMap

namespace QG.Scalar.Records

open private lineFibre_right_position from QG.Scalar.BlackHoles.Records.Release.ReleasedShiftTail

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : IdleLaw.Table B} (D : IdleLaw.Placement Y T)

private theorem release_load_translated_is_late (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (hk : active R j)
    (hTime : startTime B R ≤ loadTime R) (k : Fin 3) :
    D.Q j (IdleLaw.translated A i h j (loadTime R) (ket k)) =
      IdleLaw.translated A i h j (loadTime R) (ket k) := by
  let t := loadTime R - startTime B R
  let v := releaseAdvance B j t (releaseActivationRow B A i R h j (ket k))
  let S : Set ℝ := {q | 3 * Δ B.clock.s j < |q|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  obtain ⟨g, hg⟩ := release_load_translated_lineFibre B A i R h j hj k
  let y (q : ℝ) := B.clock.data.C.bounded (forward 1 t)
    ((Ioi (3 * Δ B.clock.s j)).indicator (fun u => bandProject B.clock.data j (g u))
      (q - clockSpeed B.clock.s j * t))
  have hY : LineFibre B.clock j v y := hg.2
  have hz : y = S.indicator y := by
    funext q
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq]
    · have hshift : q - clockSpeed B.clock.s j * t ∉ Ioi (3 * Δ B.clock.s j) := by
        intro hs
        have ht₀ : 0 ≤ t := sub_nonneg.mpr hTime
        have hshift₀ := mul_nonneg (release_clockSpeed_bounds B j).1.le ht₀
        have hq' : 3 * Δ B.clock.s j < q - clockSpeed B.clock.s j * t := hs
        exact hq (lt_of_lt_of_le hq' ((sub_le_self q hshift₀).trans (le_abs_self _)))
      rw [indicator_of_notMem hq]
      dsimp only [y]
      rw [indicator_of_notMem hshift, map_zero]
  have hProj := lineFibre_right_position j hY hS
  rw [← hz] at hProj
  obtain ⟨U, hU⟩ := exists_releaseLineUnitary B.clock j
  have hPa := (hU _ _ hProj.1).mp hProj
  have ha := (hU _ _ hY.1).mp hY
  have hFixed := U.injective (hPa.trans ha.symm)
  rw [D.fullLate, release_load_translated_eq B A i R h j hk, QG.Canonical.LateRanges.lateBlock,
    ite_eq_left hj]
  change f.binding.symm (f.placement.symm (B.clock.put j
      ((B.clock.join j).right.pull (B.clock.line.X.P S)
        ((B.clock.put j).toContinuousLinearMap.adjoint
          (f.placement (f.binding (f.binding.symm (f.placement.symm (B.clock.put j v))))))))) =
    f.binding.symm (f.placement.symm (B.clock.put j v))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    adjointIso, hFixed]

private def releaseBlockIso (j : ℕ) : Iso (B.clock.H j) x.H :=
  (f.regular.trans f.particle).toLinearIsometry.comp (B.clock.put j)

private theorem releaseBlockIso_adjoint (j : ℕ) (u : x.H.E) :
    (releaseBlockIso B j).toContinuousLinearMap.adjoint u = blockVector B.clock j u := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  unfold blockVector
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(f.regular.trans f.particle) (B.clock.put j v), u⟫_ℂ =
    ⟪B.clock.put j v, (f.regular.trans f.particle).symm u⟫_ℂ
  conv_lhs =>
    rw [← (f.regular.trans f.particle).apply_symm_apply u, LinearIsometryEquiv.inner_map_map]

private theorem releaseBlockIso_orthogonal :
    OrthogonalFamily ℂ (fun j => (B.clock.H j).E) (releaseBlockIso B) := by
  intro j k hj u v
  change ⟪(f.regular.trans f.particle) (B.clock.put j u),
    (f.regular.trans f.particle) (B.clock.put k v)⟫_ℂ = 0
  rw [LinearIsometryEquiv.inner_map_map]
  exact B.clock.separate j k hj u v

private theorem release_blockVector_sum_norm_sq_le (u : x.H.E) :
    (∑' j : ℕ, ENNReal.ofReal (‖blockVector B.clock j u‖ ^ 2)) ≤ ENNReal.ofReal (‖u‖ ^ 2) := by
  let O := releaseBlockIso_orthogonal B
  let S := O.linearIsometry.toContinuousLinearMap
  let z := S.adjoint u
  have hz (j : ℕ) : z j = blockVector B.clock j u := by
    rw [← releaseBlockIso_adjoint B j u]
    apply ext_inner_left ℂ
    intro v
    calc
      ⟪v, z j⟫_ℂ = ⟪lp.single 2 j v, z⟫_ℂ :=
        (lp.inner_single_left (𝕜 := ℂ) (G := fun j => (B.clock.H j).E) j v z).symm
      _ = ⟪S (lp.single 2 j v), u⟫_ℂ := S.adjoint_inner_right _ _
      _ = ⟪(releaseBlockIso B j).toContinuousLinearMap v, u⟫_ℂ := by
        change ⟪O.linearIsometry (lp.single 2 j v), u⟫_ℂ = _
        rw [O.linearIsometry_apply_single]
        rfl
      _ = _ := ((releaseBlockIso B j).toContinuousLinearMap.adjoint_inner_right _ _).symm
  have hSq : HasSum (fun j : ℕ => ‖z j‖ ^ 2) (‖z‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) z
  have hN : ‖z‖ ≤ ‖u‖ := by
    change ‖S.adjoint u‖ ≤ ‖u‖
    refine (S.adjoint.le_opNorm u).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      O.linearIsometry.norm_toContinuousLinearMap_le (norm_nonneg u)
  simp only [← hz]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg ‖z j‖) hSq.summable, hSq.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hN _)

/-- Compare the actual joined load blocks with the original dated
positive activation rows. The only dynamical input is the canonical
translated-orbit residual at load. -/
theorem release_load_blocks_sq_le_of_translatedOrbit (A : Occupation B) (i : Bool)
    (R : ℝ) (h : A.first ≤ R) (hTime : startTime B R ≤ loadTime R)
    (hFloor : ∀ j, active R j → B.clock.s.floor ≤ j)
    (δ : ℝ) (m : ℕ) (k : Fin 3)
    (hOrbit : IdleLaw.translatedOrbit D A i h (loadTime R) δ m (ket k)) :
    (∑' j : ℕ, ENNReal.ofReal (‖blockVector B.clock j (arrival A i R h (ket k)) -
      (if active R j then releaseAdvance B j (loadTime R - startTime B R)
        (releaseActivationRow B A i R h j (ket k)) else 0)‖ ^ 2)) ≤ ENNReal.ofReal (δ ^ 2) := by
  let t := loadTime R
  let z := ket k
  let u := arrival A i R h z
  let v (j : ℕ) := if active R j then releaseAdvance B j (t - startTime B R)
        (releaseActivationRow B A i R h j z) else 0
  let y (j : ℕ) := IdleLaw.translated A i h j t z
  obtain ⟨q, hSum, g, _, hSmall⟩ := hOrbit.1
  have hNorm : ‖u - x.J q‖ ≤ δ := by
    change ‖u - x.J q‖ + ‖g‖ / c.mass ≤ δ at hSmall
    have hc : 0 ≤ c.mass := Real.sqrt_nonneg _
    exact (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hc)).trans hSmall
  have hQ (j : ℕ) : D.Q j (y j) = y j := by
    by_cases hj : active R j
    · exact release_load_translated_is_late B D A i R h j (hFloor j hj) hj hTime k
    · simp [y, IdleLaw.translated, hj]
  have hPl (j : ℕ) : x.J (f.occupied.symm (D.cosine j (y j)) + D.second j (D.sine j (y j))) =
      releaseBlockIso B j (v j) := by
    rw [← D.assigned, hQ, x.J.apply_symm_apply]
    by_cases hj : active R j
    · dsimp only [y]
      rw [release_load_translated_eq B A i R h j hj]
      simp only [Factors.stopped, releaseBlockIso, v, ite_eq_left hj, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
      rfl
    · simp [y, IdleLaw.translated, v, hj]
  have hAssemble : HasSum (fun j => releaseBlockIso B j (v j)) (x.J q) :=
    ((hSum.mapL x.J.toLinearIsometry.toContinuousLinearMap).congr_fun fun j => (hPl j).symm)
  have hRead (j : ℕ) : blockVector B.clock j (x.J q) = v j := by
    let A := (releaseBlockIso B j).toContinuousLinearMap.adjoint
    have hMapped := hAssemble.mapL A
    have hSingle : HasSum (fun a => A (releaseBlockIso B a (v a))) (A (releaseBlockIso B j (v j))) := by
      apply hasSum_single j
      intro a hne
      apply ext_inner_left ℂ
      intro p
      rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
      exact releaseBlockIso_orthogonal B hne.symm p (v a)
    exact (releaseBlockIso_adjoint B j _).symm.trans (hMapped.unique hSingle |>.trans (adjointIso _ _))
  have hDiff (j : ℕ) : blockVector B.clock j u - v j =
      blockVector B.clock j (u - x.J q) := by
    unfold blockVector
    rw [map_sub, map_sub]
    rw [← hRead]
    rfl
  change (∑' j : ℕ, ENNReal.ofReal (‖blockVector B.clock j u - v j‖ ^ 2)) ≤ _
  simp only [hDiff]
  exact (release_blockVector_sum_norm_sq_le B (u - x.J q)).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hNorm _))


/-- Large-radius loads follow activation and every active dyad is above
the native clock floor. -/
theorem release_load_date_eventually :
    ∀ᶠ R : ℝ in atTop,
      startTime B R ≤ loadTime R ∧ ∀ j, active R j → B.clock.s.floor ≤ j := by
  filter_upwards [B.Y.active 1 (by norm_num), eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop (4 * r B.clock.s.floor)] with R hSlow hOne hFloor
  have hStart : startTime B R ≤ R ^ (2 : ℕ) :=
    (le_abs_self _).trans (by
      simpa only [QG.Canonical.BH.startTime, id_eq, show (1 : ℝ) + 1 = 2 by norm_num,
        Real.rpow_two] using hSlow)
  refine ⟨hStart.trans ((pow_le_pow_right₀ hOne (by decide : (2 : ℕ) ≤ 3)).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_lt_one.trans_le hOne).le _) (by norm_num))), ?_⟩
  intro j hj
  by_contra! h
  have hDyad : r j ≤ r B.clock.s.floor := pow_le_pow_right₀ (by norm_num) h.le
  linarith only [hDyad, hj.1, hFloor]

private abbrev LoadDyad := {j : ℕ // B.clock.s.floor ≤ j}
private abbrev ActiveLoadDyad (R : ℝ) := {j : LoadDyad B // active R (j : ℕ)}

private theorem release_tsum_diff_sq_le {ι : Type} {H : ι → Hilbert}
    (a b c : ∀ j, (H j).E) :
    (∑' j, ENNReal.ofReal (‖a j - c j‖ ^ 2)) ≤
      2 * (∑' j, ENNReal.ofReal (‖a j - b j‖ ^ 2)) +
      2 * (∑' j, ENNReal.ofReal (‖b j - c j‖ ^ 2)) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (a j) (b j) (c j)) 2
  have he : ‖a j - c j‖ ^ 2 ≤ 2 * ‖a j - b j‖ ^ 2 + 2 * ‖b j - c j‖ ^ 2 := by
    nlinarith only [hb, sq_nonneg (‖a j - b j‖ - ‖b j - c j‖)]
  refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- A smooth activation comparison feeds the original recovered-shift
estimate through the canonical translated-orbit residual at load. The
physical assumptions are the activation profiles and that orbit residual. -/
theorem arrival_releaseShiftTag_cubic_eventually_of_activation_profiles
    (I : Inputs B) (cal : QG.Canonical.IncidentCalibration.OnInputs I)
    (A : Occupation B) (i : Bool) (anchor : ℝ → ℝ)
    (hOrbit : ∀ N : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ k : Fin 3,
      IdleLaw.translatedOrbit D A i h (loadTime R) ((R ^ N)⁻¹) 0 (ket k))
    (hProfiles : ∀ (S : Finset (ℕ × ℕ)) (N : ℕ), ∀ᶠ R : ℝ in atTop,
      ∀ h : A.first ≤ R, ∀ k : Fin 3,
        ∃ (g : LoadDyad B → 𝓢(ℝ, x.H.E)) (v : ∀ j : LoadDyad B, (B.clock.H j).E),
          (∀ j : LoadDyad B, (B.clock.join j).left.pull (bandProject B.clock.data j) (v j) = v j) ∧
          (∀ j : LoadDyad B, ¬active R j → v j = 0) ∧
          (∀ j : ActiveLoadDyad B R, anchor R ≤ r j.1 * B.clock.s.h j.1 / 4) ∧
          (∀ j : ActiveLoadDyad B R, LineFibre B.clock j.1 (v j.1)
            (fun q => g j.1 (q - clockSpeed B.clock.s j.1 * (startTime B R - anchor R)))) ∧
          (∑' j, ENNReal.ofReal (((S.sup (schwartzSeminormFamily ℂ ℝ x.H.E)) (g j)) ^ 2)) ≤
            ENNReal.ofReal (Real.sqrt R) ∧
          (∑' j : ActiveLoadDyad B R, ENNReal.ofReal
            (‖releaseRegularActivationRow B A i R h j.1 (ket k) - v j.1‖ ^ 2)) ≤
              ENNReal.ofReal ((R ^ N)⁻¹)) :
    ∀ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ h : A.first ≤ R, ∀ z : Letters.E, ‖z‖ ≤ 1 →
      B.Y.μ (loadTime R) (arrival A i R h z)
          (releaseShiftEvent (releaseRecoveredTail (anchor R) (R ^ 3))) ≤
        ENNReal.ofReal ((R ^ m)⁻¹) := by
  apply arrival_releaseShiftTag_cubic_eventually_of_letter_bounds B I cal A i anchor
  apply arrival_releaseShiftTail_cubic_eventually_of_letter_profiles B A i anchor
  intro S N
  let n := N + 1
  obtain ⟨S₀, hCut⟩ := release_activation_comparison_eventually B A i n
  let T := S ∪ S₀
  filter_upwards [eventually_ge_atTop (4 : ℝ), release_load_date_eventually B,
    hOrbit n, hCut, hProfiles T (n + 1)] with R hLarge hDate hRorb hRcut hRprof
  intro h k
  obtain ⟨g, v, hBand, hInactive, hDelay, hLine, hBudget, hAt⟩ := hRprof h k
  have hS (S' : Finset (ℕ × ℕ)) (hST : S' ⊆ T) :
      (∑' j : LoadDyad B,
        ENNReal.ofReal (((S'.sup (schwartzSeminormFamily ℂ ℝ x.H.E)) (g j)) ^ 2)) ≤
        ENNReal.ofReal (Real.sqrt R) := by
    refine (ENNReal.tsum_le_tsum fun j => ?_).trans hBudget
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (apply_nonneg _ _)
    have hle : S'.sup (schwartzSeminormFamily ℂ ℝ x.H.E) ≤
        T.sup (schwartzSeminormFamily ℂ ℝ x.H.E) := Finset.sup_mono hST
    exact hle (g j)
  refine ⟨g, v, hBand, hInactive, fun j hj => hLine ⟨j, hj⟩, hS S Finset.subset_union_left, ?_⟩
  let t := loadTime R - startTime B R
  let a (j : LoadDyad B) := blockVector B.clock j (arrival A i R h (ket k))
  let b (j : LoadDyad B) := if active R j then
    releaseAdvance B j t (releaseActivationRow B A i R h j (ket k)) else 0
  let w (j : LoadDyad B) := releaseAdvance B j t (v j)
  let ε := ENNReal.ofReal ((R ^ n)⁻¹)
  have hPos : 0 < R := (by norm_num : (0 : ℝ) < 4).trans_le hLarge
  have hOne : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 4).trans hLarge
  have hE₀ : (∑' j : LoadDyad B, ENNReal.ofReal (‖a j - b j‖ ^ 2)) ≤ ε := by
    let err (j : ℕ) := ENNReal.ofReal (‖blockVector B.clock j (arrival A i R h (ket k)) -
      (if active R j then releaseAdvance B j t (releaseActivationRow B A i R h j (ket k)) else 0)‖ ^ 2)
    refine (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun j : LoadDyad B => j.val) Subtype.val_injective err).trans ?_
    refine (release_load_blocks_sq_le_of_translatedOrbit B D A i R h hDate.1 hDate.2 _
      0 k (hRorb h k)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hPow : 1 ≤ R ^ n := one_le_pow₀ hOne
    have hInv : (R ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPow
    rw [pow_two]
    exact mul_le_of_le_one_left (by positivity) hInv
  have hE₁ : (∑' j : LoadDyad B, ENNReal.ofReal (‖b j - w j‖ ^ 2)) ≤ ε := by
    have hCutSub := hRcut h (ket k) (ι := ActiveLoadDyad B R)
      (fun j => j.1) (fun _ => anchor R) (fun j => g j.1) (fun j => v j.1)
      (fun j => j.2) hDelay hLine
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans
        (hS S₀ Finset.subset_union_right)) hAt
    let err (j : LoadDyad B) := ENNReal.ofReal (‖b j - w j‖ ^ 2)
    let activeSet : Set (LoadDyad B) := {j | active R (j : ℕ)}
    have hCutSub' : (∑' j : activeSet, err j.1) ≤ ε := by
      refine le_trans (le_of_eq ?_) hCutSub
      apply tsum_congr
      intro j
      exact congrArg (fun u => ENNReal.ofReal (‖u - w j.1‖ ^ 2))
        (ite_eq_left (show active R (j.1 : ℕ) from j.2))
    rw [tsum_subtype activeSet err] at hCutSub'
    refine le_trans ?_ hCutSub'
    apply ENNReal.tsum_le_tsum
    intro j
    by_cases hj : active R j
    · rw [indicator_of_mem (show j ∈ activeSet from hj)]
    · have hZ : b j = 0 := ite_eq_right hj
      rw [indicator_of_notMem (show j ∉ activeSet from hj)]
      simp [hZ, w, hInactive j hj]
  have hAdd : 2 * (∑' j : LoadDyad B, ENNReal.ofReal (‖a j - b j‖ ^ 2)) +
      2 * (∑' j : LoadDyad B, ENNReal.ofReal (‖b j - w j‖ ^ 2)) ≤ 2 * ε + 2 * ε := by
    gcongr
  refine (release_tsum_diff_sq_le a b w).trans (hAdd.trans ?_)
  have hFactor : (4 : ℝ) * (R ^ n)⁻¹ ≤ (R ^ N)⁻¹ := by
    dsimp only [n]
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [mul_inv_cancel₀ hPos.ne'] using
        mul_le_mul_of_nonneg_right hLarge (inv_nonneg.mpr hPos.le))
      (by positivity)).trans_eq (mul_one _)
  change 2 * ENNReal.ofReal ((R ^ n)⁻¹) + 2 * ENNReal.ofReal ((R ^ n)⁻¹) ≤ _
  rw [← add_mul, show (2 : ℝ≥0∞) + 2 = 4 by norm_num, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hFactor

end QG.Scalar.Records
