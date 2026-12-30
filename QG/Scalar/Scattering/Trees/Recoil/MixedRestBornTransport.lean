import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornFrame
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornScreens
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentz
import QG.Scalar.Scattering.Collision.Occupation.Relabel

/-! Transport the common-plane tensor modes to regular physical directions. -/
noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding
open scoped InnerProductSpace Matrix

set_option maxHeartbeats 2000000
open private spatialRotationLorentz from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private modeScale from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornJet

private def planeCosine (r : ℝ) : ℝ := (1 - r ^ 2) / MixedRestBornJet.diameter r
private def planeSine (r : ℝ) : ℝ := 2 * r / MixedRestBornJet.diameter r

private def planeDirection (r : ℝ) : Space3 :=
  planeSine r • axis 0 + planeCosine r • axis 2

private def planeTransverse (r : ℝ) : Space3 :=
  planeCosine r • axis 0 - planeSine r • axis 2

private theorem planeCircle (r : ℝ) : planeSine r ^ 2 + planeCosine r ^ 2 = 1 := by
  unfold planeSine planeCosine MixedRestBornJet.diameter
  field_simp [show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]
  ring

private theorem axis_inner (i j : Axis) : ⟪axis i, axis j⟫_ℝ = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem born_axis_norm (i : Axis) : ‖axis i‖ = 1 := by
  have h := axis_inner i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (axis i)]

private theorem incomingOrthonormal : Orthonormal ℝ ![axis 0, axis 1, axis 2] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [axis_inner, born_axis_norm]

private theorem outgoingOrthonormal (r : ℝ) :
    Orthonormal ℝ ![planeTransverse r, -axis 1, planeDirection r] := by
  rw [orthonormal_iff_ite]
  intro i j
  have hc := planeCircle r
  have h00 : ⟪planeTransverse r, planeTransverse r⟫_ℝ = 1 := by
    unfold planeTransverse
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, axis_inner]
    norm_num
    nlinarith only [hc]
  have h22 : ⟪planeDirection r, planeDirection r⟫_ℝ = 1 := by
    unfold planeDirection
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, axis_inner]
    norm_num
    nlinarith only [hc]
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact h00
    | exact h22
    | (simp [planeTransverse, planeDirection, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, axis_inner, born_axis_norm] <;> ring)

private def embedded (v : Space3) (i : Index) : ℂ := (at4 (0,v) i : ℂ)

private theorem rotate_embedded (R : VacancyRotation) (v : Space3) (i : Index) :
    (∑ k, lorentzInverseMatrix (spatialRotationLorentz R) k i * embedded v k) =
      embedded (R.val v) i := by
  have hQ (i j : Axis) :
      lorentzInverseMatrix (spatialRotationLorentz R) i.succ j.succ =
        ((R.val.symm (axis j)) i : ℂ) := rfl
  have h0 (i : Axis) : lorentzInverseMatrix (spatialRotationLorentz R) i.succ 0 = 0 := by
    change ((R.val.symm 0) i : ℂ) = 0
    simp
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_succ]
    simp [embedded, at4, h0]
  · rw [Fin.sum_univ_succ]
    simp only [embedded, at4, Fin.cases_zero, Fin.cases_succ, Complex.ofReal_zero, mul_zero, zero_add, hQ,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    calc
      _ = ⟪R.val.symm (axis j), v⟫_ℝ := by
        simp [PiLp.inner_apply, mul_comm]
      _ = ⟪axis j, R.val v⟫_ℝ := by rw [← R.val.inner_map_map, R.val.apply_symm_apply]
      _ = _ := by simp [axis, EuclideanSpace.inner_single_left]

private def outerTensor (a b : Space3) : CTensor := Matrix.of fun i j => embedded a i * embedded b j

private theorem rotate_outer (R : VacancyRotation) (a b : Space3) :
    (lorentzInverseMatrix (spatialRotationLorentz R))ᵀ * outerTensor a b *
      lorentzInverseMatrix (spatialRotationLorentz R) = outerTensor (R.val a) (R.val b) := by
  ext i j
  simp only [outerTensor, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [← rotate_embedded R a i, ← rotate_embedded R b j]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem spin_tensor (p : Bool) (a b : Space3) :
    (mixedRestSpinMode p a b).1 = ((Real.sqrt 2 : ℂ)⁻¹) •
      (if p then outerTensor a a - outerTensor b b else outerTensor a b + outerTensor b a) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    cases p <;>
    simp [mixedRestSpinMode, mixedRestSpinMatrix, spatialPolarization, outerTensor,
      embedded, at4, div_eq_mul_inv, mul_comm]

private theorem rotate_spin (R : VacancyRotation) (p : Bool) (a b : Space3) :
    lorentzMode (spatialRotationLorentz R) (mixedRestSpinMode p a b) =
      mixedRestSpinMode p (R.val a) (R.val b) := by
  apply Prod.ext
  · change _ᵀ * (mixedRestSpinMode p a b).1 * _ = (mixedRestSpinMode p (R.val a) (R.val b)).1
    rw [spin_tensor, spin_tensor, Matrix.mul_smul, Matrix.smul_mul]
    cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, rotate_outer]
  · rfl

private theorem normalizedMode_eq (r : ℝ) (p q : Bool) :
    MixedRestBornJet.normalizedMode r p q =
      ![scalarMode, mixedRestSpinMode p (axis 0) (axis 1), scalarMode,
        mixedRestSpinMode q (planeTransverse r) (-axis 1)] := by
  have hD : MixedRestBornJet.diameter r ≠ 0 := by
    unfold MixedRestBornJet.diameter
    positivity
  let D := MixedRestBornJet.diameter r
  have hD' : D ≠ 0 := hD
  have h₂ : Real.sqrt 2 ≠ 0 := by positivity
  have hx (i : Axis) : (![1 - r^2, 0, -(2 * r)] : Axis → ℝ) i =
      D * (planeTransverse r) i := by
    fin_cases i <;> simp [planeTransverse, planeCosine, planeSine, axis,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← show D = MixedRestBornJet.diameter r from rfl]
    all_goals field_simp [hD']
  have h0 (i : Axis) : (![0,1,0,0] : Index → ℝ) i.succ = axis 0 i := by
    fin_cases i <;> simp [axis]
  have h1 (i : Axis) : (![0,0,1,0] : Index → ℝ) i.succ = axis 1 i := by
    fin_cases i <;> simp [axis]
  have hy (i : Axis) : (![0,0,1,0] : Index → ℝ) i.succ = -(-axis 1 : Space3) i := by
    simp [h1, PiLp.neg_apply]
  funext l
  fin_cases l
  · simp [MixedRestBornJet.normalizedMode, modeScale, MixedRestBornJet.rawMode, jetModeMap, scalarMode]
  · change MixedRestBornJet.normalizedMode r p q 1 = mixedRestSpinMode p (axis 0) (axis 1)
    apply Prod.ext
    · ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      all_goals
        cases p <;>
          norm_num [MixedRestBornJet.normalizedMode, modeScale, MixedRestBornJet.rawMode,
            jetModeMap, mixedRestSpinMode, mixedRestSpinMatrix, spatialPolarization, h0, h1,
            Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_div, div_eq_mul_inv,
            mul_comm]
      all_goals push_cast; ring
    · simp [MixedRestBornJet.normalizedMode, modeScale, MixedRestBornJet.rawMode,
        jetModeMap, mixedRestSpinMode, spatialPolarization]
  · simp [MixedRestBornJet.normalizedMode, modeScale, MixedRestBornJet.rawMode, jetModeMap, scalarMode]
  · change MixedRestBornJet.normalizedMode r p q 3 = mixedRestSpinMode q (planeTransverse r) (-axis 1)
    apply Prod.ext
    · ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      all_goals
        cases q <;>
          norm_num [MixedRestBornJet.normalizedMode, modeScale, MixedRestBornJet.rawMode,
            jetModeMap, mixedRestSpinMode, mixedRestSpinMatrix, spatialPolarization, hx, hy,
            ← show D = MixedRestBornJet.diameter r from rfl,
            Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      all_goals
        push_cast
        field_simp [hD', h₂]
        <;> ring
    · simp [MixedRestBornJet.normalizedMode, modeScale, MixedRestBornJet.rawMode,
        jetModeMap, mixedRestSpinMode, spatialPolarization]

private abbrev BornSlots := MixedRestBornJet.Slots

private def mixedModes (a b : Mode) : BornSlots → Mode := ![scalarMode, a, scalarMode, b]

private theorem mixedModes_update_in (a b m : Mode) :
    Function.update (mixedModes a b) 1 m = mixedModes m b := by
  funext i
  fin_cases i <;> simp [mixedModes, Function.update]

private theorem mixedModes_update_out (a b m : Mode) :
    Function.update (mixedModes a b) 3 m = mixedModes a m := by
  funext i
  fin_cases i <;> simp [mixedModes, Function.update]

private theorem mixedModes_expand (c : Constants) (k : BornSlots → Four)
    (a₁ a₂ b₁ b₂ : Mode) (s₁ s₂ t₁ t₂ : ℝ) :
    tree c k (mixedModes (s₁ • a₁ + s₂ • a₂) (t₁ • b₁ + t₂ • b₂)) =
      (s₁ * t₁) • tree c k (mixedModes a₁ b₁) + (s₁ * t₂) • tree c k (mixedModes a₁ b₂) +
      ((s₂ * t₁) • tree c k (mixedModes a₂ b₁) + (s₂ * t₂) • tree c k (mixedModes a₂ b₂)) := by
  obtain ⟨L, hL⟩ := tree_multilinear c k
  have hin (b : Mode) : L (mixedModes (s₁ • a₁ + s₂ • a₂) b) =
      s₁ • L (mixedModes a₁ b) + s₂ • L (mixedModes a₂ b) := by
    let l := L.toLinearMap (mixedModes 0 b) (1 : BornSlots)
    simpa only [l, MultilinearMap.toLinearMap_apply, mixedModes_update_in] using
      (show l (s₁ • a₁ + s₂ • a₂) = s₁ • l a₁ + s₂ • l a₂ by simp)
  have hout (a : Mode) : L (mixedModes a (t₁ • b₁ + t₂ • b₂)) =
      t₁ • L (mixedModes a b₁) + t₂ • L (mixedModes a b₂) := by
    let l := L.toLinearMap (mixedModes a 0) (3 : BornSlots)
    simpa only [l, MultilinearMap.toLinearMap_apply, mixedModes_update_out] using
      (show l (t₁ • b₁ + t₂ • b₂) = t₁ • l b₁ + t₂ • l b₂ by simp)
  simp only [hL, hin, hout, smul_add, smul_smul]

private def bornSlotsEquiv : BornSlots ≃ PairIndex 2 2 := (@finSumFinEquiv 2 2).symm

private theorem halfMomentum (r : ℝ) (a : BornSlots) :
    (((2 * MixedRestBornJet.diameter r)⁻¹ : ℝ) • MixedRestBornJet.momenta r) a =
      ![(1/2, (1/2 : ℝ) • axis 2), (1/2, (-1/2 : ℝ) • axis 2),
        (-1/2, (-1/2 : ℝ) • planeDirection r), (-1/2, (1/2 : ℝ) • planeDirection r)] a := by
  let D := MixedRestBornJet.diameter r
  have hD : D ≠ 0 := by unfold D MixedRestBornJet.diameter; positivity
  have hscalar : (2 * D)⁻¹ * D = 1/2 := by field_simp
  have hspatial : (2 * D)⁻¹ • ((2 * r) • axis 0 + (1 - r ^ 2) • axis 2) =
      (1/2 : ℝ) • planeDirection r := by
    simp only [planeDirection, planeSine, planeCosine, smul_add, smul_smul]
    change ((2 * D)⁻¹ * (2 * r)) • axis 0 + ((2 * D)⁻¹ * (1 - r ^ 2)) • axis 2 =
      ((1 / 2) * (2 * r / D)) • axis 0 + ((1 / 2) * ((1 - r ^ 2) / D)) • axis 2
    congr 2 <;> field_simp
  let V := (2 * r) • axis 0 + (1 - r ^ 2) • axis 2
  fin_cases a
  · exact Prod.ext hscalar (by change (2 * D)⁻¹ • (D • axis 2) = _; rw [smul_smul, hscalar]; rfl)
  · exact Prod.ext hscalar (by
      change (2 * D)⁻¹ • (-(D • axis 2)) = _
      rw [smul_neg, smul_smul, hscalar, ← neg_smul]
      congr 1
      norm_num)
  · exact Prod.ext (by change (2 * D)⁻¹ * (-D) = _; rw [mul_neg, hscalar]; norm_num) (by
      change (2 * D)⁻¹ • (-V) = _
      rw [smul_neg, hspatial, ← neg_smul]
      congr 1
      norm_num)
  · exact Prod.ext (by change (2 * D)⁻¹ * (-D) = _; rw [mul_neg, hscalar]; norm_num) hspatial

private theorem rotateMomenta (u v : Angle) (r : ℝ) (R : VacancyRotation)
    (hu : R.val (axis 2) = u.val) (hv : R.val (planeDirection r) = v.val) :
    signedLegs (opposite 1 u.val) (opposite 1 v.val) ∘ bornSlotsEquiv =
      fun a => (spatialRotationLorentz R).L ((((2 * MixedRestBornJet.diameter r)⁻¹ : ℝ) •
        MixedRestBornJet.momenta r) a) := by
  have hun : ‖u.val‖ = 1 := by simp
  have hvn : ‖v.val‖ = 1 := by simp
  funext a
  rw [halfMomentum]
  have hR (k : Four) : (spatialRotationLorentz R).L k = (k.1, R.val k.2) := rfl
  fin_cases a
  · change nullVec ((1/2 : ℝ) • u.val) = (spatialRotationLorentz R).L (1/2, (1/2 : ℝ) • axis 2)
    norm_num [nullVec, hR, map_smul, hu, norm_smul, hun]
  · change nullVec ((-1/2 : ℝ) • u.val) = (spatialRotationLorentz R).L (1/2, (-1/2 : ℝ) • axis 2)
    norm_num [nullVec, hR, map_smul, hu, norm_smul, hun]
  · change -nullVec ((1/2 : ℝ) • v.val) =
      (spatialRotationLorentz R).L (-1/2, (-1/2 : ℝ) • planeDirection r)
    norm_num [nullVec, hR, map_smul, hv, norm_smul, hvn, neg_smul]
  · change -nullVec ((-1/2 : ℝ) • v.val) =
      (spatialRotationLorentz R).L (-1/2, (1/2 : ℝ) • planeDirection r)
    norm_num [nullVec, hR, map_smul, hv, norm_smul, hvn, neg_smul]

private theorem rotation_orthonormal (R : VacancyRotation) (a b n : Space3)
    (h : Orthonormal ℝ ![a,b,n]) :
    Orthonormal ℝ ![R.val a, R.val b, R.val n] := by
  have he : ![R.val a, R.val b, R.val n] = R.val ∘ ![a,b,n] := by
    funext i
    fin_cases i <;> rfl
  rw [he, orthonormal_iff_ite]
  intro i j
  simpa only [Function.comp_apply, R.val.inner_map_map] using (orthonormal_iff_ite.mp h i j)

private theorem physicalModes (u v : Angle) (r : ℝ) (R : VacancyRotation)
    (hu : R.val (axis 2) = u.val) (hv : R.val (planeDirection r) = v.val)
    (i j : Hel) :
    let a := R.val (axis 0)
    let b := R.val (axis 1)
    let x := R.val (planeTransverse r)
    let y := R.val (-axis 1)
    (Sum.elim (fun l => basisMode (opposite 1 u.val l) (![sc, .inl j] l))
      (fun l => basisMode (opposite 1 v.val l) (![sc, .inl i] l))) ∘ bornSlotsEquiv =
      mixedModes (mixedRestSpinMatrix true a b j.1 j.2 • mixedRestSpinMode true a b +
        mixedRestSpinMatrix false a b j.1 j.2 • mixedRestSpinMode false a b)
      (mixedRestSpinMatrix true x y i.1 i.2 • mixedRestSpinMode true x y +
        mixedRestSpinMatrix false x y i.1 i.2 • mixedRestSpinMode false x y) := by
  dsimp only
  have hU := rotation_orthonormal R _ _ _ incomingOrthonormal
  have hV := rotation_orthonormal R _ _ _ (outgoingOrthonormal r)
  rw [hu] at hU
  rw [hv] at hV
  funext l
  fin_cases l
  · rfl
  · exact mixedRestBorn_screen_decompose _ _ _ hU (-1/2) (by norm_num) j.1 j.2
  · rfl
  · exact mixedRestBorn_screen_decompose _ _ _ hV (-1/2) (by norm_num) i.1 i.2

/-- Transfer a common-plane coefficient identity to the Cartesian spin sum
on every noncollinear pair of physical rest directions. -/
theorem mixedRestBorn_spin_sum_of_plane (c : Constants) (u v : Angle)
    (hlo : -1 < ⟪u.val, v.val⟫_ℝ) (hhi : ⟪u.val, v.val⟫_ℝ < 1)
    (hplane : ∀ (r : ℝ), 0 < r → ∀ p q : Bool,
      tree c ((2 * MixedRestBornJet.diameter r)⁻¹ • MixedRestBornJet.momenta r)
        (MixedRestBornJet.normalizedMode r p q) =
      ((c.vertex ^ 2 * MixedRestBornJet.sign p q / (4 * r ^ 2) : ℝ) : ℂ)) :
    (∑ i, ∑ j, ‖(1 - ⟪v.val, u.val⟫_ℝ) • mixedRestBornKernel c v u i j‖ ^ 2) =
      128 * Real.pi ^ 2 * (1 + ⟪u.val, v.val⟫_ℝ) ^ 2 := by
  obtain ⟨r, F, hr, hu, hv⟩ := mixedRestBorn_exists_common_plane u v hlo hhi
  change F.rotation.val (planeDirection r) = v.val at hv
  let R := F.rotation
  let A := spatialRotationLorentz R
  let a := R.val (axis 0)
  let b := R.val (axis 1)
  let x := R.val (planeTransverse r)
  let y := R.val (-axis 1)
  have hU := rotation_orthonormal R _ _ _ incomingOrthonormal
  have hV := rotation_orthonormal R _ _ _ (outgoingOrthonormal r)
  obtain ⟨ha, hb, _⟩ := mixedRestBorn_spin_orthonormal _ _ _ hU
  obtain ⟨hx, hy, hxy⟩ := mixedRestBorn_spin_orthonormal _ _ _ hV
  have hba : (∑ i : Hel, mixedRestSpinMatrix true a b i.1 i.2 *
      mixedRestSpinMatrix false a b i.1 i.2) = 0 :=
    (mixedRestBorn_spin_orthonormal _ _ _ hU).2.2
  let k := fun l => A.L ((((2 * MixedRestBornJet.diameter r)⁻¹ : ℝ) • MixedRestBornJet.momenta r) l)
  have hspin (p q : Bool) : tree c k
      (mixedModes (mixedRestSpinMode p a b) (mixedRestSpinMode q x y)) =
        ((c.vertex ^ 2 * MixedRestBornJet.sign p q / (4 * r ^ 2) : ℝ) : ℂ) := by
    have hm : (fun l => lorentzMode A (MixedRestBornJet.normalizedMode r p q l)) =
        mixedModes (mixedRestSpinMode p a b) (mixedRestSpinMode q x y) := by
      rw [normalizedMode_eq]
      funext l
      fin_cases l
      · simp [mixedModes, lorentzMode, scalarMode]
      · exact rotate_spin R p _ _
      · simp [mixedModes, lorentzMode, scalarMode]
      · exact rotate_spin R q _ _
    simpa only [k, hm] using (tree_lorentz A c _ (MixedRestBornJet.normalizedMode r p q)).trans
      (hplane r hr p q)
  have hcos : ⟪u.val, v.val⟫_ℝ = planeCosine r := by
    rw [← hu, ← hv, F.rotation.val.inner_map_map]
    simp [planeDirection, inner_add_right, real_inner_smul_right, axis_inner, born_axis_norm]
  refine mixedRestBorn_spin_sum_of_crossed_entry c v u hhi
    (fun i => mixedRestSpinMatrix true x y i.1 i.2) (fun i => mixedRestSpinMatrix false x y i.1 i.2)
    (fun j => mixedRestSpinMatrix true a b j.1 j.2) (fun j => mixedRestSpinMatrix false a b j.1 j.2)
    hx hy ha hb hba ?_
  intro i j
  unfold treeEntry
  rw [tree_relabel bornSlotsEquiv, rotateMomenta u v r R hu hv, physicalModes u v r R hu hv,
    mixedModes_expand, hspin, hspin, hspin, hspin]
  simp only [MixedRestBornJet.sign, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
    Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  have hratio := MixedRestBornJet.coefficient_angular_factor hr
  change (1 + planeCosine r) / (1 - planeCosine r) = (r ^ 2)⁻¹ at hratio
  rw [hcos, hratio]
  congr 1
  ring

end QG.Scalar.Scattering
