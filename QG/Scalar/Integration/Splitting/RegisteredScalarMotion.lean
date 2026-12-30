import QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Motion covariance for the active scalar one-to-three transfer. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Integration.RegisteredScalarMotion

open ScalarModel ScalarModel.BH QG.Scalar.Binding Boson Boson.Removal Fields Scattering
open ScalarConversion (MomentumL2 ThreeScalarL2 scalarSpin modeScalar modeScalar_read shellOne
  stageModeTransfer stageBand stageDyad stageDyad_read stageLabels stageWeight stageTransfer
  lowBand wave wave_formula wave_rotation)
open RegisteredSpeciesMotion (ModeRead TransferMotion)
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private spinWeight_scalar spinWeight_scalar_iff from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
open private total_quasiPreserving from QG.Scalar.Fields.Occupation.ScalarConversion

set_option autoImplicit false

private theorem incident_read (u : Lp ℂ 2 (dm 1)) :
    ∀ᵐ p : Space3 ∂volume,
      shellOne (modeScalar 1 u) p = u ((fun _ => p), scalarSpin 1) := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  let he := volume_preserving_funUnique (Fin 1) Space3
  have h : ∀ᵐ p ∂volume, shellOne (modeScalar 1 u) p = modeScalar 1 u (e.symm p) :=
    Lp.coeFn_compMeasurePreserving (modeScalar 1 u) (he.symm e)
  filter_upwards [h, (he.symm e).quasiMeasurePreserving.ae (modeScalar_read 1 u)] with p hp hs
  exact hp.trans hs

private theorem modeScalar_adjoint_read (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Shell n))) :
    ∀ᵐ k : Shell n ∂volume, ∀ i : Spins n,
      (modeScalar n).adjoint f (k, i) = if i = scalarSpin n then f k else 0 := by
  let S : Set (Modes n) := Prod.snd ⁻¹' {scalarSpin n}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton _)
  have hmem : MemLp (S.indicator fun z => f z.1) 2 (dm n) :=
    ((Lp.memLp f).comp_fst (count : Measure (Spins n))).indicator hS.nullMeasurableSet
  let g := hmem.toLp _
  have hg : ∀ᵐ k : Shell n ∂volume, ∀ i : Spins n,
      g (k, i) = if i = scalarSpin n then f k else 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hmem.coeFn_toLp] with k hk
    intro i
    rw [ae_count_iff.mp hk i]
    by_cases hi : i = scalarSpin n <;> simp [S, hi]
  have he : (modeScalar n).adjoint f = g := by
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
    have hInt := L2.integrable_inner (𝕜 := ℂ) u g
    change Integrable (fun z : Modes n => ⟪u z, g z⟫_ℂ)
      ((volume : Measure (Shell n)).prod (count : Measure (Spins n))) at hInt
    change (∫ k : Shell n, ⟪modeScalar n u k, f k⟫_ℂ) =
      ∫ z : Modes n, ⟪u z, g z⟫_ℂ ∂
        ((volume : Measure (Shell n)).prod (count : Measure (Spins n)))
    rw [integral_prod _ hInt]
    simp only [integral_count]
    apply integral_congr_ae
    filter_upwards [hg, modeScalar_read n u] with k hk hu
    rw [hu, Finset.sum_eq_single (scalarSpin n)]
    · rw [hk, ite_eq_left rfl]
    · intro i _ hi
      rw [hk, ite_eq_right hi, inner_zero_right]
    · simp
  rw [he]
  exact hg

/-- The action on the all-scalar spin uses only the parity and the spatial total. -/
private def scalarFactor (M : RadialMotion) (c : Constants) (n : ℕ) (p : Space3) : ℂ :=
  match M with
  | .sign => (-1 : ℂ) ^ n
  | .spatial y => character c.hbar (0, y) (0, c.hbar • p)
  | _ => 1

private theorem scalarFactor_three_one (M : RadialMotion) (c : Constants) (p : Space3) :
    scalarFactor M c 3 p = scalarFactor M c 1 p := by
  cases M <;> norm_num [scalarFactor]

private theorem scalarFactor_weight (M : RadialMotion) (c : Constants) {n : ℕ}
    (k : Shell n) :
    spinMatrix M c (c.hbar • k) (scalarSpin n) (scalarSpin n) =
      scalarFactor M c n (∑ i, k i) := by
  cases M with
  | sign => simp [spinMatrix, scalarFactor, RowSign.weight, scalarSpin]
  | mate => simp [spinMatrix, scalarFactor]
  | spatial y =>
    simp [spinMatrix, scalarFactor, character, ScalarModel.total, Prod.snd_sum, nullVec, Finset.smul_sum]
  | rotate A hA =>
    change BindingSourceRotation.spinWeight (vacancyLorentzRotation A hA).val
      (fun _ => sc) (fun _ => sc) = 1
    rw [spinWeight_scalar, ite_eq_left rfl]

private theorem scalar_spin_row (M : RadialMotion) (c : Constants) {n : ℕ}
    (k : Shell n) (i : Spins n) :
    spinMatrix M c (c.hbar • k) (scalarSpin n) i =
      if i = scalarSpin n then scalarFactor M c n (∑ j, k j) else 0 := by
  by_cases hi : i = scalarSpin n
  · simpa [hi] using scalarFactor_weight M c k
  · rw [ite_eq_right hi]
    cases M with
    | sign => simp [spinMatrix, Ne.symm hi]
    | mate => simp [spinMatrix, Ne.symm hi]
    | spatial y => simp [spinMatrix, Ne.symm hi]
    | rotate A hA =>
      change BindingSourceRotation.spinWeight (vacancyLorentzRotation A hA).val
        (fun _ => sc) i = 0
      rw [spinWeight_scalar]
      exact ite_eq_right hi

private theorem scalar_spin_column (M : RadialMotion) (c : Constants) {n : ℕ}
    (k : Shell n) (i : Spins n) :
    spinMatrix M c (c.hbar • k) i (scalarSpin n) =
      if i = scalarSpin n then scalarFactor M c n (∑ j, k j) else 0 := by
  by_cases hi : i = scalarSpin n
  · simpa [hi] using scalarFactor_weight M c k
  · rw [ite_eq_right hi]
    cases M with
    | sign => simp [spinMatrix, hi]
    | mate => simp [spinMatrix, hi]
    | spatial y => simp [spinMatrix, hi]
    | rotate A hA =>
      change BindingSourceRotation.spinWeight (vacancyLorentzRotation A hA).val i (scalarSpin n) = 0
      by_contra h
      apply hi
      funext j
      exact (spinWeight_scalar_iff _ h j).mpr rfl

private theorem incident_motion (M : RadialMotion) (c : Constants)
    {u u' : Lp ℂ 2 (dm 1)} (hu : ModeRead M c u u') :
    ∀ᵐ p : Space3 ∂volume,
      shellOne (modeScalar 1 u') (M.rotation p) =
        scalarFactor M c 1 p * M.scalar (shellOne (modeScalar 1 u) p) := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  let he := volume_preserving_funUnique (Fin 1) Space3
  have hrot : MeasurePreserving M.rotation (volume : Measure Space3) volume :=
    M.rotation.measurePreserving
  filter_upwards [incident_read u, hrot.quasiMeasurePreserving.ae (incident_read u'),
    (he.symm e).quasiMeasurePreserving.ae hu] with p hp hp' hm
  rw [hp', hp]
  have h := hm (scalarSpin 1)
  change u' ((fun _ => M.rotation p), scalarSpin 1) =
    ∑ b, spinMatrix M c (c.hbar • (fun _ : Fin 1 => p)) (scalarSpin 1) b *
      M.scalar (u ((fun _ => p), b)) at h
  rw [h]
  simp [scalar_spin_row, ite_mul]

private theorem stageBand_rotation (M : RadialMotion) (c : Constants) (a B : ℝ) (j : ℕ)
    (p : Space3) :
    M.rotation p ∈ stageBand c a B j ↔ p ∈ stageBand c a B j := by
  simp [stageBand, lowBand, frequency, M.rotation.norm_map]

private theorem stageDyad_motion (M : RadialMotion) (c : Constants) {a : ℝ}
    (ha : 0 < a) (B : ℝ) (j : ℕ) {η η' : MomentumL2}
    (hη : ∀ᵐ p : Space3 ∂volume, η' (M.rotation p) = scalarFactor M c 1 p * M.scalar (η p)) :
    ∀ᵐ k : Shell 3 ∂volume,
      stageDyad c ha B j η' (M.shell 3 k) =
        scalarFactor M c 1 (ScalarConversion.total k) * M.scalar (stageDyad c ha B j η k) := by
  filter_upwards [stageDyad_read c ha B j η,
    (M.shell_preserving 3).quasiMeasurePreserving.ae (stageDyad_read c ha B j η'),
    total_quasiPreserving.ae hη] with k hk hk' h
  rw [hk, hk']
  change wave a j ((stageBand c a B j).indicator η') (M.rotation ∘ k) = _
  rw [wave_rotation, wave_formula, wave_formula]
  change (stageBand c a B j).indicator η' (M.rotation (ScalarConversion.total k)) * _ = _
  by_cases hp : ScalarConversion.total k ∈ stageBand c a B j
  · rw [indicator_of_mem ((stageBand_rotation M c a B j _).mpr hp), indicator_of_mem hp,
      h, map_mul, M.scalar_real, mul_assoc]
  · have hn : M.rotation (ScalarConversion.total k) ∉ stageBand c a B j :=
      fun he => hp ((stageBand_rotation M c a B j _).mp he)
    simp only [indicator_of_notMem hn, indicator_of_notMem hp, zero_mul, map_zero, mul_zero]

private theorem stageTransfer_read (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ)
    (η : MomentumL2) :
    ∀ᵐ k : Shell 3 ∂volume, stageTransfer c ha B η k =
      ∑ j ∈ stageLabels B, (stageWeight B j : ℂ) * stageDyad c ha B j η k := by
  simp only [stageTransfer, _root_.sum_apply, _root_.smul_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [(Finset.eventually_all (stageLabels B)).mpr fun j _ =>
    Lp.coeFn_smul (stageWeight B j) (stageDyad c ha B j η)] with k hk
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => (hk j hj).trans (by simp [Algebra.smul_def])

private theorem stageTransfer_motion (M : RadialMotion) (c : Constants) {a : ℝ}
    (ha : 0 < a) (B : ℝ) {η η' : MomentumL2}
    (hη : ∀ᵐ p : Space3 ∂volume, η' (M.rotation p) = scalarFactor M c 1 p * M.scalar (η p)) :
    ∀ᵐ k : Shell 3 ∂volume,
      stageTransfer c ha B η' (M.shell 3 k) =
        scalarFactor M c 3 (ScalarConversion.total k) * M.scalar (stageTransfer c ha B η k) := by
  filter_upwards [stageTransfer_read c ha B η,
    (M.shell_preserving 3).quasiMeasurePreserving.ae (stageTransfer_read c ha B η'),
    (Finset.eventually_all (stageLabels B)).mpr (fun j _ => stageDyad_motion M c ha B j hη)]
    with k hk hk' h
  rw [hk, hk', scalarFactor_three_one, _root_.map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j hj, map_mul, M.scalar_real]
  ring

/-- The staged active scalar conversion obeys the labelled covariance law for
every radial motion. -/
theorem stageModeTransfer_motion (M : RadialMotion) (c : Constants) {a : ℝ}
    (ha : 0 < a) (B : ℝ) : TransferMotion M c (stageModeTransfer c ha B) := by
  intro u u' hu
  let f := stageTransfer c ha B (shellOne (modeScalar 1 u))
  let f' := stageTransfer c ha B (shellOne (modeScalar 1 u'))
  change ModeRead M c ((modeScalar 3).adjoint f) ((modeScalar 3).adjoint f')
  filter_upwards [modeScalar_adjoint_read 3 f,
    (M.shell_preserving 3).quasiMeasurePreserving.ae (modeScalar_adjoint_read 3 f'),
    stageTransfer_motion M c ha B (incident_motion M c hu)] with k hk hk' h
  intro i
  change f' (M.shell 3 k) = scalarFactor M c 3 (ScalarConversion.total k) * M.scalar (f k) at h
  rw [hk' i, h]
  simp only [hk, apply_ite M.scalar, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, scalar_spin_column, ScalarConversion.total]
  split <;> simp_all


end QG.Scalar.Integration.RegisteredScalarMotion
