import QG.Scalar.BlackHoles.Microscopic.Partners.VisitVacuumMixer
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Polynomial.Roots

/-! An observing mixer can be selected in any open set of finite
right mixers. The interpolation is unitary and its only singularities
and exceptional reads are zeros of finite polynomials. -/

noncomputable section

open Function Filter Set Polynomial Matrix
open scoped Classical Topology ComplexConjugate Polynomial

namespace QG.Scalar.Microscopic

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private theorem visitObservation_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (V : Mat n R) (a : Fin n) :
    f.mapMatrix (visitObservation V a) = visitObservation (f.mapMatrix V) a := by
  ext i j
  change f ((V ^ i.val) a j) = ((f.mapMatrix V) ^ i.val) a j
  rw [← map_pow]
  rfl

private theorem unitary_smul {n : ℕ} {U : Mat n ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) : z • U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have he : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hz' : star z * z = 1 := by rw [Complex.star_def, Complex.conj_mul', hz]; norm_num
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hz', one_smul, he]

private theorem cis_injOn_short : InjOn QG.ScalarModel.cis (Ioo (0 : ℝ) 1) := by
  intro x hx y hy h
  have him (u : ℝ) : (Complex.I * (u : ℂ)).im = u := by simp [Complex.mul_im]
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x := Complex.I * (x : ℂ)) (y := Complex.I * (y : ℂ))
    (by rw [him]; linarith [hx.1, Real.pi_gt_three])
    (by rw [him]; linarith [hx.2, Real.pi_gt_three])
    (by rw [him]; linarith [hy.1, Real.pi_gt_three])
    (by rw [him]; linarith [hy.2, Real.pi_gt_three]) h
  simpa only [him] using congrArg Complex.im he

private theorem exists_unit_phase_regular {n : ℕ} (W : Mat n ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ((z • W) + 1).det ≠ 0 := by
  let P : Mat n (ℂ[X]) := (X : ℂ[X]) • (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix W + 1
  let p := P.det
  have he (z : ℂ) : p.eval z = (z • W + 1).det := by
    change (evalRingHom z) P.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;>
      simp [P, Matrix.add_apply, Matrix.smul_apply, hij, mul_comm z]
  have hp : p ≠ 0 := by
    intro hz
    have h := he 0
    simp [hz] at h
  have hi : (QG.ScalarModel.cis '' Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image cis_injOn_short
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := hi.exists_notMem_finite (Polynomial.finite_setOfPred_isRoot hp)
  exact ⟨QG.ScalarModel.cis t, QG.Scalar.Barriers.norm_cis t, by
    rw [← he]; exact hz⟩

private def mixerA {n : ℕ} {R : Type*} [CommRing R] (W : Mat n R) (t : R) : Mat n R :=
  (1 + t) • W + (1 - t) • 1

private def mixerB {n : ℕ} {R : Type*} [CommRing R] (W : Mat n R) (t : R) : Mat n R :=
  (1 - t) • W + (1 + t) • 1

private theorem mixerA_gram {n : ℕ} {W : Mat n ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (t : ℝ) : (mixerA W (t : ℂ))ᴴ * mixerA W (t : ℂ) =
      (mixerB W (t : ℂ))ᴴ * mixerB W (t : ℂ) := by
  have he : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  simp only [mixerA, mixerB, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    star_add, star_sub, star_one, Complex.star_def, Complex.conj_ofReal, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, mul_one, one_mul]
  module

private theorem visitMixerCayley_unitary {n : ℕ} {W : Mat n ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) {t : ℝ}
    (hb : (mixerB W (t : ℂ)).det ≠ 0) :
    mixerA W (t : ℂ) * (mixerB W (t : ℂ))⁻¹ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mixerA W (t : ℂ))ᴴ, mixerA_gram hW, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), mul_one,
    ← conjTranspose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), conjTranspose_one]

private theorem finiteRoots_eventually_away_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p.eval (t : ℂ) ≠ 0 := by
  let R := {t : ℝ | p.IsRoot (t : ℂ)}
  have hf : R.Finite := (Polynomial.finite_setOfPred_isRoot hp).preimage
    Complex.ofReal_injective.injOn
  have hcl : IsClosed (R \ {0}) := (hf.sdiff (t := {0})).isClosed
  have hm : (R \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := hcl.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hm, self_mem_nhdsWithin] with t ht hpos
  exact fun hh => ht ⟨hh, (ne_of_gt hpos : t ≠ 0)⟩

private theorem complex_smul_visit_square {n : ℕ} (c : ℂ) (V : Mat n ℂ) :
    (c • V) * (c • V)ᵀ = (c * c) • (V * Vᵀ) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The polynomial observability certificate is dense in the space
of unitary matrices. The topology is the finite matrix entry topology. -/
theorem visitObservation_dense {n : ℕ} (a : Fin n) {U : Mat n ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U ∈ closure {V : Mat n ℂ | V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (visitObservation (V * Vᵀ) a).det ≠ 0} := by
  obtain ⟨V, hV, hv⟩ := exists_observation_det a
  obtain ⟨z, hz, hzW⟩ := exists_unit_phase_regular (V * Uᴴ)
  have hzn : z ≠ 0 := by intro he; simp [he] at hz
  let W := z • (V * Uᴴ)
  have hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ := unitary_smul
    (mul_mem hV (by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU)) hz
  have hUs : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hWU : W * U = z • V := by
    rw [show W = z • (V * Uᴴ) from rfl, Matrix.smul_mul, Matrix.mul_assoc, hUs, mul_one]
  let polyConst : ℂ →+* ℂ[X] := Polynomial.C
  let mixerNumerator := mixerA (polyConst.mapMatrix W) X *
    (mixerB (polyConst.mapMatrix W) X).adjugate * polyConst.mapMatrix U
  let p := (visitObservation (mixerNumerator * mixerNumeratorᵀ) a).det
  let A (t : ℂ) := mixerA W t
  let B (t : ℂ) := mixerB W t
  let N (t : ℂ) := A t * (B t).adjugate * U
  let M (t : ℂ) := (B t).det⁻¹ • N t
  have hN (t : ℂ) : (evalRingHom t).mapMatrix mixerNumerator = N t := by
    have hmapA : (evalRingHom t).mapMatrix (mixerA (polyConst.mapMatrix W) X) = A t := by
      ext i j
      by_cases hij : i = j <;>
        simp [mixerA, A, polyConst, Matrix.add_apply, Matrix.smul_apply, hij]
    have hmapB : (evalRingHom t).mapMatrix (mixerB (polyConst.mapMatrix W) X) = B t := by
      ext i j
      by_cases hij : i = j <;>
        simp [mixerB, B, polyConst, Matrix.add_apply, Matrix.smul_apply, hij]
    have hmapU : (evalRingHom t).mapMatrix (polyConst.mapMatrix U) = U := by
      ext i j
      simp [polyConst]
    change (evalRingHom t).mapMatrix (_ * _ * _) = _
    rw [map_mul, map_mul, RingHom.map_adjugate, hmapA, hmapB, hmapU]
  have hpEval (t : ℂ) : p.eval t = (visitObservation (N t * (N t)ᵀ) a).det := by
    change (evalRingHom t) (visitObservation (mixerNumerator * mixerNumeratorᵀ) a).det = _
    rw [RingHom.map_det, visitObservation_map, map_mul]
    have htranspose : (evalRingHom t).mapMatrix mixerNumeratorᵀ = ((evalRingHom t).mapMatrix mixerNumerator)ᵀ := rfl
    rw [htranspose, hN]
  have hM (t : ℂ) : M t = (A t * (B t)⁻¹) * U := by
    simp only [M, N, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
  have hB₀ : (B 0).det ≠ 0 := by simpa [B, mixerB, W] using hzW
  have hB₁ : (B 1).det ≠ 0 := by
    simp [B, mixerB, show (1 : ℂ) + 1 = 2 by norm_num]
  have hM₀ : M 0 = U := by
    rw [hM, show A 0 = B 0 by simp [A, B, mixerA, mixerB],
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB₀), one_mul]
  have hM₁ : M 1 = z • V := by
    have hAB : A 1 = W * B 1 := by simp [A, B, mixerA, mixerB]
    rw [hM, hAB, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB₁), hWU]
  have hp : p ≠ 0 := by
    intro hp0
    have hn : (visitObservation (N 1 * (N 1)ᵀ) a).det = 0 := by simpa [hp0] using (hpEval 1).symm
    have hzv : (visitObservation ((M 1) * (M 1)ᵀ) a).det ≠ 0 := by
      rw [hM₁, complex_smul_visit_square]
      exact visitObservation_smul_det_ne_zero (mul_ne_zero hzn hzn) hv
    apply hzv
    rw [show N 1 = (B 1).det • M 1 by simp [M, smul_smul, hB₁], complex_smul_visit_square] at hn
    by_contra h0
    exact (visitObservation_smul_det_ne_zero (mul_ne_zero hB₁ hB₁) h0) hn
  have hAc : Continuous A := by
    exact ((continuous_const.add continuous_id).smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hBc : Continuous B := by
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      ((continuous_const.add continuous_id).smul continuous_const)
  have hNc : Continuous N := (hAc.matrix_mul hBc.matrix_adjugate).matrix_mul continuous_const
  have hMc : ContinuousAt M 0 :=
    (hBc.matrix_det.continuousAt.inv₀ hB₀).smul hNc.continuousAt
  have hlim : Tendsto (fun t : ℝ => M (t : ℂ)) (𝓝[>] 0) (𝓝 U) := by
    rw [← hM₀]
    have hAt : ContinuousAt M ((0 : ℝ) : ℂ) := by simpa using hMc
    exact (hAt.comp (x := (0 : ℝ)) (f := Complex.ofReal)
      Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hbNear : ∀ᶠ t : ℝ in 𝓝[>] 0, (B (t : ℂ)).det ≠ 0 := by
    have hC : Continuous (fun t : ℝ => (B (t : ℂ)).det) :=
      hBc.matrix_det.comp Complex.continuous_ofReal
    exact mem_nhdsWithin_of_mem_nhds (hC.continuousAt.eventually_ne (by simpa using hB₀))
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, M (t : ℂ) ∈
      {U : Mat n ℂ | U ∈ unitaryGroup (Fin n) ℂ ∧ (visitObservation (U * Uᵀ) a).det ≠ 0} := by
    filter_upwards [hbNear, finiteRoots_eventually_away_zero hp] with t ht hp'
    refine ⟨?_, ?_⟩
    · rw [hM]
      exact mul_mem (visitMixerCayley_unitary hW ht) hU
    · have hn := hp'
      rw [hpEval] at hn
      rw [show M (t : ℂ) = (B (t : ℂ)).det⁻¹ • N (t : ℂ) from rfl, complex_smul_visit_square]
      exact visitObservation_smul_det_ne_zero
        (mul_ne_zero (inv_ne_zero ht) (inv_ne_zero ht)) hn
  exact mem_closure_of_tendsto hlim hnear

/-- The same certificate is dense in the unitary group with its
subspace topology. -/
theorem visitObservation_dense_unitary {n : ℕ} (a : Fin n) :
    Dense {U : unitaryGroup (Fin n) ℂ | (visitObservation (U.val * U.valᵀ) a).det ≠ 0} := by
  intro U
  rw [closure_subtype]
  apply closure_mono _ (visitObservation_dense a U.property)
  intro V hV
  exact ⟨⟨V, hV.1⟩, hV.2, rfl⟩

/-- Choose one observing right mixer at every tested level while
retaining a nonempty open set of joint test inequalities. -/
theorem visitObservation_choose_open {Level : Type*} (n : Level → ℕ) (a : ∀ l, Fin (n l))
    (G : Set (∀ l, unitaryGroup (Fin (n l)) ℂ)) (hG : IsOpen G) (hne : G.Nonempty) :
    ∃ U ∈ G, ∀ l, observesEigenvectors ((U l).val * (U l).valᵀ) (a l) := by
  let s (l : Level) : Set (unitaryGroup (Fin (n l)) ℂ) :=
    {U | (visitObservation (U.val * U.valᵀ) (a l)).det ≠ 0}
  have hd : Dense (Set.pi Set.univ s) :=
    dense_pi Set.univ (fun l _ => visitObservation_dense_unitary (a l))
  obtain ⟨U, hUG, hU⟩ := hd.inter_open_nonempty G hG hne
  exact ⟨U, hUG, fun l => observesEigenvectors_of_det (hU l (mem_univ l))⟩

end QG.Scalar.Microscopic
