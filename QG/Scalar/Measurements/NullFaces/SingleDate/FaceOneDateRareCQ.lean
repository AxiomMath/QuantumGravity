import QG.ScalarModel.Communication
import QG.Scalar.BlackHoles.Records.Memory.Spectral
import QG.Scalar.BlackHoles.Records.Memory.Subadditive
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness

/-! A direct lower witness for canonical relative information. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace ENNReal ComplexOrder ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Recognition QG.Scalar.Records

private theorem padded_vec_in {H : Hilbert} {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H.E)
    (p : Fin d → ℝ) {i : ℕ} (hi : i < d) :
    paddedBasisVec b p i = (Real.sqrt (p ⟨i, hi⟩) : ℂ) • b ⟨i, hi⟩ := by
  rw [paddedBasisVec, dite_eq_left hi]
  rfl

private theorem padded_wt_in {H : Hilbert} {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H.E)
    (p : Fin d → ℝ) (hp : ∀ j, 0 ≤ p j) (ρ : State H)
    (hr : ρ.vec = paddedBasisVec b p) {i : ℕ} (hi : i < d) :
    wt ρ i = p ⟨i, hi⟩ := by
  rw [wt, hr, padded_vec_in b p hi, normScaled, b.norm_eq_one, one_pow, mul_one, Real.sq_sqrt (hp _)]

private theorem padded_crossWeight {H : Hilbert} {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H.E)
    (p r : Fin d → ℝ) (hp : ∀ j, 0 ≤ p j) (hr : ∀ j, 0 ≤ r j)
    (hsupp : ∀ j, 0 < p j → 0 < r j) (ρ σ : State H)
    (hρ : ρ.vec = paddedBasisVec b p) (hσ : σ.vec = paddedBasisVec b r) (i j : ℕ) :
    crossWeight ρ σ i j = if i = j then wt ρ i else 0 := by
  by_cases hi : i < d
  · by_cases hj : j < d
    · by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl, crossWeight, padded_wt_in b r hr σ hσ hi, padded_wt_in b p hp ρ hρ hi,
          hρ, hσ, padded_vec_in b p hi, padded_vec_in b r hi]
        let k : Fin d := ⟨i, hi⟩
        change ‖⟪(Real.sqrt (p k) : ℂ) • b k, (Real.sqrt (r k) : ℂ) • b k⟫_ℂ‖^2 / r k = p k
        have hnorm : ‖⟪(Real.sqrt (p k) : ℂ) • b k, (Real.sqrt (r k) : ℂ) • b k⟫_ℂ‖^2 =
            p k * r k := by
          simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, b.inner_eq_one,
            mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt (hp k), Real.sq_sqrt (hr k)]
          exact mul_comm _ _
        rw [hnorm]
        rcases (hp k).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_div_cancel_right₀ _ (hsupp k hpos).ne'
      · have hk : (⟨i, hi⟩ : Fin d) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
        simp only [crossWeight, hρ, hσ, padded_vec_in b p hi, padded_vec_in b r hj,
          inner_smul_left, inner_smul_right, b.inner_eq_zero hk, mul_zero, norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, ite_eq_right hij]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [crossWeight, hσ, paddedBasisVec, hj, hne]
  · simp [crossWeight, wt, hρ, paddedBasisVec, hi]

/-- If the comparison weight is the square of every positive input weight,
the selected diagonal pair contributes exactly the input Shannon entropy. -/
theorem relative_ge_entropy_of_matched_basis {H : Hilbert} {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ H.E) (p r : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) (hp₁ : ∑ i, p i = 1) (hr₁ : ∑ i, r i = 1)
    (hmatch : ∀ i, 0 < p i → r i = (p i)^2) (ρ σ : State H)
    (hρ : ∀ B : Op H, ρ.read B = ∑ i, (p i : ℂ) * ⟪b i, B (b i)⟫_ℂ)
    (hσ : ∀ B : Op H, σ.read B = ∑ i, (r i : ℂ) * ⟪b i, B (b i)⟫_ℂ) :
    ENNReal.ofReal (shannon p) ≤ relative ρ σ := by
  obtain ⟨ρ', hρ', hdρ, _⟩ := diagonalizes_of_basis ρ b p hp hp₁ hρ
  obtain ⟨σ', hσ', hdσ, _⟩ := diagonalizes_of_basis σ b r hr hr₁ hσ
  have hsupp (i : Fin d) (hi : 0 < p i) : 0 < r i := by
    rw [hmatch i hi]
    exact pow_pos hi 2
  have hcross := padded_crossWeight b p r hp hr hsupp ρ' σ' hρ' hσ'
  have hcont : contained ρ' σ' := by
    intro i
    simp only [hcross]
    rw [tsum_eq_single i]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  let weight (i : ℕ) := if h : i < d then entropyWeight (p ⟨i,h⟩) else 0
  let term (z : ℕ × ℕ) := crossWeight ρ' σ' z.1 z.2 *
    (Real.log (wt ρ' z.1) - Real.log (wt σ' z.2))
  have hweight (i : Fin d) : 0 ≤ entropyWeight (p i) := by
    have hpi : p i ≤ 1 := hp₁ ▸ Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp i)) (Real.log_nonpos (hp i) hpi)
  have hterm (i j : ℕ) : term (i,j) = if i = j then weight i else 0 := by
    by_cases hij : i = j
    · subst j
      change crossWeight ρ' σ' i i * _ = _
      rw [hcross, ite_eq_left rfl, ite_eq_left rfl]
      by_cases hi : i < d
      · rw [padded_wt_in b p hp ρ' hρ' hi, padded_wt_in b r hr σ' hσ' hi]
        simp only [weight, dite_eq_left hi]
        rcases (hp ⟨i,hi⟩).eq_or_lt with hz | hpos
        · simp [← hz, entropyWeight]
        · rw [hmatch _ hpos, Real.log_pow]
          unfold entropyWeight
          norm_num
          ring
      · simp [weight, hi, wt, hρ', paddedBasisVec]
    · simp [term, hcross, hij]
  have hnonneg (z : ℕ × ℕ) : 0 ≤ term z := by
    rcases z with ⟨i,j⟩
    rw [hterm]
    by_cases hi : i < d <;> simp [weight, hi, apply_ite, hweight]
  have hpossum : (∑' z, ENNReal.ofReal (term z)) = ENNReal.ofReal (shannon p) := by
    rw [ENNReal.tsum_prod']
    have hcollapse (i : ℕ) :
        (∑' j, ENNReal.ofReal (term (i,j))) = ENNReal.ofReal (weight i) := by
      rw [tsum_eq_single i]
      · simp [hterm]
      · intro j hj
        simp [hterm, Ne.symm hj]
    simp only [hcollapse]
    have hmass : HasSum (fun i : ℕ => ENNReal.ofReal (weight i))
        (∑ i : Fin d, ENNReal.ofReal (entropyWeight (p i))) := by
      apply (Fin.val_injective.hasSum_iff (fun j hj => ?_)).mp
      · exact (hasSum_fintype _).congr_fun fun i => by
          simp only [Function.comp_apply, weight, dite_eq_left i.isLt, Fin.eta]
      · have hj' : ¬ j < d := fun h => hj ⟨⟨j, h⟩, rfl⟩
        simp [weight, hj']
    exact hmass.tsum_eq.trans (ENNReal.ofReal_sum_of_nonneg (fun i _ => hweight i)).symm
  have hdiag : diagonalRelative ρ' σ' = ENNReal.ofReal (shannon p) := by
    rw [diagonalRelative, ite_eq_left hcont]
    change (∑' z, ENNReal.ofReal (term z)) - (∑' z, ENNReal.ofReal (-term z)) = _
    have hzero (z : ℕ × ℕ) : ENNReal.ofReal (-term z) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hnonneg z))
    rw [hpossum]
    simp [hzero]
  rw [← hdiag]
  unfold relative
  exact le_iSup_of_le (⟨ρ', hdρ⟩ : {s // Diagonalizes ρ s})
    (le_iSup (fun s : {s // Diagonalizes σ s} => diagonalRelative ρ' s.val) ⟨σ', hdσ⟩)

-- The direct normal mixture construction from FaceOneDateRareWitness.
private theorem ev_sqrtWeight {H : Hilbert} {p : ℝ} (hp : 0 ≤ p) (v : H.E) (B : Op H) :
    ev ((Real.sqrt p : ℂ) • v) B = (p : ℂ) * ev v B := by
  simp only [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]

/-- Direct sum of weighted trace columns on the original Hilbert space. -/
private theorem finiteNormalMixture {H : Hilbert} {ι : Type} [Fintype ι]
    (ρ : ι → State H) (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    ∃ σ : State H, mixture p ρ σ := by
  let v (z : ι × ℕ) : H.E := (Real.sqrt (p z.1) : ℂ) • (ρ z.1).vec z.2
  have hv (j : ι) (n : ℕ) : ‖v (j,n)‖^2 = p j * ‖(ρ j).vec n‖^2 := by
    rw [show v (j,n) = (Real.sqrt (p j) : ℂ) • (ρ j).vec n from rfl,
      normScaled, Real.sq_sqrt (hp j)]
  have hs (j : ι) : HasSum (fun n => ‖v (j,n)‖^2) (p j) := by
    simpa only [hv, mul_one] using ((ρ j).trace_one.mul_left (p j))
  have hs' : Summable (fun z => ‖v z‖^2) :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr ⟨fun j => (hs j).summable, .of_finite⟩
  obtain ⟨u, hu, hread⟩ := countSquares (K := H) (v := v) hs'
  have hu₁ : HasSum (fun n => ‖u n‖^2) 1 := by
    rw [hs'.tsum_prod' (fun j => (hs j).summable), tsum_fintype] at hu
    simp_rw [(hs _).tsum_eq] at hu
    rwa [hsum] at hu
  refine ⟨⟨u,hu₁⟩, hp, hsum, fun B => (hread B).tsum_eq.trans ?_⟩
  have hrow (j : ι) : HasSum (fun n => ev (v (j,n)) B) ((p j : ℂ) * (ρ j).read B) := by
    exact ((readSum (ρ j) B).mul_left (p j : ℂ)).congr_fun fun n => ev_sqrtWeight (hp j) _ B
  have hcols : Summable (fun z => ev (v z) B) :=
    Summable.of_norm_bounded (hs'.mul_left ‖B‖) fun z => diagonalBound le_rfl (v z)
  change (∑' z, ev (v z) B) = _
  rw [hcols.tsum_prod' (fun j => (hrow j).summable), tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (hrow j).tsum_eq

-- Expand an arbitrary test in rank-one units, as in Records/ProductEntropy.
private theorem read_of_basis_entries {H : Hilbert} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : State H)
    (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hr : ∀ i j, ρ.read (outer (b i) (b j)) = if i = j then (p i : ℂ) else 0)
    (T : Op H) : ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
  have hexpand : T = ∑ j, ∑ i, ⟪b i, T (b j)⟫_ℂ • outer (b i) (b j) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      T x = T (∑ j, ⟪b j, x⟫_ℂ • b j) := by rw [b.sum_repr']
      _ = ∑ j, ⟪b j, x⟫_ℂ • T (b j) := by simp only [map_sum, map_smul]
      _ = _ := by
        simp only [sum_apply, smul_apply, outer, InnerProductSpace.rankOne_apply, smul_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [← b.sum_repr' (T (b j)), Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  change readFunctional ρ T = _
  conv_lhs => rw [hexpand]
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ j, ∑ i, ⟪b i, T (b j)⟫_ℂ * ρ.read (outer (b i) (b j))) = _
  simp only [hr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem read_stateAt_mu {n : ℕ} (a i j : Fin n) :
    (stateAt a).read (mu i j) = if a = i ∧ a = j then 1 else 0 := by
  calc
    _ = ⟪ket a, mu i j (ket a)⟫_ℂ :=
      pureRead (H := Dits n) (ket a) ((EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one a) (mu i j)
    _ = _ := by
      by_cases h : a = i ∧ a = j
      · simpa only [ite_eq_left h] using ketEntry i j a a
      · simpa only [ite_eq_right h] using ketEntry i j a a

private theorem read_stateAt_mu_offDiag {n : ℕ} (a : Fin n) {i j : Fin n} (hij : i ≠ j) :
    (stateAt a).read (mu i j) = 0 :=
  (read_stateAt_mu a i j).trans (ite_eq_right fun h => hij (h.1.symm.trans h.2))

private theorem read_stateAt_diag {n : ℕ} (a i : Fin n) :
    (stateAt a).read (mu i i) = if a = i then 1 else 0 := by
  by_cases h : a = i
  · simpa only [h, and_self, ite_true] using read_stateAt_mu a i i
  · simpa only [h, and_self, ite_false] using read_stateAt_mu a i i

set_option maxHeartbeats 600000 in
/-- The matched output and the product of its actual marginals supply a canonical
quantum information value at least the Shannon entropy of the label law. -/
theorem matchedOutput_quantumInfo {n : ℕ} {Y : Hilbert} (A : Split (Dits n) (Dits n) Y)
    (τ : State Y) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hτ : ∀ P Q, τ.read (A.left.pull P * A.right.pull Q) =
      ∑ i, (p i : ℂ) * ((stateAt i).read P * (stateAt i).read Q)) :
    ∃ r, ENNReal.ofReal (shannon p) ≤ r ∧ quantumInfo A τ r := by
  obtain ⟨π, hπ⟩ := channelState A.left τ
  have hπread (P : Op (Dits n)) : π.read P = ∑ i, (p i : ℂ) * (stateAt i).read P := by
    rw [← hπ P]
    have h := hτ P 1
    rw [A.right.total, mul_one] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [readOne (H := Dits n) (stateAt i), mul_one]
  have hπright : Reduced A.right.pull τ π := by
    intro Q
    rw [hπread]
    have h := hτ 1 Q
    rw [A.left.total, one_mul] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [readOne (H := Dits n) (stateAt i), one_mul]
  obtain ⟨σ, hσ⟩ := independentState A π π
  refine ⟨relative τ σ, ?_, π, π, σ, fun P => (hπ P).symm, hπright, hσ, rfl⟩
  let b := productBasis A (EuclideanSpace.basisFun (Fin n) ℂ) (EuclideanSpace.basisFun (Fin n) ℂ)
  let q (ij : Fin n × Fin n) := if ij.1 = ij.2 then p ij.1 else 0
  let u (ij : Fin n × Fin n) := p ij.1 * p ij.2
  have hmu (i j : Fin n) : π.read (mu i j) = if i = j then (p i : ℂ) else 0 := by
    rw [hπread]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · rw [read_stateAt_diag i i, ite_eq_left rfl, mul_one]
      · intro a _ hai
        rw [read_stateAt_diag a i, ite_eq_right hai, mul_zero]
      · simp
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun a _ => by rw [read_stateAt_mu_offDiag a hij, mul_zero]
  have hτentry (ij kl : Fin n × Fin n) :
      τ.read (outer (b ij) (b kl)) = if ij = kl then (q ij : ℂ) else 0 := by
    rcases ij with ⟨i,j⟩
    rcases kl with ⟨k,l⟩
    simp only [b, productBasis_apply, split_outer_product]
    change τ.read (A.left.pull (mu i k) * A.right.pull (mu j l)) = _
    rw [hτ]
    by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · subst l
        by_cases hij : i = j
        · subst j
          simp only [q, ite_true]
          rw [Finset.sum_eq_single i]
          · rw [read_stateAt_diag i i, ite_eq_left rfl, one_mul, mul_one]
          · intro a _ hai
            rw [read_stateAt_diag a i, ite_eq_right hai, zero_mul, mul_zero]
          · simp
        · simp only [ite_true, q, hij, ite_false, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [read_stateAt_diag a i, read_stateAt_diag a j]
          by_cases h : a = i
          · subst a
            rw [ite_eq_left rfl, ite_eq_right hij, mul_zero, mul_zero]
          · rw [ite_eq_right h, zero_mul, mul_zero]
      · simp only [Prod.mk.injEq, hjl, and_false, ite_false]
        exact Finset.sum_eq_zero fun a _ => by rw [read_stateAt_mu_offDiag a hjl, mul_zero, mul_zero]
    · simp only [Prod.mk.injEq, hik, false_and, ite_false]
      exact Finset.sum_eq_zero fun a _ => by rw [read_stateAt_mu_offDiag a hik, zero_mul, mul_zero]
  have hσentry (ij kl : Fin n × Fin n) :
      σ.read (outer (b ij) (b kl)) = if ij = kl then (u ij : ℂ) else 0 := by
    rcases ij with ⟨i,j⟩
    rcases kl with ⟨k,l⟩
    simp only [b, productBasis_apply, split_outer_product]
    change σ.read (A.left.pull (mu i k) * A.right.pull (mu j l)) = _
    rw [hσ, hmu, hmu]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [Prod.ext_iff, hik, hjl, u, Complex.ofReal_mul]
  have hq (ij : Fin n × Fin n) : 0 ≤ q ij := by
    by_cases h : ij.1 = ij.2 <;> simp [q, h, hp]
  have hq₁ : ∑ ij, q ij = 1 := by
    simpa [Fintype.sum_prod_type, q] using hp₁
  have hu₁ : ∑ ij, u ij = 1 := by
    simp only [Fintype.sum_prod_type, u, ← Finset.mul_sum, hp₁, mul_one]
  have hmatch (ij : Fin n × Fin n) (h : 0 < q ij) : u ij = (q ij)^2 := by
    by_cases hij : ij.1 = ij.2
    · simp [u, q, ← hij, pow_two]
    · simp [q, hij] at h
  have hH : shannon q = shannon p := by
    simp [shannon, Fintype.sum_prod_type, q, apply_ite, entropyWeight]
  let e := Fintype.equivFin (Fin n × Fin n)
  have h : ENNReal.ofReal (shannon (q ∘ e.symm)) ≤ relative τ σ :=
    relative_ge_entropy_of_matched_basis (b.reindex e) (q ∘ e.symm) (u ∘ e.symm)
      (fun i => hq (e.symm i)) (fun i => mul_nonneg (hp _) (hp _))
      ((e.symm.sum_comp q).trans hq₁) ((e.symm.sum_comp u).trans hu₁)
      (fun i => hmatch (e.symm i)) τ σ (fun T => by
        simpa only [OrthonormalBasis.reindex_apply, Function.comp_apply] using
          (read_of_basis_entries τ b q hτentry T).trans (e.symm.sum_comp
            (fun i => (q i : ℂ) * ⟪b i, T (b i)⟫_ℂ)).symm)
      (fun T => by
        simpa only [OrthonormalBasis.reindex_apply, Function.comp_apply] using
          (read_of_basis_entries σ b u hσentry T).trans (e.symm.sum_comp
            (fun i => (u i : ℂ) * ⟪b i, T (b i)⟫_ℂ)).symm)
  rwa [show shannon (q ∘ e.symm) = shannon p from
    (e.symm.sum_comp (entropyWeight ∘ q)).trans hH] at h

set_option maxHeartbeats 600000 in
/-- Lift the given ensemble average into the canonical reference test using the
supplied native product action and a matching label on the original reference. -/
theorem matchedAlphabet_referenceTest {H X Y : Hilbert} {M : Algebra H} {n : ℕ}
    (J : Split H (Dits n) X) (A : Split (Dits n) (Dits n) Y)
    (D : Channel H (Dits n)) (Λ : Channel X Y) (hD : Accessible M D.pull)
    (hprod : ProductAction J A D.pull (identityOp (Dits n)) Λ.pull)
    (p : Fin n → ℝ) (letter : Fin n → State H) (average : State H)
    (havg : mixture p letter average)
    (hnative : ∀ i, Reduced D.pull (letter i) (stateAt i)) :
    ∃ r, ENNReal.ofReal (shannon p) ≤ r ∧ referenceTest M average r := by
  choose branch hbranch using fun i : Fin n => independentState J (letter i) (stateAt i)
  obtain ⟨ρ, hρ⟩ := finiteNormalMixture branch p havg.1 havg.2.1
  have hleft : Reduced J.left.pull ρ average := by
    intro B
    rw [havg.2.2, hρ.2.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h := hbranch i B 1
    rw [J.right.total, mul_one, readOne (H := Dits n) (stateAt i), mul_one] at h
    exact h.symm
  obtain ⟨τ, hτ⟩ := channelState Λ ρ
  have hmatch (P Q : Op (Dits n)) : τ.read (A.left.pull P * A.right.pull Q) =
      ∑ i, (p i : ℂ) * ((stateAt i).read P * (stateAt i).read Q) := by
    rw [← hτ, hprod.2.2.2, hρ.2.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbranch i, ← hnative i P]
    rfl
  obtain ⟨r, hr, hinfo⟩ := matchedOutput_quantumInfo A τ p havg.1 havg.2.1 hmatch
  exact ⟨r, hr, _, _, J, ρ, hleft, n, _, A, D, Λ, τ, hD, hprod, fun B => (hτ B).symm, hinfo⟩

set_option maxHeartbeats 600000 in
/-- The rare prior and the true whole-mean budget give an attained quantum
information value through the original accessible extraction. -/
theorem rareAlphabet_quantumInformation {c : Constants} (x : Realized c) {M : Algebra x.H}
    {n : ℕ} (hn : 0 < n) (vacuum : State x.H) (high : Fin n → State x.H)
    (highAverage : State x.H) (hHighAvg : mixture (fun _ => 1 / (n : ℝ)) high highAverage)
    {X Y : Hilbert} (J : Split x.H (Dits (n+1)) X) (A : Split (Dits (n+1)) (Dits (n+1)) Y)
    (D : Channel x.H (Dits (n+1))) (Λ : Channel X Y) (hD : Accessible M D.pull)
    (hprod : ProductAction J A D.pull (identityOp (Dits (n+1))) Λ.pull)
    (hNative : ∀ i : Fin (n+1), Reduced D.pull (Fin.cases vacuum high i) (stateAt i))
    {q E m : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hzero : MeanBound vacuum x.D.energy 0)
    (hprice : MeanBound highAverage x.D.energy E)
    (hbudget : q * E ≤ m * c.mass) :
    ∃ r, ENNReal.ofReal (entropyWeight (1-q) + entropyWeight q + q * Real.log (n : ℝ)) ≤ r ∧
      information x M true m r := by
  obtain ⟨ω, hω, _, _, hMean⟩ := rareAlphabet_witness x hn vacuum high highAverage hHighAvg
    (nativeLabelMeasurement D hD) (fun i j => nativeLabelMeasurement_exact D hD (hNative i) j)
    hq hzero hprice hbudget
  obtain ⟨r, hr, href⟩ := matchedAlphabet_referenceTest J A D Λ hD hprod
    (rareAlphabetPrior n q) (Fin.cases vacuum high) ω hω hNative
  rw [rarePrior_entropy hn q] at hr
  exact ⟨r, hr, ω, hMean, href⟩

private theorem entropyWeight_nonneg_of_unit {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ entropyWeight q :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hq.1) (Real.log_nonpos hq.1 hq.2)

set_option maxHeartbeats 600000 in
/-- The crossover price and alphabet count give the quantum lower bound on the
same native extraction and matched reference. -/
theorem rareAlphabet_quantumInformation_atCrossover {c : Constants} (x : Realized c)
    {M : Algebra x.H} {n : ℕ} (hn : 0 < n) (vacuum : State x.H) (high : Fin n → State x.H)
    (highAverage : State x.H) (hHighAvg : mixture (fun _ => 1 / (n : ℝ)) high highAverage)
    {X Y : Hilbert} (J : Split x.H (Dits (n+1)) X) (A : Split (Dits (n+1)) (Dits (n+1)) Y)
    (D : Channel x.H (Dits (n+1))) (Λ : Channel X Y) (hD : Accessible M D.pull)
    (hprod : ProductAction J A D.pull (identityOp (Dits (n+1))) Λ.pull)
    (hNative : ∀ i : Fin (n+1), Reduced D.pull (Fin.cases vacuum high i) (stateAt i))
    {B m K L : ℝ} (hB : 0 < B) (hm : 0 ≤ m) (hK : 0 < K)
    (hprob : m ≤ K * oneDateCrossover B)
    (hcount : L * B ^ (69/32 : ℝ) ≤ Real.log (n : ℝ))
    (hzero : MeanBound vacuum x.D.energy 0)
    (hprice : MeanBound highAverage x.D.energy (K * oneDateCrossover B * c.mass)) :
    ∃ r, ENNReal.ofReal ((L * (m/K)) * B ^ (33/32 : ℝ)) ≤ r ∧ information x M true m r := by
  let q := m / (K * oneDateCrossover B)
  have hden : 0 < K * oneDateCrossover B := mul_pos hK (Real.rpow_pos_of_pos hB _)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hm hden.le, (div_le_one hden).mpr hprob⟩
  have hbudget : q * (K * oneDateCrossover B * c.mass) = m * c.mass := by
    rw [← mul_assoc, show q * (K * oneDateCrossover B) = m from div_mul_cancel₀ _ hden.ne']
  have hsh : ((L * (m/K)) * B ^ (33/32 : ℝ)) ≤ q * Real.log (n : ℝ) := by
    calc
      _ = q * (L * B ^ (69/32 : ℝ)) := by
        rw [show q * (L * B ^ (69/32 : ℝ)) = L * (q * B ^ (69/32 : ℝ)) by ring,
          show q * B ^ (69/32 : ℝ) = (m/K) * B ^ (33/32 : ℝ) from
            oneDateRareAlphabet_scale hB hK]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount hq.1
  have hflag : 0 ≤ entropyWeight (1-q) + entropyWeight q := add_nonneg
    (entropyWeight_nonneg_of_unit ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩)
    (entropyWeight_nonneg_of_unit hq)
  obtain ⟨r, hr, hw⟩ := rareAlphabet_quantumInformation x hn vacuum high highAverage hHighAvg
    J A D Λ hD hprod hNative hq hzero hprice hbudget.le
  exact ⟨r, (ENNReal.ofReal_le_ofReal (hsh.trans (le_add_of_nonneg_left hflag))).trans hr, hw⟩

/-- A radius bounded below by a fixed multiple of the mean gives the mass
exponent in the original quantum information predicate. -/
theorem rareAlphabet_quantumInformation_mass {c : Constants} (x : Realized c) {M : Algebra x.H}
    {n : ℕ} (hn : 0 < n) (vacuum : State x.H) (high : Fin n → State x.H)
    (highAverage : State x.H) (hHighAvg : mixture (fun _ => 1 / (n : ℝ)) high highAverage)
    {X Y : Hilbert} (J : Split x.H (Dits (n+1)) X) (A : Split (Dits (n+1)) (Dits (n+1)) Y)
    (D : Channel x.H (Dits (n+1))) (Λ : Channel X Y) (hD : Accessible M D.pull)
    (hprod : ProductAction J A D.pull (identityOp (Dits (n+1))) Λ.pull)
    (hNative : ∀ i : Fin (n+1), Reduced D.pull (Fin.cases vacuum high i) (stateAt i))
    {B m K L β : ℝ} (hm : 0 < m) (hβ : 0 < β) (hBm : β*m ≤ B)
    (hK : 0 < K) (hL : 0 < L) (hprob : m ≤ K * oneDateCrossover B)
    (hcount : L * B ^ (69/32 : ℝ) ≤ Real.log (n : ℝ))
    (hzero : MeanBound vacuum x.D.energy 0)
    (hprice : MeanBound highAverage x.D.energy (K * oneDateCrossover B * c.mass)) :
    ∃ r, ENNReal.ofReal (((L/K) * β ^ (33/32 : ℝ)) * m ^ (65/32 : ℝ)) ≤ r ∧
      information x M true m r := by
  have hB : 0 < B := (mul_pos hβ hm).trans_le hBm
  obtain ⟨r, hr, hw⟩ := rareAlphabet_quantumInformation_atCrossover x hn vacuum high highAverage
    hHighAvg J A D Λ hD hprod hNative hB hm.le hK hprob hcount hzero hprice
  refine ⟨r, (ENNReal.ofReal_le_ofReal ?_).trans hr, hw⟩
  calc
    _ = (L * (m/K)) * (β*m) ^ (33/32 : ℝ) := by
      rw [Real.mul_rpow hβ.le hm.le, ← oneDateMassExponent hm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hβ.le hm.le) hBm (by norm_num))
      (mul_nonneg hL.le (div_nonneg hm.le hK.le))

end QG.Scalar.Laboratory
