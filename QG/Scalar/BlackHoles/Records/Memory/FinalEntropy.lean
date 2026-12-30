import QG.Scalar.BlackHoles.Records.Memory.Leakage

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition

variable {H K L M R W : Hilbert}

private theorem encoded_purification [FiniteDimensional ℂ H.E] (V : Iso H M)
    {ρ : State H} {σ : State M} (hσ : Reduced (isometry V) ρ σ) :
    let R := Register (Fin (Module.finrank ℂ H.E))
    ∃ (W : Hilbert) (Q : Split M R W) (v : W.E) (r : State R), ‖v‖ = 1 ∧
      (∀ T, ev v (Q.left.pull T) = σ.read T) ∧
      (∀ Y, ev v (Q.right.pull Y) = r.read Y) ∧ entropy ρ = entropy r := by
  let ι := Fin (Module.finrank ℂ H.E)
  let R := Register ι
  change ∃ (W : Hilbert) (Q : Split M R W) (v : W.E) (r : State R), ‖v‖ = 1 ∧ _
  let b : OrthonormalBasis ι ℂ R.E := EuclideanSpace.basisFun ι ℂ
  obtain ⟨e, p, hp, hpm, hpr⟩ := finiteSpectral ρ
  obtain ⟨W, ⟨Q⟩⟩ := hasSplit M R
  let x (i : ι) := (Real.sqrt (p i) : ℂ) • V (e i)
  let v : W.E := ∑ i, Q.pair (x i) (b i)
  have hslice (i : ι) : schmidtSlice (swapLegs Q) v (b i) = x i := by
    change (pairWith Q (b i)).adjoint v = _
    simp only [v, map_sum, pairWith_adjoint, b.inner_eq_ite, ite_smul, one_smul,
      zero_smul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  have hleft (T : Op M) : ev v (Q.left.pull T) = σ.read T := by
    rw [← show (swapLegs Q).right.pull T = Q.left.pull T from rfl,
      schmidtSlice_read (swapLegs Q) b v T, hσ T, hpr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hslice]
    change ev ((Real.sqrt (p i) : ℂ) • V (e i)) T = _
    rw [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
    exact congrArg ((p i : ℂ) * ·) (sandwichEntry V.toContinuousLinearMap T (e i) (e i)).symm
  have hv : ‖v‖ = 1 := by
    have h := congrArg Complex.re (hleft (1 : Op M))
    rw [Q.left.total, readOne, Complex.one_re, ev, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  have hx (i j : ι) : ⟪x i, x j⟫_ℂ = if i = j then (p i : ℂ) else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [x, inner_smul_left, inner_smul_right, V.inner_map_map, e.inner_eq_one,
        mul_one, Complex.conj_ofReal, ite_true]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
    · simp only [x, inner_smul_left, inner_smul_right, V.inner_map_map, e.inner_eq_zero hij,
        mul_zero, ite_eq_right hij]
  obtain ⟨r, hr⟩ := channelState Q.right (Density.pure v hv)
  have hright (Y : Op R) : ev v (Q.right.pull Y) = r.read Y :=
    (pureRead v hv (Q.right.pull Y)).symm.trans (hr Y)
  have hrspec (Y : Op R) : r.read Y = ∑ i, (p i : ℂ) * ⟪b i, Y (b i)⟫_ℂ := by
    rw [← hright Y, ev]
    simp only [v, map_sum, Q.second, sum_inner, inner_sum, Q.inner, hx, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  have he := entropyRead_unique (finiteEntropy ρ) (entropy_spectral ρ e p hp hpm hpr)
  have he' := entropyRead_unique (finiteEntropy r) (entropy_spectral r b p hp hpm hrspec)
  exact ⟨W, Q, v, r, hv, hleft, hright, he.trans he'.symm⟩

private theorem slice_norm_sq (C : Split H K L) (v : L.E) (x : H.E) :
    ‖schmidtSlice C v x‖ ^ 2 = (ev v (C.left.pull (outer x x))).re := by
  rw [← schmidtSlice_inner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem opposite_slice_leak (C : Split H K L) (v : L.E) (z : H.E) (hz : ‖z‖ = 1)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (h : 1 - δ ≤ (ev v (C.left.pull (outer z z))).re) :
    ∃ w : K.E, ‖w‖ = 1 ∧ 1 - δ ≤ (ev v (C.right.pull (outer w w))).re := by
  let x := schmidtSlice C v z
  have hx : 1 - δ ≤ ‖x‖ ^ 2 := by
    rw [slice_norm_sq C v z]
    exact h
  have hx₀ : x ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by decide)] at hx
    linarith
  let w := NormedSpace.normalize x
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hx₀
  let y := schmidtSlice (swapLegs C) v w
  have he : ⟪w, x⟫_ℂ = ⟪z, y⟫_ℂ := by
    change ⟪w, (pairWith (swapLegs C) z).adjoint v⟫_ℂ = ⟪z, (pairWith C w).adjoint v⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hxw : (‖x‖ : ℂ) • w = x := by
    change (‖x‖ : ℂ) • NormedSpace.normalize x = x
    rw [Complex.coe_smul, NormedSpace.norm_smul_normalize]
  have hnorm : ‖x‖ ≤ ‖y‖ := calc
    ‖x‖ = ‖⟪w, x⟫_ℂ‖ := by
      conv_rhs => rw [← hxw, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inner_self_eq_norm_sq_to_K, hw]
      simp
    _ = ‖⟪z, y⟫_ℂ‖ := congrArg norm he
    _ ≤ ‖z‖ * ‖y‖ := norm_inner_le_norm z y
    _ = ‖y‖ := by rw [hz, one_mul]
  refine ⟨w, hw, ?_⟩
  rw [← show (swapLegs C).left.pull (outer w w) = C.right.pull (outer w w) from rfl,
    ← slice_norm_sq]
  exact hx.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

/-- A large environmental reading controls entropy loss using only the input and record dimensions. -/
theorem entropy_isometry_small_leak [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    (J : Split K L M) (V : Iso H M) {ρ : State H} {σ : State M}
    (hσ : Reduced (isometry V) ρ σ) {a : State K} {b : State L}
    (ha : Reduced J.left.pull σ a) (hb : Reduced J.right.pull σ b)
    (z : L.E) (hz : ‖z‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (h : 1 - δ ≤ (b.read (outer z z)).re) :
    |entropy ρ - entropy a| ≤ binaryEntropy δ +
      δ * Real.log (Module.finrank ℂ H.E * Module.finrank ℂ K.E : ℕ) := by
  obtain ⟨W, Q, v, r, hv, hleft, hright, he⟩ := encoded_purification V hσ
  let R := Register (Fin (Module.finrank ℂ H.E))
  obtain ⟨N, ⟨B⟩⟩ := hasSplit K R
  let : FiniteDimensional ℂ N.E := finiteDimensional_split B
  obtain ⟨C, _, hCL, hCK, hCR⟩ := reassociateSplit_exists (swapLegs J) Q B
  have henv : ∀ T : Op L, b.read T = ev v (C.left.pull T) := fun T => by
    rw [hb T, hCL, hleft]
    rfl
  obtain ⟨w, hw, hproj⟩ := opposite_slice_leak C v z hz hhalf (by rw [← henv]; exact h)
  obtain ⟨c, hc⟩ := channelState C.right (Density.pure v hv)
  have hc' (T : Op N) : c.read T = ev v (C.right.pull T) :=
    (hc T).symm.trans (pureRead v hv (C.right.pull T))
  have ha' : Reduced B.left.pull c a := fun T => by
    rw [ha T, hc', hCK, hleft]
    rfl
  have hr' : Reduced B.right.pull c r := fun T => by rw [hc', hCR, hright]
  have h₁ := (abs_le.mp (entropy_triangle B ha' hr')).1
  have h₂ := (abs_le.mp (entropy_triangle (swapLegs B) hr' ha')).1
  have habs : |entropy r - entropy a| ≤ entropy c := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdim : Module.finrank ℂ N.E = Module.finrank ℂ H.E * Module.finrank ℂ K.E := by
    rw [Module.finrank_eq_card_basis (productBasis B (stdOrthonormalBasis ℂ K.E)
      (EuclideanSpace.basisFun (Fin (Module.finrank ℂ H.E)) ℂ)).toBasis,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hle := entropy_small_leak c w hw hδ hhalf (by rwa [hc'])
  rw [hdim] at hle
  rw [he]
  exact habs.trans hle

end QG.Scalar.Records
