import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticEnergyDiagonal

/-! Sum of affine removal-row squares on the first shifted-energy graph. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Recognition QG.Spectral

private theorem affine_norm_interpolation {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (x y : K) (t : ℝ) :
    ‖x - t • y‖^2 = ‖x‖^2 + t * ((‖x-y‖^2 - ‖x+y‖^2)/2) +
      t^2 * ((‖x-y‖^2 + ‖x+y‖^2)/2 - ‖x‖^2) := by
  simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A form decomposition into affine rows entails the degree-two first graph.
    The two coefficient sums follow by sampling the scalar form at time
    zero and the two unit dates. -/
theorem firstEnergyInterpolation_of_affine_rows {H : Hilbert} (E : Spectrum H)
    (U : ℝ → Unitary H H) (h₀ : ∀ v : H.E, U 0 v = v)
    (hU : ∀ t : ℝ, ∀ v : (E.power 1).domain, U t (v : H.E) ∈ (E.power 1).domain)
    (hRows : ∀ v : (E.power 1).domain, ∃ a b : ℕ → H.E, ∀ t : ℝ,
      HasSum (fun i => ‖a i - t • b i‖^2)
        ((⟪U t (v : H.E), E.power 1 ⟨U t (v : H.E), hU t v⟩⟫_ℂ).re - ‖(v : H.E)‖^2))
    {s : ℝ} (hs : s ≠ 0) : FirstEnergyInterpolation E U s := by
  refine firstEnergyInterpolation_of_diagonal E U h₀ hU ?_ hs
  intro v
  obtain ⟨a, b, h⟩ := hRows v
  let T (t : ℝ) := ⟪U t (v : H.E), E.power 1 ⟨U t (v : H.E), hU t v⟩⟫_ℂ
  let R (t : ℝ) := (T t).re - ‖(v : H.E)‖^2
  have hReal (t : ℝ) : ((T t).re : ℂ) = T t := by
    let u : (E.power 1).domain := ⟨U t (v : H.E), hU t v⟩
    have hg : Graph (E.power 1) (u : H.E) (E.power 1 u) := ⟨u.property, rfl⟩
    have hsym := symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E 1)) hg hg
    exact Complex.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans hsym)
  have hZero : T 0 = ⟪(v : H.E), E.power 1 v⟫_ℂ := by
    dsimp only [T]
    congr 1
    · exact h₀ v
    · exact congrArg (E.power 1).toFun (Subtype.ext (h₀ v))
  have h₁ : HasSum (fun i => ‖a i - b i‖^2) (R 1) := by
    simpa only [one_smul] using h 1
  have h₂ : HasSum (fun i => ‖a i + b i‖^2) (R (-1)) := by
    simpa only [neg_one_smul, sub_neg_eq_add] using h (-1)
  have h₃ : HasSum (fun i => ‖a i‖^2) (R 0) := by
    simpa only [zero_smul, sub_zero] using h 0
  let A := (R 1 - R (-1))/2
  let B := (R 1 + R (-1))/2 - R 0
  have hA := (h₁.sub h₂).div_const 2
  have hB := ((h₁.add h₂).div_const 2).sub h₃
  refine ⟨A, B, fun t => ?_⟩
  have hp : HasSum (fun i => ‖a i - t • b i‖^2) (R 0 + t*A + t^2*B) := by
    let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ _
    exact ((h₃.add (hA.mul_left t)).add (hB.mul_left (t^2))).congr_fun
      fun i => affine_norm_interpolation (a i) (b i) t
  have hEq := (h t).unique hp
  change R t = _ at hEq
  have hRe : (T t).re = (T 0).re + t*A + t^2*B := by dsimp [R] at hEq ⊢; linarith
  have hComplex := congrArg Complex.ofReal hRe
  push_cast at hComplex
  rw [hReal, hReal, hZero] at hComplex
  simpa only [Complex.ofReal_pow] using hComplex

end QG.Scalar.Fields
