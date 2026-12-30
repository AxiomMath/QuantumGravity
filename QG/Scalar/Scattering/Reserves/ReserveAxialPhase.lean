import QG.Scalar.Scattering.Reserves.ReserveAxialSpin

/-! The azimuth of the unique largest leg carries each integral axial
character, with no choice of an angle branch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

def reserveAxialCoordinate (e f k : Space3) : ℂ :=
  (⟪e,k⟫_ℝ : ℂ) + (⟪f,k⟫_ℝ : ℂ) * Complex.I

def reserveAxialPhase (e f : Space3) (s : ℤ) (k : Space3) : ℂ :=
  (reserveAxialCoordinate e f k / ‖reserveAxialCoordinate e f k‖) ^ s

theorem measurable_reserveAxialPhase (e f : Space3) (s : ℤ) :
    Measurable (reserveAxialPhase e f s) := by
  have h : Continuous (reserveAxialCoordinate e f) := by
    unfold reserveAxialCoordinate
    fun_prop
  have hinv : Measurable (fun k => (‖reserveAxialCoordinate e f k‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp h.norm.measurable
  have hphase : Measurable (fun k => reserveAxialCoordinate e f k / (‖reserveAxialCoordinate e f k‖ : ℂ)) :=
    h.measurable.div hinv
  unfold reserveAxialPhase
  cases s with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hphase.pow_const n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hphase.pow_const (n+1)).inv

theorem reserveAxialCoordinate_ne_zero {P e f k : Space3}
    (hplane : (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ)
    (hk : |⟪P,k⟫_ℝ| < ‖P‖ * ‖k‖) :
    reserveAxialCoordinate e f k ≠ 0 := by
  intro h
  have he : ⟪e,k⟫_ℝ = 0 := by simpa [reserveAxialCoordinate, Complex.mul_re] using congrArg Complex.re h
  have hf : ⟪f,k⟫_ℝ = 0 := by simpa [reserveAxialCoordinate, Complex.mul_im] using congrArg Complex.im h
  have horth : k ∈ (ℝ ∙ P)ᗮᗮ := by
    rw [← hplane, Submodule.mem_orthogonal]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal hy
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he),
      Submodule.inner_right_of_mem_orthogonal hz
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hf), add_zero]
  rw [Submodule.orthogonal_orthogonal] at horth
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp horth
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, abs_mul,
    (show |‖P‖^2| = ‖P‖^2 from abs_of_nonneg (sq_nonneg _)), norm_smul, Real.norm_eq_abs] at hk
  rw [show |a| * ‖P‖ ^ 2 = ‖P‖ * (|a| * ‖P‖) by ring] at hk
  exact lt_irrefl _ hk

theorem reserveAxialPhase_norm {e f k : Space3} {s : ℤ}
    (hk : reserveAxialCoordinate e f k ≠ 0) : ‖reserveAxialPhase e f s k‖ = 1 := by
  rw [reserveAxialPhase, norm_zpow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hk), one_zpow]

private theorem reserveAxialCoordinate_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (e f k : Space3) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : R e = a • e + b • f) (hf : R f = -b • e + a • f) :
    reserveAxialCoordinate e f (R k) =
      ((a : ℂ) + (b : ℂ) * Complex.I) * reserveAxialCoordinate e f k := by
  have hRe : R (a • e - b • f) = e := by
    simp only [map_sub, map_smul, he, hf, smul_add, smul_smul]
    have h₁ : a * a - b * -b = 1 := by nlinarith
    have h₂ : a * b - b * a = 0 := by ring
    rw [add_sub_add_comm, ← sub_smul, ← sub_smul, h₁,h₂,one_smul,zero_smul,add_zero]
  have hRf : R (b • e + a • f) = f := by
    simp only [map_add, map_smul, he, hf, smul_add, smul_smul]
    have h₁ : b * a + a * -b = 0 := by ring
    have h₂ : b * b + a * a = 1 := by nlinarith
    rw [add_add_add_comm, ← add_smul, ← add_smul, h₁,h₂,one_smul,zero_smul,zero_add]
  have hx : ⟪e,R k⟫_ℝ = a * ⟪e,k⟫_ℝ - b * ⟪f,k⟫_ℝ := by
    nth_rw 1 [← hRe]
    rw [R.inner_map_map, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hy : ⟪f,R k⟫_ℝ = b * ⟪e,k⟫_ℝ + a * ⟪f,k⟫_ℝ := by
    nth_rw 1 [← hRf]
    rw [R.inner_map_map, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  apply Complex.ext
  · simp [reserveAxialCoordinate, hx, Complex.mul_re]
  · simp [reserveAxialCoordinate, hy, Complex.mul_im]
    ring

/-- An axial rotation multiplies the unit azimuth by its plane character;
the integer power includes negative axial weights. -/
theorem reserveAxialPhase_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (e f k : Space3) (a b : ℝ) (hab : a^2 + b^2 = 1)
    (he : R e = a • e + b • f) (hf : R f = -b • e + a • f) (s : ℤ) :
    reserveAxialPhase e f s (R k) =
      ((a : ℂ) + (b : ℂ) * Complex.I) ^ s * reserveAxialPhase e f s k := by
  let u := (a : ℂ) + (b : ℂ) * Complex.I
  have hu : ‖u‖ = 1 := by
    have hu' : ‖u‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [u, Complex.mul_re, Complex.mul_im, ← pow_two, hab]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hu')
  unfold reserveAxialPhase
  rw [reserveAxialCoordinate_rotate R e f k a b hab he hf, norm_mul, show ‖u‖ = 1 from hu,
    one_mul, mul_div_assoc, mul_zpow]

/-- Every nonzero spatial momentum admits a real orthonormal coordinate
frame for its transverse complex coordinate. -/
theorem reserveAxialPlaneFrame_exists {P : Space3} (hP : P ≠ 0) :
    ∃ e f : Space3, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e,f⟫_ℝ = 0 ∧
      (ℝ ∙ e) ⊔ (ℝ ∙ f) = (ℝ ∙ P)ᗮ := by
  let K := (ℝ ∙ P)ᗮ
  have hK : Module.finrank ℝ K = 2 := by
    have hd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ P)
    rw [finrank_span_singleton hP] at hd
    have he : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    change 1 + Module.finrank ℝ K = _ at hd
    omega
  let B : OrthonormalBasis (Fin 2) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  let e : Space3 := B 0
  let f : Space3 := B 1
  refine ⟨e,f,B.orthonormal.1 _,B.orthonormal.1 _,B.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),?_⟩
  apply le_antisymm
  · exact sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr (B 0).property)
      ((Submodule.span_singleton_le_iff_mem ..).mpr (B 1).property)
  · intro k hk
    let v : K := ⟨k,hk⟩
    have hsum := B.sum_repr v
    rw [Fin.sum_univ_two] at hsum
    refine Submodule.mem_sup.mpr ⟨B.repr v 0 • e, ?_, B.repr v 1 • f, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
    · exact congrArg Subtype.val hsum

end QG.Scalar.Scattering
