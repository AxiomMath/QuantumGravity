import QG.Scalar.Scattering.Products.OrderedGraph
import QG.Scalar.Scattering.Products.OrderedPowerTail
import QG.Scalar.Scattering.Products.OrderedTangent

/-! Differentiate the output of a normal symbol. Shifting the
coefficient of the spectator exponential removes the incoming leg.
The differentiation only uses the strong tangent of a coherent vector. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private complex_coeff_real_power_zero from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

variable {H : Hilbert} {S : Sectors H} {X Y : ℕ → Op H}
  {σ τ : realFrameSpace → realFrameSpace → ℂ}

private theorem derivative_coherent {u v h : realFrameSpace} :
    HasDerivAt (fun t : ℝ => Complex.exp (⟪u+t • h,v⟫_ℝ : ℂ))
      ((⟪h,v⟫_ℝ : ℂ) * Complex.exp (⟪u,v⟫_ℝ : ℂ)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hm (t : ℝ) : ⟪t • h,v⟫_ℝ = t * ⟪h,v⟫_ℝ := real_inner_smul_left h v t
  simp only [inner_add_left, hm, Complex.ofReal_add, Complex.ofReal_mul]
  simpa only [Complex.ofReal_zero, zero_mul, add_zero, one_mul, mul_comm] using
    ((ht.mul_const (⟪h,v⟫_ℝ : ℂ)).const_add (⟪u,v⟫_ℝ : ℂ)).cexp

private theorem derivative_series_pair {u h : realFrameSpace}
    {w : H.E} (hw : HasDerivAt (fun t : ℝ => S.expVec (configuration (u+t • h))) w 0)
    (hσ : ∀ v : realFrameSpace, HasDerivAt (fun t : ℝ => σ (u+t • h) v) (τ u v) 0)
    (v : realFrameSpace) (t : ℝ) {y z : H.E}
    (hy : ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
      σ u (t • v) * Complex.exp (⟪u,t • v⟫_ℝ : ℂ))
    (hz : ∀ u : realFrameSpace, ⟪S.expVec (configuration u), z⟫_ℂ =
      τ u (t • v) * Complex.exp (⟪u,t • v⟫_ℝ : ℂ)) :
    ⟪w,y⟫_ℂ = ⟪S.expVec (configuration u),z⟫_ℂ +
      (⟪h,v⟫_ℝ : ℂ) * ⟪S.expVec (configuration u),(t : ℂ) • y⟫_ℂ := by
  have hd := hw.inner ℂ (hasDerivAt_const (0 : ℝ) y)
  simp only [inner_zero_right, zero_add, hy] at hd
  have he := hd.unique ((hσ (t • v)).mul derivative_coherent)
  simp only [zero_smul, add_zero] at he
  have hm : ⟪h,t • v⟫_ℝ = t * ⟪h,v⟫_ℝ := real_inner_smul_right h v t
  rw [he, hz, inner_smul_right, hy, hm, Complex.ofReal_mul]
  ring

/-- Annihilation of the output is determined by the first derivative
of the symbol and the preceding input degree. -/
theorem OrderedExpansion.differentiate (hx : OrderedExpansion S X σ)
    (hy : OrderedExpansion S Y τ) (h : realFrameSpace)
    (hd : ∀ u v : realFrameSpace, HasDerivAt (fun t : ℝ => σ (u+t • h) v) (τ u v) 0)
    (u v : realFrameSpace) {w : H.E}
    (hw : HasDerivAt (fun t : ℝ => S.expVec (configuration (u+t • h))) w 0)
    (n : ℕ) :
    let E (v : realFrameSpace) := S.expVec (configuration v)
    ⟪w, X n (E v)⟫_ℂ = ⟪E u, Y n (E v)⟫_ℂ +
      (⟪h,v⟫_ℝ : ℂ) * ⟪E u, if 1 ≤ n then X (n-1) (E v) else 0⟫_ℂ := by
  intro E
  let back (m : ℕ) := if 1 ≤ m then X (m-1) (E v) else 0
  let a (m : ℕ) := ⟪w, X m (E v)⟫_ℂ -
    (⟪E u, Y m (E v)⟫_ℂ + (⟪h,v⟫_ℝ : ℂ) * ⟪E u, back m⟫_ℂ)
  suffices ∀ t : ℝ, HasSum (fun m => a m * (t : ℂ)^m) 0 from
    sub_eq_zero.mp (complex_coeff_real_power_zero this n)
  intro t
  obtain ⟨y, hys, ey⟩ := hx.series_scale v t
  obtain ⟨z, hzs, ez⟩ := hy.series_scale v t
  have he := derivative_series_pair hw (hd u) v t ey ez
  have hback : HasSum (fun m => (t : ℂ)^m • back m) ((t : ℂ) • y) := by
    apply ordered_shift_sum (y := fun m => X m (E v)) 1
    simpa only [pow_add, pow_one, smul_smul, E] using hys.const_smul (t : ℂ)
  have hs := (hys.mapL (innerSL ℂ w)).sub ((hzs.mapL (innerSL ℂ (E u))).add
    ((hback.mapL (innerSL ℂ (E u))).mul_left (⟪h,v⟫_ℝ : ℂ)))
  simp only [innerSL_apply_apply, inner_smul_right] at hs
  rw [show ⟪w,y⟫_ℂ = ⟪E u,z⟫_ℂ + (⟪h,v⟫_ℝ : ℂ) * ((t : ℂ) * ⟪E u,y⟫_ℂ) by
    simpa only [inner_smul_right] using he, sub_self] at hs
  apply hs.congr_fun
  intro m
  unfold a E
  ring

end QG.Scalar.Scattering
