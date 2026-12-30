import QG.Scalar.Fields.Flight.Grazing.FlightGrazingScalar
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingCoefficients

/-! Uniform secants for a frozen TT scale. The principal speed and shift
are weighted by the covector, the two off-diagonals by reciprocal
powers of the scale at the unperturbed point. -/

noncomputable section

namespace QG.Scalar.Fields

open Set ScalarModel.Null QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem scale_max {K U : Set (Param × Param)} (hK : IsCompact K) (hIn : K ⊆ U)
    {f : Param × Param → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hp : ∀ q ∈ U, 0 < f q) :
    ∃ B ≥ (1:ℝ), ∀ q ∈ K, f q ≤ B ∧ (f q)⁻¹ ≤ B ∧
      Real.sqrt (f q) ≤ B ∧ (Real.sqrt (f q))⁻¹ ≤ B := by
  have hc := hf.continuousOn.mono hIn
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (hc.inv₀ (fun q hq => (hp q (hIn hq)).ne'))
  let B := max 1 (max A D)
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨B,hB,?_⟩
  intro q hq
  have h₂ : f q ≤ B := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((hA q hq).trans ((le_max_left ..).trans (le_max_right ..))))
  have h₃ : (f q)⁻¹ ≤ B := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((hD q hq).trans ((le_max_right ..).trans (le_max_right ..))))
  have h₄ : B ≤ B^2 := le_self_pow₀ hB (by decide)
  refine ⟨h₂,h₃,Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hB,h₂.trans h₄⟩,?_⟩
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hB,h₃.trans h₄⟩

theorem flight_grazing_squeeze {K U : Set (Param × Param)}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hOpen : IsOpen U) (hIn : K ⊆ U)
    {speed shift scale : Param × Param → ℝ}
    (hs : ContDiffOn ℝ ∞ speed U) (hr : ContDiffOn ℝ ∞ shift U)
    (hl : ContDiffOn ℝ ∞ scale U) (hp : ∀ q ∈ U, 0 < scale q) :
    ∃ M ≥ (2:ℝ), ∀ {x a y : Param} {r j h : ℝ}, ‖a‖ = 1 → |r| ≤ 2 → |j| ≤ 2 →
    0 < h → (∀ t ∈ Icc 0 h, (x+t • a,y) ∈ K) →
    let v := fun s : ℝ => r * speed (x+s • a,y)
    let σ := fun s : ℝ => j * shift (x+s • a,y)
    let l := fun s : ℝ => scale (x+s • a,y)
    let q := flightGrazingSpeed v l σ
    let m := flightGrazingMix v l
    let d := deriv v 0 - deriv σ 0
    let ν := v 0 * (deriv l 0 / l 0)
    0 < l 0 ∧ Real.sqrt (l 0) ≤ M ∧ (Real.sqrt (l 0))⁻¹ ≤ M ∧
      HasDerivAt (fun s => v s - σ s) d 0 ∧ |d| ≤ M ∧ |ν| ≤ M ∧
      q 0 = v 0 - σ 0 ∧ m 0 = 0 ∧
      |q h - q 0 - h*d| ≤ M*h^2 ∧ |m h - m 0 - h*ν| ≤ M*h^2 := by
  obtain ⟨B,hB,hscale⟩ := scale_max hK hIn hl hp
  have hB₀ := zero_le_one.trans hB
  have hTwo : 2 ≤ 2*B := le_mul_of_one_le_right zero_le_two hB
  have hL : 0 ≤ 2*B := zero_le_two.trans hTwo
  obtain ⟨A,hA,hv⟩ := flight_grazing_scalar hK hConv hOpen hIn hs hL
  obtain ⟨S,hS,hσ⟩ := flight_grazing_scalar hK hConv hOpen hIn hr hL
  obtain ⟨P,hP,hplus⟩ := flight_grazing_scalar hK hConv hOpen hIn (hs.mul hl) hL
  obtain ⟨N,hN,hminus⟩ := flight_grazing_scalar hK hConv hOpen hIn
    (hs.div hl (fun q hq => (hp q hq).ne')) hL
  let R := max B (max A (max S (max P N)))
  have hBR : B ≤ R := le_max_left ..
  have hAR : A ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hSR : S ≤ R := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hPR : P ≤ R := (le_max_left ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hNR : N ≤ R := (le_max_right ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hR := hB₀.trans hBR
  have hR₂ : R ≤ 2*R := le_mul_of_one_le_left hR one_le_two
  refine ⟨2*R,hTwo.trans (mul_le_mul_of_nonneg_left hBR zero_le_two),?_⟩
  intro x a y r j h ha hr' hj hh hseg v σ l q m d ν
  have hx : (x,y) ∈ K := by simpa only [zero_smul,add_zero] using hseg 0 (left_mem_Icc.mpr hh.le)
  have he : l 0 = scale (x,y) := by simp [l]
  have hl₀ : 0 < l 0 := he.symm ▸ hp _ (hIn hx)
  have hsc := hscale (x,y) hx
  rw [← he] at hsc
  obtain ⟨hv₀,hv',_⟩ := hv ha (hr'.trans hTwo) hx
  obtain ⟨hσ₀,hσ',hσt⟩ := hσ ha (hj.trans hTwo) hx
  have hline : HasDerivAt (fun s : ℝ => (x+s • a,y)) (a,0) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x).prodMk (hasDerivAt_const 0 y)
  have hlAt := (hl.contDiffAt (hOpen.mem_nhds (hIn hx))).differentiableAt (by simp)
  have hd : HasDerivAt l (deriv l 0) 0 :=
    (hlAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).differentiableAt.hasDerivAt
  let p := fun t => v t * l t / l 0
  let n := fun t => (v t / l t) * l 0
  have hp' : |r / l 0| ≤ 2*B := by
    rw [div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr hl₀)]
    exact mul_le_mul hr' hsc.2.1 (inv_nonneg.mpr hl₀.le) zero_le_two
  have hn' : |r * l 0| ≤ 2*B := by
    rw [abs_mul,abs_of_pos hl₀]
    exact mul_le_mul hr' hsc.1 hl₀.le zero_le_two
  have hplus' := hplus ha hp' hx
  have hminus' := hminus ha hn' hx
  have hpEq : (fun t : ℝ => r / l 0 * (speed (x+t • a,y) * scale (x+t • a,y))) = p := by
    funext t
    dsimp only [p,v,l]
    ring
  have hnEq : (fun t : ℝ => r * l 0 * (speed (x+t • a,y) / scale (x+t • a,y))) = n := by
    funext t
    dsimp only [n,v,l]
    ring
  rw [hpEq] at hplus'
  simp only [Pi.div_apply] at hminus'
  rw [hnEq] at hminus'
  have hDer : deriv p 0 = deriv v 0 + ν :=
    (grazing_symbol_offDiagonal_derivative hv₀ hd hl₀).1.deriv
  have hν : |ν| ≤ 2*R := by
    rw [show ν = deriv p 0 - deriv v 0 by rw [hDer,add_sub_cancel_left],two_mul]
    exact (abs_sub _ _).trans (add_le_add (hplus'.2.1.trans hPR) (hv'.trans hAR))
  refine ⟨hl₀,hsc.2.2.1.trans (hBR.trans hR₂),hsc.2.2.2.trans (hBR.trans hR₂),
    hv₀.sub hσ₀,?_,hν,?_⟩
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hv'.trans hAR) (hσ'.trans hSR))
  apply flight_grazing_coefficients hh hR hl₀ hv₀ hd hσ₀
  intro f hf t ht
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  have enlarge {g : ℝ → ℝ} {D : ℝ} (hD : D ≤ R)
      (h : DifferentiableAt ℝ g t ∧ |deriv g t - deriv g 0| ≤ D*t) :
      DifferentiableAt ℝ g t ∧ |deriv g t - deriv g 0| ≤ R*t :=
    ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hD ht.1)⟩
  rcases hf with rfl|rfl|rfl
  · exact enlarge hPR (hplus'.2.2 _ ht.1 (hseg t ht))
  · exact enlarge hNR (hminus'.2.2 _ ht.1 (hseg t ht))
  · exact enlarge hSR (hσt _ ht.1 (hseg t ht))

end QG.Scalar.Fields
