import QG.Scalar.Fields.Flight.Time.FlightFrameTimeModes
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSumRate

/-! Rate bounds on the two carrier signs extend to finite tested modes under real-linear readings. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

local notation "Poly" => MvPolynomial Axis ℂ

variable {E F Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}
  {X : E → ℝ → Space3 → Space3 → FourierLp}
  {D : Set F} {q : Ξ → F} {R : Ξ → ℝ} {T : ℝ} {n : ℕ}

theorem FlightFrameTimeModes.rate (h : FlightFrameTimeModes K X)
    (hq : ∀ x, q x ∈ D) (hR : ∀ x, 1 ≤ R x) (hT : 0 < T)
    {l : Ξ → ℝ} (hl : ∀ x, 2 ≤ l x)
    {J : F × ℝ → E × Space3 × Space3}
    (hJ : ∀ t ∈ D ×ˢ Icc 0 T, ContDiffAt ℝ ∞ J t ∧ (J t).1 ∈ K)
    (Z : Ξ → ℝ → FourierLp → ℂ)
    (hadd : ∀ x t u v, Z x t (u+v) = Z x t u + Z x t v)
    (hsmul : ∀ x t (r : ℝ) u, Z x t (r • u) = (r:ℂ) * Z x t u)
    (hc : ∀ (z : ℂ) (P : Poly) (s : Bool),
      FlightFrameTimeRate D q R T n (fun x t =>
        let p := J (q x,t)
        Z x t (z • flightFrameTimeCarrier (l x) p.2.1 (if s then -p.2.2 else p.2.2) P))) :
    FlightFrameTimeRate D q R T n (fun x t =>
      let p := J (q x,t)
      Z x t (X p.1 (l x) p.2.1 p.2.2)) := by
  have hZero (x : Ξ) (t : ℝ) : Z x t 0 = 0 := by
    simpa only [zero_smul, Complex.ofReal_zero, zero_mul] using hsmul x t 0 0
  have hComplex (x : Ξ) (t : ℝ) (a z : ℂ) (u : FourierLp) :
      Z x t (z • a • u) =
        (a.re : ℂ) * Z x t (z • u) + (a.im : ℂ) * Z x t ((Complex.I * z) • u) := by
    have hCoeff (r : ℝ) (w : ℂ) : Z x t (((r : ℂ) * w) • u) = (r : ℂ) * Z x t (w • u) := by
      have hReal : r • (w • u) = (r : ℂ) • (w • u) :=
        RCLike.real_smul_eq_coe_smul (K := ℂ) r (w • u)
      rw [← smul_smul, ← hReal, hsmul]
    have hSplit : z * a = (a.re : ℂ) * z + (a.im : ℂ) * (Complex.I * z) := by
      conv_lhs => rw [← Complex.re_add_im a]
      ring
    rw [smul_smul, hSplit, add_smul, hadd, hCoeff, hCoeff]
  suffices hRate : ∀ z : ℂ, FlightFrameTimeRate D q R T n (fun x t =>
      let p := J (q x,t)
      Z x t (z • X p.1 (l x) p.2.1 p.2.2)) by
    simpa only [one_smul] using hRate 1
  induction h with
  | zero =>
    intro z
    have hConstant : FlightFrameTimeRate D q R T n (fun _ _ => 0) :=
      ⟨fun _ => continuousOn_const, fun _ _ _ => ⟨0, le_rfl, fun _ => by simp⟩⟩
    simpa only [Pi.zero_apply, smul_zero, hZero] using hConstant
  | forward P =>
    intro z
    simpa only [Bool.false_eq_true, ite_false] using hc z P false
  | backward P =>
    intro z
    exact hc z P true
  | add hX hY ihX ihY =>
    intro z
    simpa only [smul_add, hadd] using (ihX z).add (ihY z) hq hT
  | @width Y hY a C ha ih =>
    intro z
    have hC : 0 ≤ C := (norm_nonneg _).trans (ha 2 le_rfl)
    have hRe (x : Ξ) : ‖((a (l x)).re : ℂ)‖ ≤ C := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (ha (l x) (hl x))
    have hIm (x : Ξ) : ‖((a (l x)).im : ℂ)‖ ≤ C := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (ha (l x) (hl x))
    have hRealPart := (ih z).bounded_mul hR hC hRe
    have hImaginaryPart := (ih (Complex.I * z)).bounded_mul hR hC hIm
    simpa only [hComplex] using hRealPart.add hImaginaryPart hq hT
  | smooth hY a ha ih =>
    intro z
    have hSmooth (t : F × ℝ) (ht : t ∈ D ×ˢ Icc 0 T) :
        ContDiffAt ℝ ∞ (fun t => a (J t)) t :=
      (ha (J t) ⟨(hJ t ht).2, mem_univ _⟩).comp t (hJ t ht).1
    have hRe (t : F × ℝ) (ht : t ∈ D ×ˢ Icc 0 T) :
        ContDiffAt ℝ ∞ (fun t => ((a (J t)).re : ℂ)) t :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp t
        (Complex.reCLM.contDiff.contDiffAt.comp t (hSmooth t ht))
    have hIm (t : F × ℝ) (ht : t ∈ D ×ˢ Icc 0 T) :
        ContDiffAt ℝ ∞ (fun t => ((a (J t)).im : ℂ)) t :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp t
        (Complex.imCLM.contDiff.contDiffAt.comp t (hSmooth t ht))
    simpa only [hComplex] using ((ih z).mul hq hRe).add ((ih (Complex.I * z)).mul hq hIm) hq hT

end QG.Scalar.Fields
