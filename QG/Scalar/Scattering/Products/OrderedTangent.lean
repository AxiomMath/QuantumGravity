import QG.Boson.Characteristics
import QG.Boson.Joint
import QG.Scalar.Fields.Operators.Ordinary
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The strong tangent to an exponential vector along a real configuration line. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

/-- The real configuration line has a strong tangent with the differentiated coherent kernel. -/
theorem orderedTangent {H : Hilbert} (S : Sectors H) (u h : realFrameSpace) :
    ∃ w : H.E, HasDerivAt (fun t : ℝ => S.expVec (configuration (u+t • h))) w 0 ∧
      ∀ v : realFrameSpace, ⟪w, S.expVec (configuration v)⟫_ℂ =
        (⟪h, v⟫_ℝ : ℂ) * Complex.exp (⟪u, v⟫_ℝ : ℂ) := by
  obtain ⟨A, hStone⟩ := stone_exists (fun t : ℝ => S.M (t • h))
    (fun s t v => by rw [S.M_add, add_smul])
    (fun v => (S.M_continuous v).comp (continuous_id.smul continuous_const))
  have hLine (t : ℝ) : S.M (t • h) = S.displacement (t • configuration h) :=
    S.displacement_congr (config_valid _) (amplitude_smul (t : ℂ) (config_valid h)) (config_smul t h)
  have hOrdinary : Stone A (fun t => S.displacement (t • configuration h)) := by
    simpa only [hLine] using hStone
  obtain ⟨y, hy, _⟩ := ordinary_graph S (config_valid h) (config_valid u) hOrdinary
  have hOrbit := (hOrdinary.2 (S.expVec (configuration u)) y).mpr hy
  let p (t : ℝ) := (t : ℂ)^2 * (⟪h, h⟫_ℝ : ℂ) / 2 + (t : ℂ) * (⟪h, u⟫_ℝ : ℂ)
  have hShift (t : ℝ) : S.expVec (configuration (u+t • h)) =
      Complex.exp (p t) • S.displacement (t • configuration h) (S.expVec (configuration u)) := by
    have ht := amplitude_smul (t : ℂ) (config_valid h)
    have hConfig : configuration (u+t • h) =ᵐ[MeasureTheory.volume]
        (t : ℂ) • configuration h + configuration u := by
      rw [add_comm u]
      exact (config_add (t • h) u).trans ((config_smul t h).add Filter.EventuallyEq.rfl)
    have hInv : Complex.exp (p t) * shiftCoeff ((t : ℂ) • configuration h) (configuration u) = 1 := by
      rw [shiftCoeff, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      simp only [p, pair_smul_left, pair_smul_right, Complex.conj_ofReal, config_pair]
      ring
    change _ = Complex.exp (p t) • S.displacement ((t : ℂ) • configuration h)
      (S.expVec (configuration u))
    rw [S.expVec_congr (config_valid _) (amplitude_add ht (config_valid u)) hConfig,
      S.ordinary ht (config_valid u), smul_smul, hInv, one_smul]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hPhase : HasDerivAt (fun t => Complex.exp (p t)) (⟪h, u⟫_ℝ : ℂ) 0 := by
    have hp := (((ht.pow 2).mul_const (⟪h, h⟫_ℝ : ℂ)).div_const 2).add
      (ht.mul_const (⟪h, u⟫_ℝ : ℂ))
    simpa [p] using hp.cexp
  let w := Complex.I • y + (⟪h, u⟫_ℝ : ℂ) • S.expVec (configuration u)
  have hTangent : HasDerivAt (fun t : ℝ => S.expVec (configuration (u+t • h))) w 0 := by
    have hp := hPhase.smul hOrbit
    change HasDerivAt (fun t : ℝ => Complex.exp (p t) •
      S.displacement (t • configuration h) (S.expVec (configuration u)))
      (Complex.exp (p 0) • (Complex.I • y) +
        (⟪h, u⟫_ℝ : ℂ) • S.displacement ((0 : ℝ) • configuration h)
          (S.expVec (configuration u))) 0 at hp
    have hp0 : Complex.exp (p 0) = 1 := by simp [p]
    simp only [← hShift, hp0, one_smul, zero_smul, S.displacement_zero] at hp
    exact hp
  refine ⟨w, hTangent, fun v => ?_⟩
  have hPair (t : ℝ) :
      ⟪S.expVec (configuration (u+t • h)), S.expVec (configuration v)⟫_ℂ =
        Complex.exp ((t : ℂ) * (⟪h, v⟫_ℝ : ℂ) + (⟪u, v⟫_ℝ : ℂ)) := by
    have hLinear : ⟪u+t • h, v⟫_ℝ = t * ⟪h, v⟫_ℝ + ⟪u, v⟫_ℝ := calc
      _ = ⟪u, v⟫_ℝ + ⟪t • h, v⟫_ℝ := inner_add_left u (t • h) v
      _ = _ := (congrArg (⟪u, v⟫_ℝ + ·) (real_inner_smul_left h v t)).trans (add_comm _ _)
    rw [S.coherent_pair (config_valid _) (config_valid v), config_pair]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul] using
      congrArg (fun x : ℝ => Complex.exp (x : ℂ)) hLinear
  have hScalar : HasDerivAt (fun t : ℝ =>
      ⟪S.expVec (configuration (u+t • h)), S.expVec (configuration v)⟫_ℂ)
      ((⟪h, v⟫_ℝ : ℂ) * Complex.exp (⟪u, v⟫_ℝ : ℂ)) 0 := by
    simp_rw [hPair]
    rw [mul_comm (⟪h, v⟫_ℝ : ℂ)]
    simpa only [Complex.ofReal_zero, zero_mul, zero_add, one_mul] using
      ((ht.mul_const (⟪h, v⟫_ℝ : ℂ)).add_const (⟪u, v⟫_ℝ : ℂ)).cexp
  have hInner := hTangent.inner ℂ (hasDerivAt_const (0 : ℝ) (S.expVec (configuration v)))
  simpa only [inner_zero_right, zero_add] using hInner.unique hScalar

end QG.Scalar.Scattering
