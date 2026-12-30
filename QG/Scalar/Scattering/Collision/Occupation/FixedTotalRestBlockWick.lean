import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick

/-! The exact rest Wick expansion for an arbitrary active block. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private spectatorActiveShell_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
open private ordinaryJacobian_cancel ordinaryWickFactor from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" a "," b "," n "]" => fixedTotalSpectatorMeasure a b n (1,0)

/-- An individual term of the transported Wick block, including the two
spin transports and the reduced coarea factor. -/
def fixedTotalRestBlockWickTerm (M : BlockLaw) (a b n : ℕ)
    (u v : RestSum) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (P : Four) (z : SpectatorShells a b n) : ℂ :=
  conj (fixedTotalOccupationSumWave v (b+n) z.2 r) *
    ((invariantMass P ^ (a+b) : ℝ) : ℂ) *
    conj (fixedTotalSpinCoeff P z.2 r (appendSpins b n j k)) *
    M (2+a) (2+b) (shellAt (spectatorActiveShell a n z.1) (invariantMass P) P)
      (shellAt (spectatorActiveShell b n z.2) (invariantMass P) P) i j *
    fixedTotalSpinCoeff P z.1 l (appendSpins a n i k) *
    fixedTotalOccupationSumWave u (a+n) z.1 l

private theorem fixedTotalRestEntry_block_expansion (M : BlockLaw) (a b n : ℕ) (u v : RestSum) (i : Spins (2+a)) (j : Spins (2+b))
    (z : SpectatorShells a b n) {P : Four} (hP : P ∈ futureCone) :
    ((invariantMass P ^ (2*(a+b+n)) : ℝ) : ℂ) *
      fixedTotalRestEntry M P hP a b n u v i j z =
      ∑ k : Spins n, ∑ r : Spins (2+(b+n)), ∑ l : Spins (2+(a+n)),
        fixedTotalRestBlockWickTerm M a b n u v i j k l r P z := by
  let m := invariantMass P
  let jaco := ((m ^ (2*(a+b+n)) : ℝ) : ℂ)
  let U := (((m ^ (a+n))⁻¹ : ℝ) : ℂ)
  let V := (((m ^ (b+n))⁻¹ : ℝ) : ℂ)
  let scale := ((m ^ (a+b) : ℝ) : ℂ)
  have hcancel : jaco * V * U = scale := ordinaryJacobian_cancel hP a b n
  change jaco * fixedTotalRestEntry _ _ _ _ _ _ _ _ _ _ _ = _
  simp only [fixedTotalRestEntry, fixedTotalRestWave, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  let K := M (2+a) (2+b)
    (shellAt (spectatorActiveShell a n z.1) m P) (shellAt (spectatorActiveShell b n z.2) m P) i j
  let fu (l : Spins (2+(a+n))) := fixedTotalSpinCoeff P z.1 l (appendSpins a n i k) *
    fixedTotalOccupationSumWave u (a+n) z.1 l
  let fv (r : Spins (2+(b+n))) := conj (fixedTotalSpinCoeff P z.2 r (appendSpins b n j k)) *
    conj (fixedTotalOccupationSumWave v (b+n) z.2 r)
  rw [fixedTotalShellEquiv_apply, fixedTotalShellEquiv_apply,
    spectatorActiveShell_shellAt, spectatorActiveShell_shellAt]
  simp only [transport, map_sum, map_mul]
  change jaco * (V * (∑ r, fv r) * K * (U * (∑ l, fu l))) = _
  calc
    _ = (jaco*V*U) * ((∑ r, fv r) * K * (∑ l, fu l)) := by ring
    _ = _ := by
      rw [hcancel, Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro l _
      unfold fv fu K scale m fixedTotalRestBlockWickTerm
      ring

/-- Absolute integrability of the transported terms identifies their
finite spin sum with the exact physical Wick lift. -/
theorem fixedTotalLifted_eq_restBlockWickTerms (M : BlockLaw) (a b n : ℕ) (u v : RestSum) {P : Four} (hP : P ∈ futureCone)
    (hm : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hf : ∀ (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
      (r : Spins (2+(b+n))) (l : Spins (2+(a+n))),
      Integrable (fixedTotalRestBlockWickTerm M a b n u v i j k l r P) (μ[a,b,n])) :
    fixedTotalLifted M P a b n
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) =
    ordinaryWickFactor a b n *
      ∑ i : Spins (2+a), ∑ j : Spins (2+b), ∑ k : Spins n,
        ∑ r : Spins (2+(b+n)), ∑ l : Spins (2+(a+n)),
          ∫ z, fixedTotalRestBlockWickTerm M a b n u v i j k l r P z ∂μ[a,b,n] := by
  rw [fixedTotalLifted_eq_restEntry M P hP a b n u v
    hm]
  let jaco := ((invariantMass P ^ (2*(a+b+n)) : ℝ) : ℂ)
  let d := ordinaryWickFactor a b n
  let F (i j) := fixedTotalRestEntry M P hP a b n u v i j
  change jaco * d * (∑ i, ∑ j, ∫ z, F i j z ∂μ[a,b,n]) = _
  calc
    _ = d * ∑ i, ∑ j, ∫ z, jaco * F i j z ∂μ[a,b,n] := by
      simp only [integral_const_mul, ← Finset.mul_sum]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have he : (∫ z, jaco * F i j z ∂μ[a,b,n]) =
          ∫ z, ∑ k, ∑ r, ∑ l, fixedTotalRestBlockWickTerm M a b n u v i j k l r P z ∂μ[a,b,n] :=
        integral_congr_ae (Eventually.of_forall fun z =>
          fixedTotalRestEntry_block_expansion M a b n u v i j z hP)
      rw [he, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun l _ => hf i j k r l)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun l _ => hf i j k r l)]
      exact Finset.sum_congr rfl fun r _ => integral_finsetSum _ fun l _ => hf i j k r l

end QG.Scalar.Scattering
