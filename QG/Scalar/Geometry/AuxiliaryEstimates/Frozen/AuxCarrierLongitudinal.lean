import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The two longitudinal characteristic rows of the actual divided
Einstein–scalar wave system. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Coefficient of the longitudinal derivative of the velocity. -/
def reducedLongitudinalVelocityCoeff (z : ReducedComponent → ℝ) : ℝ :=
  reducedPrincipal z 2 0

/-- Coefficient of the longitudinal derivative of the longitudinal gradient. -/
def reducedLongitudinalGradientCoeff (z : ReducedComponent → ℝ) : ℝ :=
  reducedPrincipal z 2 ((2 : Axis).succ)

/-- The remainder after extracting the longitudinal block. Gradient
compatibility puts every second derivative in this expression in a
transverse direction. -/
def reducedLongitudinalSource (c : Constants) (z : ReducedComponent → ℝ)
    (j : ReducedComponent) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ) : ℝ :=
  (∑ a ∈ Finset.univ.erase (2 : Axis), ∑ b, reducedPrincipal z a b * m a b) +
    (∑ a ∈ Finset.univ.erase (2 : Axis),
      reducedPrincipal z 2 a.succ * m a ((2 : Axis).succ)) +
    ∑ i, ∑ k, reducedQuadratic c z j i k * (w i * w k)

theorem reducedAcceleration_longitudinal (c : Constants) (z : ReducedComponent → ℝ)
    (j : ReducedComponent) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    (hm : ∀ a : Axis, m 2 a.succ = m a ((2 : Axis).succ)) :
    reducedAcceleration c z j w m =
      reducedLongitudinalVelocityCoeff z * m 2 0 +
        reducedLongitudinalGradientCoeff z * m 2 ((2 : Axis).succ) +
        reducedLongitudinalSource c z j w m := by
  have he :
      (∑ a ∈ Finset.univ.erase (2 : Axis), reducedPrincipal z 2 a.succ * m 2 a.succ) =
        ∑ a ∈ Finset.univ.erase (2 : Axis),
          reducedPrincipal z 2 a.succ * m a ((2 : Axis).succ) :=
    Finset.sum_congr rfl fun a _ => by rw [hm a]
  unfold reducedAcceleration reducedLongitudinalSource
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (2 : Axis)), Fin.sum_univ_succ,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (2 : Axis)), he]
  unfold reducedLongitudinalVelocityCoeff reducedLongitudinalGradientCoeff
  ring

private def reducedLongitudinalDiscriminant (z : ReducedComponent → ℝ) : ℝ :=
  reducedLongitudinalVelocityCoeff z ^ 2 + 4 * reducedLongitudinalGradientCoeff z

/-- Eigenvalues of the block on the right of the evolution. The transport
speed on the left of that equation is the negative of this eigenvalue. -/
def reducedLongitudinalEigenvalue (positive : Bool) (z : ReducedComponent → ℝ) : ℝ :=
  let d := Real.sqrt (reducedLongitudinalDiscriminant z)
  (reducedLongitudinalVelocityCoeff z + if positive then d else -d) / 2

/-- Apply the corresponding left eigenrow to `(v,G₃)`. -/
def reducedLongitudinalRow (positive : Bool) (z : ReducedComponent → ℝ) (v g : ℝ) : ℝ :=
  v + (reducedLongitudinalEigenvalue positive z - reducedLongitudinalVelocityCoeff z) * g

theorem reducedLongitudinalEigenvalue_flat (positive : Bool) :
    reducedLongitudinalEigenvalue positive 0 = if positive then 1 else -1 := by
  have ha : reducedLongitudinalVelocityCoeff 0 = 0 := by
    simp [reducedLongitudinalVelocityCoeff, reducedPrincipal_zero]
  have hb : reducedLongitudinalGradientCoeff 0 = 1 := by
    simp [reducedLongitudinalGradientCoeff, reducedPrincipal_zero]
  cases positive <;>
    norm_num [reducedLongitudinalEigenvalue, reducedLongitudinalDiscriminant, ha, hb,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem eventually_reducedLongitudinalGradientCoeff_ge :
    ∀ᶠ z in 𝓝 (0 : ReducedComponent → ℝ), (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff z := by
  have h : (1 / 2 : ℝ) < reducedLongitudinalGradientCoeff 0 := by
    simp [reducedLongitudinalGradientCoeff, reducedPrincipal_zero]
    norm_num
  have hc : ContinuousAt reducedLongitudinalGradientCoeff 0 :=
    (analyticAt_reducedPrincipal 2 ((2 : Axis).succ)).continuousAt
  filter_upwards [hc.eventually (Ioi_mem_nhds h)] with z hz
  exact (show (1 / 2 : ℝ) < reducedLongitudinalGradientCoeff z from hz).le

private theorem reducedLongitudinalEigenvalue_sq (positive : Bool) (z : ReducedComponent → ℝ)
    (hb : 0 ≤ reducedLongitudinalGradientCoeff z) :
    reducedLongitudinalEigenvalue positive z ^ 2 -
        reducedLongitudinalVelocityCoeff z * reducedLongitudinalEigenvalue positive z =
      reducedLongitudinalGradientCoeff z := by
  let a := reducedLongitudinalVelocityCoeff z
  let b := reducedLongitudinalGradientCoeff z
  let d := Real.sqrt (reducedLongitudinalDiscriminant z)
  have hd : d ^ 2 = a ^ 2 + 4 * b := Real.sq_sqrt (by dsimp [reducedLongitudinalDiscriminant]; positivity)
  cases positive <;> simp only [reducedLongitudinalEigenvalue, Bool.false_eq_true, ↓reduceIte]
  · change ((a + -d) / 2) ^ 2 - a * ((a + -d) / 2) = b
    nlinarith only [hd]
  · change ((a + d) / 2) ^ 2 - a * ((a + d) / 2) = b
    nlinarith only [hd]

theorem reducedLongitudinalRow_eigen (positive : Bool) (z : ReducedComponent → ℝ)
    (hb : 0 ≤ reducedLongitudinalGradientCoeff z) (v g : ℝ) :
    reducedLongitudinalRow positive z
      (reducedLongitudinalVelocityCoeff z * v + reducedLongitudinalGradientCoeff z * g) v =
    reducedLongitudinalEigenvalue positive z * reducedLongitudinalRow positive z v g := by
  have he := reducedLongitudinalEigenvalue_sq positive z hb
  unfold reducedLongitudinalRow
  rw [← he]
  ring

theorem reducedLongitudinalEigenvalue_gap (z : ReducedComponent → ℝ)
    (hb : (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff z) :
    1 ≤ reducedLongitudinalEigenvalue true z - reducedLongitudinalEigenvalue false z := by
  have hd : 1 ≤ Real.sqrt (reducedLongitudinalDiscriminant z) := by
    apply Real.le_sqrt_of_sq_le
    unfold reducedLongitudinalDiscriminant
    nlinarith only [hb, sq_nonneg (reducedLongitudinalVelocityCoeff z)]
  simp only [reducedLongitudinalEigenvalue, Bool.false_eq_true, ↓reduceIte]
  linarith only [hd]

theorem contDiffAt_reducedLongitudinalEigenvalue (positive : Bool) (k : ℕ) :
    ContDiffAt ℝ k (reducedLongitudinalEigenvalue positive) 0 := by
  have ha : ContDiffAt ℝ k reducedLongitudinalVelocityCoeff 0 :=
    (analyticAt_reducedPrincipal 2 0).contDiffAt
  have hb : ContDiffAt ℝ k reducedLongitudinalGradientCoeff 0 :=
    (analyticAt_reducedPrincipal 2 ((2 : Axis).succ)).contDiffAt
  have hD : ContDiffAt ℝ k reducedLongitudinalDiscriminant 0 :=
    (ha.pow 2).add (contDiffAt_const.mul hb)
  have hpos : 0 < reducedLongitudinalDiscriminant 0 := by
    have hb' : reducedLongitudinalGradientCoeff 0 = 1 :=
      by simp [reducedLongitudinalGradientCoeff, reducedPrincipal_zero]
    rw [reducedLongitudinalDiscriminant, hb']
    positivity
  have hd := hD.sqrt (ne_of_gt hpos)
  cases positive
  · change ContDiffAt ℝ k (fun z => (reducedLongitudinalVelocityCoeff z +
      -Real.sqrt (reducedLongitudinalDiscriminant z)) / 2) 0
    exact (ha.add hd.neg).div contDiffAt_const (by norm_num)
  · change ContDiffAt ℝ k (fun z => (reducedLongitudinalVelocityCoeff z +
      Real.sqrt (reducedLongitudinalDiscriminant z)) / 2) 0
    exact (ha.add hd).div contDiffAt_const (by norm_num)

/-- Recover the longitudinal gradient from the two characteristic rows,
with an inverse bounded by the reciprocal of the eigenvalue gap. -/
theorem reducedLongitudinalGradient_le_rows (z : ReducedComponent → ℝ)
    (hb : (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff z) (v g : ℝ) :
    |g| ≤ |reducedLongitudinalRow true z v g| + |reducedLongitudinalRow false z v g| := by
  have hd := reducedLongitudinalEigenvalue_gap z hb
  have he : reducedLongitudinalRow true z v g - reducedLongitudinalRow false z v g =
      (reducedLongitudinalEigenvalue true z - reducedLongitudinalEigenvalue false z) * g := by
    unfold reducedLongitudinalRow
    ring
  calc
    |g| ≤ (reducedLongitudinalEigenvalue true z - reducedLongitudinalEigenvalue false z) * |g| :=
      le_mul_of_one_le_left (abs_nonneg _) hd
    _ = |reducedLongitudinalRow true z v g - reducedLongitudinalRow false z v g| := by
      rw [he, abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hd)]
    _ ≤ _ := abs_sub _ _

/-- Along a curve of transport speed `-λ`, the differentiated
longitudinal derivatives cancel and the variable eigenrow costs its
first derivative along that same curve. -/
theorem hasDerivAt_reducedLongitudinalRow_along (positive : Bool)
    (z : ℝ → ReducedComponent → ℝ) (v g : ℝ → ℝ) (t dv dg R B' : ℝ)
    (hb : 0 ≤ reducedLongitudinalGradientCoeff (z t))
    (hB : HasDerivAt (fun τ => reducedLongitudinalEigenvalue positive (z τ) -
      reducedLongitudinalVelocityCoeff (z τ)) B' t)
    (hv : HasDerivAt v ((reducedLongitudinalVelocityCoeff (z t) -
      reducedLongitudinalEigenvalue positive (z t)) * dv +
      reducedLongitudinalGradientCoeff (z t) * dg + R) t)
    (hg : HasDerivAt g (dv - reducedLongitudinalEigenvalue positive (z t) * dg) t) :
    HasDerivAt (fun τ => reducedLongitudinalRow positive (z τ) (v τ) (g τ))
      (R + B' * g t) t := by
  have he := reducedLongitudinalEigenvalue_sq positive (z t) hb
  exact (hv.add (hB.mul hg)).congr_deriv (by linear_combination -dg * he)

/-- Integrating either characteristic row from any signed anchor gives
its initial rate plus the integral of the transverse source and the
first derivative of the eigenrow. -/
theorem reducedLongitudinalRow_along_eq_integral (positive : Bool)
    (z : ℝ → ReducedComponent → ℝ) (v g dv dg R B' : ℝ → ℝ) (a b : ℝ)
    (hb : ∀ t ∈ uIcc a b, 0 ≤ reducedLongitudinalGradientCoeff (z t))
    (hB : ∀ t ∈ uIcc a b, HasDerivAt (fun τ => reducedLongitudinalEigenvalue positive (z τ) -
      reducedLongitudinalVelocityCoeff (z τ)) (B' t) t)
    (hv : ∀ t ∈ uIcc a b, HasDerivAt v ((reducedLongitudinalVelocityCoeff (z t) -
      reducedLongitudinalEigenvalue positive (z t)) * dv t +
      reducedLongitudinalGradientCoeff (z t) * dg t + R t) t)
    (hg : ∀ t ∈ uIcc a b,
      HasDerivAt g (dv t - reducedLongitudinalEigenvalue positive (z t) * dg t) t)
    (hi : IntervalIntegrable (fun t => R t + B' t * g t) volume a b) :
    reducedLongitudinalRow positive (z b) (v b) (g b) =
      reducedLongitudinalRow positive (z a) (v a) (g a) + ∫ t in a..b, (R t + B' t * g t) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    hasDerivAt_reducedLongitudinalRow_along positive z v g t (dv t) (dg t) (R t) (B' t)
      (hb t ht) (hB t ht) (hv t ht) (hg t ht)) hi]
  ring

/-- The backward or forward characteristic through a given phase and
spatial point is defined on the entire prescribed slab, provided the
eigenvalue is bounded there and is uniformly Lipschitz along each
lifted line. The time anchor can be either endpoint or an interior date. -/
theorem exists_reducedLongitudinalCharacteristic (positive : Bool)
    (z : ℝ → ℝ → Space3 → ReducedComponent → ℝ) (Q θ : ℝ) (x : Space3)
    {l r t₀ : ℝ} (ht : t₀ ∈ Icc l r) {L K : ℝ≥0}
    (hLip : ∀ t ∈ Icc l r, LipschitzWith K (fun s : ℝ =>
      reducedLongitudinalEigenvalue positive (z t (θ + Q * s) (x + s • axis 2))))
    (hcont : ∀ s : ℝ, ContinuousOn (fun t =>
      reducedLongitudinalEigenvalue positive (z t (θ + Q * s) (x + s • axis 2))) (Icc l r))
    (hspeed : ∀ t ∈ Icc l r, ∀ s : ℝ,
      |reducedLongitudinalEigenvalue positive (z t (θ + Q * s) (x + s • axis 2))| ≤ L) :
    ∃ γ : ℝ → ℝ, γ t₀ = 0 ∧ ∀ t ∈ Icc l r,
      HasDerivWithinAt γ
        (-reducedLongitudinalEigenvalue positive (z t (θ + Q * γ t) (x + γ t • axis 2))) (Icc l r) t := by
  let tAnchor : Icc l r := ⟨t₀, ht⟩
  let speed (t s : ℝ) := -reducedLongitudinalEigenvalue positive (z t (θ + Q * s) (x + s • axis 2))
  let a : ℝ≥0 := ⟨L * max (r - t₀) (t₀ - l), mul_nonneg L.coe_nonneg
    ((sub_nonneg.mpr ht.2).trans (le_max_left _ _))⟩
  have hp : IsPicardLindelof speed tAnchor (0 : ℝ) a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht'
      exact ((hLip t ht').neg).lipschitzOnWith
    · intro s _
      exact (hcont s).neg
    · intro t ht' s _
      simpa [speed, Real.norm_eq_abs] using hspeed t ht' s
    · change (L : ℝ) * max (r - t₀) (t₀ - l) ≤ (L : ℝ) * max (r - t₀) (t₀ - l) - 0
      rw [sub_zero]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

end QG.Scalar.Geometry.AuxiliaryPrice
