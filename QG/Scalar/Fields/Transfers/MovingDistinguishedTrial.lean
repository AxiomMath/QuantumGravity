import QG.Scalar.Fields.Transfers.MovingDistinguishedBounded
import QG.Scalar.Fields.Transfers.MovingDistinguishedPhysical

/-! The bounded distinguished block with the two physical exterior
measurements in the trial wait. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private movingDistinguished_physical_support from QG.Scalar.Fields.Transfers.MovingDistinguishedPhysical
open private movingDistinguished_midpoint_measurable movingDistinguished_midpoint_majorized
  from QG.Scalar.Fields.Transfers.MovingDistinguishedMidpoint

variable {H : Hilbert} {d e : ℕ}

/-- The hard and soft additive measurements and their spectral
profiles at one endpoint of the divided row. -/
structure MovingDistinguishedGuard where
  hard : Space3 → ℝ
  soft : Space3 → ℝ
  hardMeas : Measurable hard
  softMeas : Measurable soft
  hardBound : ℝ
  softBound : ℝ
  hardLeg : ∀ k, hard k ∈ Set.Icc 0 hardBound
  softLeg : ∀ k, soft k ∈ Set.Icc 0 softBound
  hardCap : ℝ
  softCap : ℝ
  hardCap_nonneg : 0 ≤ hardCap
  softCap_nonneg : 0 ≤ softCap
  hardProfile : ℝ → ℂ
  softProfile : ℝ → ℂ
  hardNorm : ℝ
  hardNorm_nonneg : 0 ≤ hardNorm
  hardProfile_meas : Measurable hardProfile
  hardProfile_bound : ∀ x, ‖hardProfile x‖ ≤ hardNorm
  hardProfile_support : ∀ x, x ∉ Set.Icc 0 hardCap → hardProfile x = 0
  softProfile_borel : IsBoundedBorel softProfile
  softProfile_support : ∀ x, softCap < x → softProfile x = 0

namespace MovingDistinguishedGuard

/-- The bounded soft measurement in the original sector spectrum. -/
def softOp (G : MovingDistinguishedGuard) (S : Sectors H) : Op H :=
  ((sharpAdditiveObservable G.soft G.softMeas).spectral S).bounded G.softProfile

/-- The full endpoint preparation, without changing the physical
sector spectrum. -/
def prepare (G : MovingDistinguishedGuard) (S : Sectors H) : Op H :=
  (((sharpAdditiveObservable G.hard G.hardMeas).spectral S).bounded G.hardProfile).comp (G.softOp S)

/-- The one-sided price separates the sharp measured energy cap from
the local soft power and the sup norms of the bounded gates. -/
def price (G : MovingDistinguishedGuard) (S : Sectors H) (d : ℕ) : ℝ :=
  Real.sqrt (G.softCap^d * G.hardCap) * G.hardNorm * ‖G.softOp S‖

/-- The prepared endpoint gives a square-integrable weighted removed wave. -/
theorem endpoint_memLp (G : MovingDistinguishedGuard) (S : Sectors H) (u : H.E)
    (d n : ℕ) :
    MemLp (movingDistinguishedDividedWave (d := d) (n := n) G.hard G.soft
      (S.wave (1+(d+n)) (G.prepare S u))) 2
      ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))) := by
  have hProfile : IsBoundedBorel G.hardProfile :=
    ⟨G.hardProfile_meas,G.hardNorm,G.hardProfile_bound⟩
  exact (movingDistinguishedDivided_norm G.hardMeas G.softMeas G.hardLeg G.softLeg
    (S.valid (1+(d+n)) (G.prepare S u))
    (movingDistinguished_physical_support S G.hardMeas G.softMeas hProfile G.softProfile_borel
      G.softProfile_support u (1+(d+n)))).1

/-- Absolute convergence of the prepared matrix-element sum applies
to every kernel with an active square-integrable majorant. -/
theorem row_summable (G₁ G₂ : MovingDistinguishedGuard) (S : Sectors H)
    (u v : H.E)
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    {K : ∀ n, MovingDistinguishedKernel d e n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hK : ∀ n, AEStronglyMeasurable (K n)
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ n, ∀ᵐ p ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), ‖K n p‖ ≤ ‖D (p.1.1,p.2)‖) :
    Summable (fun n => movingDistinguishedDividedTerm S (G₁.prepare S u) (G₂.prepare S v)
      G₁.hard G₂.hard G₁.soft G₂.soft q K n) := by
  exact (movingDistinguished_physical_row_capped S u v
    G₁.hardMeas G₂.hardMeas G₁.softMeas G₂.softMeas G₁.hardLeg G₂.hardLeg G₁.softLeg G₂.softLeg
    G₁.softCap_nonneg G₂.softCap_nonneg G₁.hardCap_nonneg G₂.hardCap_nonneg
    G₁.hardNorm_nonneg G₂.hardNorm_nonneg G₁.hardProfile_meas G₂.hardProfile_meas
    G₁.hardProfile_bound G₂.hardProfile_bound G₁.hardProfile_support G₂.hardProfile_support
    G₁.softProfile_borel G₂.softProfile_borel G₁.softProfile_support G₂.softProfile_support
    hq hD hK hMajor).1.of_norm

end MovingDistinguishedGuard

/-- A kernel bounded by one active square-integrable majorant on
every spectator sector has the same two-ended operator price. -/
theorem movingDistinguished_capped_operator (S : Sectors H)
    (G₁ G₂ : MovingDistinguishedGuard)
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    {K : ∀ n, MovingDistinguishedKernel d e n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hK : ∀ n, AEStronglyMeasurable (K n)
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ n, ∀ᵐ p ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), ‖K n p‖ ≤ ‖D (p.1.1,p.2)‖) :
    let C := Real.sqrt (∫ p, ‖D p‖^2
      ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e))
    ∃ T : Op H, ‖T‖ ≤ C * G₁.price S d * G₂.price S e ∧
      ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
        (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft q K := by
  intro C
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hG₁ : 0 ≤ G₁.price S d :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) G₁.hardNorm_nonneg) (norm_nonneg _)
  have hG₂ : 0 ≤ G₂.price S e :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) G₂.hardNorm_nonneg) (norm_nonneg _)
  refine movingDistinguished_bounded_realization S (G₁.prepare S) (G₂.prepare S)
    G₁.hard G₂.hard G₁.soft G₂.soft hq hD hK hMajor
    (fun u n => G₁.endpoint_memLp S u d n) (fun v n => G₂.endpoint_memLp S v e n)
    (mul_nonneg (mul_nonneg hC hG₁) hG₂) ?_
  intro u v
  obtain ⟨hSum,hBound⟩ := movingDistinguished_physical_row_capped S u v
    G₁.hardMeas G₂.hardMeas G₁.softMeas G₂.softMeas G₁.hardLeg G₂.hardLeg G₁.softLeg G₂.softLeg
    G₁.softCap_nonneg G₂.softCap_nonneg G₁.hardCap_nonneg G₂.hardCap_nonneg
    G₁.hardNorm_nonneg G₂.hardNorm_nonneg G₁.hardProfile_meas G₂.hardProfile_meas
    G₁.hardProfile_bound G₂.hardProfile_bound G₁.hardProfile_support G₂.hardProfile_support
    G₁.softProfile_borel G₂.softProfile_borel G₁.softProfile_support G₂.softProfile_support
    hq hD hK hMajor
  refine ⟨hSum,hBound.trans ?_⟩
  change C * (Real.sqrt (G₁.softCap^d * G₁.hardCap) * G₁.hardNorm * ‖G₁.softOp S u‖ *
    (Real.sqrt (G₂.softCap^e * G₂.hardCap) * G₂.hardNorm * ‖G₂.softOp S v‖)) ≤ _
  have h₁ : Real.sqrt (G₁.softCap^d * G₁.hardCap) * G₁.hardNorm * ‖G₁.softOp S u‖
      ≤ G₁.price S d * ‖u‖ := by
    unfold MovingDistinguishedGuard.price
    rw [mul_assoc (Real.sqrt (G₁.softCap^d * G₁.hardCap) * G₁.hardNorm) ‖G₁.softOp S‖ ‖u‖]
    exact mul_le_mul_of_nonneg_left ((G₁.softOp S).le_opNorm u)
      (mul_nonneg (Real.sqrt_nonneg _) G₁.hardNorm_nonneg)
  have h₂ : Real.sqrt (G₂.softCap^e * G₂.hardCap) * G₂.hardNorm * ‖G₂.softOp S v‖
      ≤ G₂.price S e * ‖v‖ := by
    unfold MovingDistinguishedGuard.price
    rw [mul_assoc (Real.sqrt (G₂.softCap^e * G₂.hardCap) * G₂.hardNorm) ‖G₂.softOp S‖ ‖v‖]
    exact mul_le_mul_of_nonneg_left ((G₂.softOp S).le_opNorm v)
      (mul_nonneg (Real.sqrt_nonneg _) G₂.hardNorm_nonneg)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity [G₂.hardNorm_nonneg]) (by positivity)) hC).trans_eq (by ring)

/-- The two-ended physical midpoint block exists as a bounded operator
on the completed Fock space. The norm price is the product of the two
hard/soft prices times the active square-integrable majorant. -/
theorem movingDistinguished_trial_operator (S : Sectors H)
    (G₁ G₂ : MovingDistinguishedGuard) (h r : ℝ)
    {a l b : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ}
    (ha : Measurable a) (hl : Measurable l) (hb : Measurable b)
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ p k, ‖a (p,k)‖ ≤ ‖D p‖)
    (hLeft : ∀ p k, ‖l (p,k)‖ ≤ 1) (hRight : ∀ p k, ‖b (p,k)‖ ≤ 1) :
    let q := movingDistinguishedPhysicalTransfer (d := d) (e := e) h r
    let K := movingDistinguishedMidpointKernel q a l b
    let C := Real.sqrt (∫ p, ‖D p‖^2
      ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e))
    ∃ T : Op H, ‖T‖ ≤ C * G₁.price S d * G₂.price S e ∧
      ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
        (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft q K := by
  intro q K C
  have hq : Measurable q := movingDistinguishedPhysicalTransfer_measurable h r
  exact movingDistinguished_capped_operator S G₁ G₂ hq hD
    (fun n => (movingDistinguished_midpoint_measurable hq ha hl hb n).aestronglyMeasurable)
    (fun n => ae_of_all _ (movingDistinguished_midpoint_majorized q a l b hMajor hLeft hRight n))

end QG.Scalar.Fields
