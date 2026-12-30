import QG.Scalar.Scattering.DatedPackets.DatedFlightInputs
import QG.Scalar.Scattering.DatedPackets.DatedFlightBall
import QG.Scalar.Scattering.DatedPackets.DatedFlightCompression
import QG.Scalar.Scattering.DatedPackets.DatedFlightRescale
import QG.Scalar.Scattering.DatedPackets.DatedFlightUniform

/-! Uniform powers of the low scale for the actual shear coefficients.
Rescale once on all the incident first legs, including adjoints. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

namespace DatedFlightColumns

private theorem rescale (D : DatedFlightColumns z S T j)
    {V : Op x.H} (D' : DatedFlightColumns z S V j) (hF : x.F = S.fock c.hbar)
    {R a : ℝ} (h : ∀ r, boundedEnergy x (c.hbar * R) r →
      orderedOpening S T r = (a : ℂ) • orderedOpening S V r ∧
      ∀ y, (orderedOpening S T).adjoint (orderedPure r y) =
        (a : ℂ) • (orderedOpening S V).adjoint (orderedPure r y))
    (k : ℕ) (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ R) :
    D.C k t u = (a : ℂ)^k • D'.C k t u := by
  apply sub_eq_zero.mp
  refine datedFlight_vanish_ball (fun v => D.C k t v - (a : ℂ)^k • D'.C k t v)
    (B := D.price k + ‖(a : ℂ)^k‖ * D'.price k) ?_ ?_ ?_ hu hs
  · intro v hv
    rw [add_mul, mul_assoc]
    refine (norm_sub_le _ _).trans (add_le_add (D.bound k t v hv) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (D'.bound k t v hv) (norm_nonneg _)
  · intro v d hv hd b
    rw [D.linear k t v d hv hd b, D'.linear k t v d hv hd b, smul_add, smul_sub,
      smul_comm ((a : ℂ)^k) b]
    abel
  · intro g hg hb
    let q := fun i => freeFlight t (z.undo (j i) (g i))
    have he := fun i => h _ (datedFlight_inputs z S hF (j i) t (hg i) (hb i)).2
    have hscale := datedFlightWeight_rescale S T V (2*n+6)
      (fun i => p.single (q i)) (fun i => markComplex (j i) (orderedShift S) (q i)) a
      (fun i => (he i).1) (fun i => (he i).2) Finset.univ k
    rw [D.product k t g hg, D'.product k t g hg, sub_eq_zero]
    unfold datedFlightProduct
    dsimp only
    rw [hscale, smul_comm]

/-- The degree-k weight costs at most k powers of the enlarged radius
on the original ball, uniformly in the date and all ordered packets. -/
theorem cost (D : DatedFlightColumns z S T j) (hT : OrderedVertex S A T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
        ‖D.C k t u‖ ≤ (L ^ (-1+ε))^k * (K * normSector (cartesian c u)) := by
  obtain ⟨K,hK,hbound⟩ := datedFlight_uniform z S hF j k
  refine ⟨K,hK,?_⟩
  filter_upwards [datedFlight_compression p hT B hF hε,
    eventually_gt_atTop (0 : ℝ)] with L hc hL t u hu hs
  obtain ⟨V,hV,he⟩ := hc
  obtain ⟨D'⟩ := datedFlight_columns z S V hF j
  rw [D.rescale D' hF he k t hu hs, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
  exact mul_le_mul_of_nonneg_left (hbound V hV D' t u hu) (by positivity)

end DatedFlightColumns

end QG.Scalar.Scattering
