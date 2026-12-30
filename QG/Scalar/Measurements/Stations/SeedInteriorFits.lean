import QG.Scalar.Measurements.Survey.Rim.SeedInteriorJets
import QG.Scalar.Measurements.Stations.MarkedFits

/-! The interior fit on the installed seed, retaining the direct mark estimates. -/

noncomputable section

open Set
open scoped ContDiff NNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H}

private theorem prior_positive_strength {θ : Param} (hθ : θ ∈ P.box) : 0 < θ.1 := by
  have hNorm : ‖θ - P.center‖ ≤ P.radius := by
    simpa only [Prior.box, Metric.mem_closedBall, dist_eq_norm] using hθ
  have hCoord : |θ.1 - P.center.1| ≤ ‖θ - P.center‖ := by
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using
      le_max_left ‖(θ - P.center).1‖ ‖(θ - P.center).2‖
  linarith [(abs_le.mp (hCoord.trans hNorm)).1, P.positive.2.1]

/-- The installed positive seed supplies the field inputs for interior
accuracy. The remaining geometric inputs are the uniform bounds on the
moving marked radii, affine clocks and charts. -/
theorem exists_fitsInterior_of_seed_marked_radius (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {V : Set Param} (hV : IsOpen V) (hBox : P.box ⊆ V)
    (hLabel : ∀ θ ∈ V, P.z θ = seedLabel c χ θ)
    {K : Set Four} (hK : interiorCompact P K) (j : ℕ) {τ : ℝ}
    (hSlab : ∀ θ ∈ P.box, (P.D θ).slab = Ioo (-τ) τ)
    {R k₀ : ℝ} {Lᵣ Lₐ L_q : ℝ≥0}
    (hR : ∀ θ : P.box, (P.D θ.val).rim ≤ R)
    (hRim : LipschitzOnWith Lᵣ (fun θ => (P.D θ).rim) P.box)
    (hk₀ : 0 < k₀)
    (hLower : ∀ θ : P.box, ∀ r ∈ Ioc 0 (P.D θ.val).rim, k₀ ≤ (P.D θ.val).k (0, r))
    (hAffine : LipschitzOnWith Lₐ (fun a : Param × ℝ => (P.D a.1).affine a.2) (priorRadiusPairs P))
    (hChart : LipschitzOnWith L_q (fun a : Param × ℝ => (P.D a.1).q (0, a.2)) (priorRadiusPairs P))
    (C : ℝ) :
    ∃ B₀ > (0 : ℝ), ∀ {N : ℕ} {L C' : ℝ} (T : PilotPlan w P N L C') (β : P.box)
      (σ : State x.H), C' ≤ C → Accuracy T β σ →
        fitsInterior T σ β K j (B₀ * (N : ℝ)^(-4 : ℤ)) := by
  let positiveV := V ∩ {θ : Param | 0 < θ.1}
  have hPositiveVOpen : IsOpen positiveV := hV.inter (isOpen_lt continuous_const continuous_fst)
  have hPositiveVBox : P.box ⊆ positiveV := fun _ hθ => ⟨hBox hθ, prior_positive_strength hθ⟩
  have hDates := interiorCompact_dates_of_signedSlab hK hSlab
  obtain ⟨hScalar, hMetric, hScalarParam, hMetricParam⟩ :=
    seed_interior_jet_inputs B hLift hRadius hPositiveVOpen hPositiveVBox (fun _ hθ => hθ.2)
      (fun θ hθ => hLabel θ hθ.1) hSlab hDates
  let U : Set Four := Ioo (-τ) τ ×ˢ univ
  exact exists_fitsInterior_of_marked_radius (U := U) (j := j) hK.1
    (isOpen_Ioo.prod isOpen_univ) (fun p hp => ⟨hDates p hp, mem_univ _⟩)
    (fun θ => (hScalar θ).of_le (by simp))
    (fun θ i k => (hMetric θ i k).of_le (by simp))
    (fun js _ => hScalarParam js) (fun js _ i k => hMetricParam js i k)
    hR hRim hk₀ hLower hAffine hChart C

end QG.Scalar.Measurements.Stations
