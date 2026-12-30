import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitIdentification
import QG.Scalar.Integration.SlowRows.RegisteredPhysicalCollision
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly
import QG.Witness.Continuum

/-! The unraised shell compression on physical energy cuts determines
   the generator of the original registered cut wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral Scattering
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {C : ℕ → Op x.H} {a ζ : ℝ}

/-- The physical time generator and the free spectral generator are related
   by the spectral map. The physical field map enters once more on a cut vector. -/
theorem rareReturn_registered_cut_graph_iff (v w : x.H.E) :
    Graph x.D.energy.operator (x.J v) (x.J w) ↔
      Graph x.F.energy.operator ((x.J.trans x.energyMap) v) ((x.J.trans x.energyMap) w) := by
  have hEnergy : Transported x.D.energy x.F.energy x.energyMap := by
    intro S hS z
    rw [x.C.energy S hS, x.F.totalEnergy S hS]
    exact x.Q.charges _ (measurable_fst hS) z
  exact transportGraph hEnergy freqMeas _ _

private theorem rareReturn_trial_graph_on_energy_cut
    (D : TrialShellBounds x.F.energy C a ζ) (n : ℕ) (v : x.H.E) :
    let P := x.F.energy.P (Iic (n : ℝ))
    let b := (n : ℝ) + 1
    Graph D.operator (P v) ((coarseFreeEnergy x b + D.compression (32*b)) (P v)) := by
  intro P b
  have hb : 0 < b := by dsimp [b]; positivity
  have hP : x.F.energy.P (Iio (2*b)) (P v) = P v := by
    change (x.F.energy.P (Iio (2*b)) * x.F.energy.P (Iic (n : ℝ))) v = _
    have hSubset : Iic (n : ℝ) ⊆ Iio (2*b) := by
      intro e he
      change e < 2*((n : ℝ)+1)
      exact (show e ≤ (n : ℝ) from he).trans_lt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iic,
      inter_eq_right.mpr hSubset]
  obtain ⟨hCore, hComp⟩ := shellSecondTrialColumns x D hb (P v) hP
  exact ⟨hCore.choose, by
    change x.F.energy.operator ⟨P v, hCore.choose⟩ + D.interaction ⟨P v, hCore.choose⟩ = _
    rw [hCore.choose_spec, ← hComp]
    rfl⟩

/-- Exact column agreement on the exhausting free physical cuts is equivalent to the full
readback. The output uses the scattering shell compression before either spectral
perturbation. -/
theorem rareReturn_registered_graph_iff_energy_cuts
    (D : TrialShellBounds x.F.energy C a ζ) :
    (∀ u : x.F.energy.operator.domain,
      let U := x.J.trans x.energyMap
      Graph x.F.energy.operator (U u) (U (D.operator u))) ↔
    (∀ (n : ℕ) (v : x.H.E),
      let P := x.F.energy.P (Iic (n : ℝ))
      let b := (n : ℝ) + 1
      Graph x.D.energy.operator (x.J (P v))
        (x.J ((coarseFreeEnergy x b + D.compression (32*b)) (P v)))) := by
  let U := x.J.trans x.energyMap
  constructor
  · intro h n v
    apply (rareReturn_registered_cut_graph_iff _ _).mpr
    obtain ⟨hm, he⟩ := rareReturn_trial_graph_on_energy_cut D n v
    exact he ▸ h ⟨_, hm⟩
  · intro h u
    let E := x.F.energy
    let P (n : ℕ) := E.P (Iic (n : ℝ))
    have hFree (n : ℕ) : Graph E.operator (P n u) (P n (E.operator u)) :=
      projectionGraph measurableSet_Iic freqMeas ⟨u.property, rfl⟩
    let uCut (n : ℕ) : E.operator.domain := ⟨P n u, (hFree n).choose⟩
    have hCut (n : ℕ) : E.operator (uCut n) = P n (E.operator u) := (hFree n).choose_spec
    have hIn : Tendsto (fun n => P n u) atTop (𝓝 (u : x.H.E)) := spectrum_Iic_tendsto E u
    have hFreeOut : Tendsto (fun n => E.operator (uCut n)) atTop (𝓝 (E.operator u)) := by
      simpa only [hCut] using spectrum_Iic_tendsto E (E.operator u)
    have hBound (n : ℕ) : ‖D.operator (uCut n) - D.operator u‖ ≤
        (1+ζ)*‖E.operator (uCut n) - E.operator u‖ := by
      let F : E.operator.domain →ₗ[ℂ] x.H.E := E.operator.toFun
      let T : E.operator.domain →ₗ[ℂ] x.H.E := D.operator.toFun
      have hNorm (w : E.operator.domain) : ‖T w‖ ≤ (1+ζ)*‖F w‖ := by
        have hRel : ‖T w - F w‖ ≤ ζ*‖F w‖ := D.operator_relative w
        calc
          ‖T w‖ = ‖(T w - F w) + F w‖ := by rw [sub_add_cancel]
          _ ≤ ‖T w - F w‖ + ‖F w‖ := norm_add_le _ _
          _ ≤ (1+ζ)*‖F w‖ := by linarith
      exact (show ‖T (uCut n) - T u‖ ≤ (1+ζ)*‖F (uCut n) - F u‖ by
        simpa only [map_sub] using hNorm (uCut n - u))
    have hOut : Tendsto (fun n => D.operator (uCut n)) atTop (𝓝 (D.operator u)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) hBound ?_
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hFreeOut).const_mul (1+ζ)
    have hOn (n : ℕ) : Graph E.operator (U (P n u)) (U (D.operator (uCut n))) := by
      have hPhysical := (rareReturn_registered_cut_graph_iff _ _).mp (h n u)
      have hExact := rareReturn_trial_graph_on_energy_cut D n (u : x.H.E)
      rw [← graphValue hExact (uCut n).property] at hPhysical
      exact hPhysical
    exact graphLimit (E.real id measurable_id).isClosed
      ((U.continuous.tendsto _).comp hIn) ((U.continuous.tendsto _).comp hOut)
      (Eventually.of_forall hOn)

private theorem rareReturn_energy_cut_mem_power (n : ℕ) (v : x.H.E) (q : ℝ) (hq : 0 ≤ q) :
    x.F.energy.P (Iic (n : ℝ)) v ∈ (x.F.energy.power q).domain := by
  let E := x.F.energy
  let u := E.P (Iic (n : ℝ)) v
  have hA : ∀ᵐ e ∂E.law u, e ∈ Iic (n : ℝ) := by
    apply ae_iff.mpr
    apply (lawZero E measurableSet_Iic.compl u).mpr
    change (E.P (Iic (n : ℝ))ᶜ * E.P (Iic (n : ℝ))) v = 0
    rw [← E.inter _ _ measurableSet_Iic.compl measurableSet_Iic, compl_inter_self]
    exact (lawZero E MeasurableSet.empty v).mp measure_empty
  obtain ⟨w, hw, _⟩ := graphOfDomination (powerMeas q) measurable_const
    (graphOne E u) (Real.rpow_nonneg (by positivity : 0 ≤ 1+(n : ℝ)) q) (by
      filter_upwards [hA, positiveAE (fockEnergy_nonnegative x.F) u] with e he he₀
      have he' : 0 ≤ 1+e := by positivity
      have hle : 1 + e ≤ 1 + (n : ℝ) := by linarith only [show e ≤ (n : ℝ) from he]
      change ‖powerSymbol q e‖ ≤ (1+(n : ℝ))^q * ‖(1 : ℂ)‖
      simpa only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he' q),
        norm_one, mul_one] using Real.rpow_le_rpow he' hle hq)
  exact hw.choose

/-- The original assignment gives domain membership on each bounded free
   energy cut. Only the value of the installed generator needs readback. -/
theorem rareReturn_registered_energy_cut_mem_domain (f : Factors x) (hf : Assigned x f)
    (n : ℕ) (v : x.H.E) :
    x.J (x.F.energy.P (Iic (n : ℝ)) v) ∈ x.D.energy.operator.domain := by
  let u := x.F.energy.P (Iic (n : ℝ)) v
  let U := x.J.trans x.energyMap
  obtain ⟨q, K, hq, _, hControl⟩ := hf.2.2.2.1 1 zero_le_one
  obtain ⟨w, hw, _⟩ := hControl ⟨u, rareReturn_energy_cut_mem_power n v q hq⟩
  have hw' : Graph x.F.energy.operator (U u) (w - U u) := by
    apply (powerOne x.F.energy _ _).mp
    simpa only [sub_add_cancel] using hw
  rw [← U.apply_symm_apply (w - U u)] at hw'
  exact ((rareReturn_registered_cut_graph_iff u _).mpr hw').choose

/-- With the assigned graph control, the sole bounded-cut readback is
   an equality of the generator values in the original field chart. -/
theorem rareReturn_registered_graph_iff_energy_cut_values
    (D : TrialShellBounds x.F.energy C a ζ) (f : Factors x) (hf : Assigned x f) :
    (∀ u : x.F.energy.operator.domain,
      let U := x.J.trans x.energyMap
      Graph x.F.energy.operator (U u) (U (D.operator u))) ↔
    (∀ (n : ℕ) (v : x.H.E),
      let u := x.F.energy.P (Iic (n : ℝ)) v
      let b := (n : ℝ) + 1
      x.D.energy.operator ⟨x.J u, rareReturn_registered_energy_cut_mem_domain f hf n v⟩ =
        x.J ((coarseFreeEnergy x b + D.compression (32*b)) u)) := by
  rw [rareReturn_registered_graph_iff_energy_cuts D]
  constructor
  · intro h n v
    exact graphValue (h n v) (rareReturn_registered_energy_cut_mem_domain f hf n v)
  · intro h n v
    exact ⟨rareReturn_registered_energy_cut_mem_domain f hf n v, h n v⟩

/-- The exact column identity gives the original signed wait, including
   the time normalization used by the closing history. -/
theorem rareReturn_registered_wait_of_energy_cuts
    (D : TrialShellBounds x.F.energy C a ζ) {X : Spectrum x.H} (hX : X.operator = D.operator)
    (hRead : ∀ (n : ℕ) (v : x.H.E),
      let P := x.F.energy.P (Iic (n : ℝ))
      let b := (n : ℝ) + 1
      Graph x.D.energy.operator (x.J (P v))
        (x.J ((coarseFreeEnergy x b + D.compression (32*b)) (P v)))) :
    ∀ t v, x.cutWait t v = (movingOrderedFreeGroup X).U (-t/c.hbar) v := by
  intro t v
  change x.J.symm (x.wait t (x.J v)) = _
  rw [response_cut_wait_spectral]
  exact rareReturn_incident_registered_wait_of_graph D hX
    ((rareReturn_registered_graph_iff_energy_cuts D).mpr hRead) t v

/-- Use the transported actual resolution as the Stone spectrum. Once the
   finite values agree, self-adjointness gives equality of the two maximal
   operators and the registered signed spectral group. -/
theorem exists_rareReturn_registered_spectrum_of_energy_cut_values
    (D : TrialShellBounds x.F.energy C a ζ) (hζ : ζ < 1) (f : Factors x) (hf : Assigned x f)
    (hRead : ∀ (n : ℕ) (v : x.H.E),
      let u := x.F.energy.P (Iic (n : ℝ)) v
      let b := (n : ℝ) + 1
      x.D.energy.operator ⟨x.J u, rareReturn_registered_energy_cut_mem_domain f hf n v⟩ =
        x.J ((coarseFreeEnergy x b + D.compression (32*b)) u)) :
    ∃ X : Spectrum x.H, X.operator = D.operator ∧
      ∀ t v, let U := x.J.trans x.energyMap
        U.symm (x.F.free t (U v)) = (movingOrderedFreeGroup X).U (-t/c.hbar) v := by
  let U := x.J.trans x.energyMap
  let X : Spectrum x.H := (Witness.carriedPVM U.symm x.F.energy).spectral
  have hSpectral (v w : x.H.E) : Graph X.operator v w ↔
      Graph x.F.energy.operator (U v) (U w) := by
    change Graph (X.mult freq) v w ↔ Graph (x.F.energy.mult freq) (U v) (U w)
    simpa only [X, LinearIsometryEquiv.symm_symm] using
      transportGraph (transportSymm (Witness.carried U.symm x.F.energy)) freqMeas v w
  have hGraph := (rareReturn_registered_graph_iff_energy_cut_values D f hf).mpr hRead
  have hSub (v w : x.H.E) (h : Graph D.operator v w) : Graph X.operator v w := by
    obtain ⟨hv, rfl⟩ := h
    exact (hSpectral _ _).mpr (hGraph ⟨v, hv⟩)
  have hX : X.operator = D.operator := by
    apply graphExt
    intro v w
    refine ⟨fun hv => (selfAdjointGraph (D.operator_selfAdjoint hζ) v w).mpr ?_, hSub v w⟩
    intro z y hy
    exact symmetricPair (symmetricOfSelfAdjoint (X.real id measurable_id)) hv (hSub z y hy)
  exact ⟨X, hX, rareReturn_incident_registered_wait_of_graph D hX hGraph⟩

/-- Specialize the readback to the literal guarded ordinary term plus the measured
collision, at its physical energy scale. The coefficients are exactly the ones used for the
signed occupation-row assembly. -/
theorem exists_rareReturn_registered_physicalCollision_spectrum_of_energy_cut_values
    {M : Canonical.RadialDelay.UpperMesh} {d : Canonical.RadialDelay.Design c M} {onset : ℕ}
    (R : Canonical.CellRegion.Data x d.windows a onset) {zeta : ℝ → ℝ} (hzeta : Measurable zeta)
    (Q : ∀ i, QG.Scalar.Integration.RegisteredPhysicalCollisionStage d i) (A : ℕ → MovingOrderedWaitShell x.H)
    (D : TrialShellBounds x.F.energy
      (fun i => ((Q i).installed R hzeta (A i)).interaction (Canonical.CellRegion.scale i))
      (c.mass*a) ζ) (hζ : ζ < 1) (f : Factors x) (hf : Assigned x f)
    (hRead : ∀ (n : ℕ) (v : x.H.E),
      let u := x.F.energy.P (Iic (n : ℝ)) v
      let b := (n : ℝ) + 1
      x.D.energy.operator ⟨x.J u, rareReturn_registered_energy_cut_mem_domain f hf n v⟩ =
        x.J ((coarseFreeEnergy x b + D.compression (32*b)) u)) :
    ∃ X : Spectrum x.H, X.operator = D.operator ∧
      ∀ t v, let U := x.J.trans x.energyMap
        U.symm (x.F.free t (U v)) = (movingOrderedFreeGroup X).U (-t/c.hbar) v :=
  exists_rareReturn_registered_spectrum_of_energy_cut_values D hζ f hf hRead

end QG.Scalar.Fields
