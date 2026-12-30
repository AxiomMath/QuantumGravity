import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

/-! The first velocity estimate acts on the joint synthesis of the
installed endpoints through the same signed Einstein flow. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Boson Canonical Canonical.StationSources Canonical.BH.RegularFlow
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Fields DifferenceProof
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x}

def grazingEnergySynthesis (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) : Amp :=
  PilotSettings.synthesis (fun j => grazingAxisEnergy E K j false)
    (fun j => grazingAxisEnergy E K j true) v

theorem grazingEnergySynthesis_smooth (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) :
    SmoothEnergy (grazingEnergySynthesis E K v) := by
  have hx (j : Fin E.n) (slot : Bool) (m : ℕ) : X m (grazingAxisEnergy E K j slot) := by
    cases slot
    · exact x_smul _ (CarrierLabels.smoothLabels c ((E.tensor j, 0), 0) m)
    · exact x_smul _ (CarrierLabels.smoothLabels c (0, E.tensor j, 0) m)
  intro m
  exact (coordinates_sum Finset.univ
    (fun j => x_add (x_smul (v j false) (hx j false m)) (x_smul (v j true) (hx j true m)))).1

private theorem x_zero_iff (f : Amp) : X 0 f ↔ Amplitude f := by
  have he : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  rw [X, he]

private theorem synth_coordinates {ι : Type} [Fintype ι] {m : ℕ} (q p : ι → Amp)
    (v : ι → Bool → ℝ) (hq : ∀ j, X m (q j)) (hp : ∀ j, X m (p j)) :
    X m (PilotSettings.synthesis q p v) ∧
      coordinates m (PilotSettings.synthesis q p v) =
        ∑ j, (v j false • coordinates m (q j) + v j true • coordinates m (p j)) := by
  unfold PilotSettings.synthesis
  have h := coordinates_sum Finset.univ
    (fun j => x_add (x_smul (v j false) (hq j)) (x_smul (v j true) (hp j)))
  refine ⟨h.1, h.2.1.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [coordinates_add (x_smul (v j false) (hq j)) (x_smul (v j true) (hp j)),
    coordinates_smul _ (hq j), coordinates_smul _ (hp j)]

/-- The negative velocity of a synthesis is the synthesis of the literal
negative Hamiltonian test velocities, as Lebesgue amplitudes. -/
theorem grazingAxisRate_synthesis (F : EinsteinFlow c) (z : Label)
    (E : BumpFrame w) (K t : ℝ) (v : Fin E.n → Bool → ℝ)
    (hy : inBall F.gradient.radius (F.flow (energyData c z) t)) :
    (let G := grazingAxisRate F z E K t
     PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) =ᵐ[volume]
    -toAmp c (vectorField (F.gradient.linearization (F.flow (energyData c z) t)
      (grazingEnergySynthesis E K v))) := by
  let y := F.flow (energyData c z) t
  let L := F.gradient.linearization y
  let W (g : Amp) := -toAmp c (vectorField g)
  let A (j : Fin E.n) (s : Bool) := grazingAxisEnergy E K j s
  let vE := grazingEnergySynthesis E K v
  let D := fderiv ℝ (physicalRiesz ∘ F.gradient.load) (coordinates 2 y)
  let S := -(infraredGenerator c ∘L D)
  have hW (a : Amp) : Amplitude (W (L a)) := by
    exact amplitude_neg (infraredGenerator_apply (c := c) (F.gradient.linearization_X y a)).1
  have hcoord (a : Amp) : coordinates 0 (W (L a)) = S (coordinates 2 a) := by
    have h := infraredGenerator_apply (c := c) (F.gradient.linearization_X y a)
    rw [show W (L a) = (-1 : ℝ) • toAmp c (vectorField (L a)) by simp [W],
      coordinates_smul _ ((x_zero_iff _).mpr h.1), h.2,
      F.gradient.coordinates_linearization hy]
    simp [S, D, y]
  have hAxis (j : Fin E.n) (s : Bool) : X 2 (A j s) := by
    cases s
    · exact x_smul _ (CarrierLabels.smoothLabels c ((E.tensor j, 0), 0) 2)
    · exact x_smul _ (CarrierLabels.smoothLabels c (0, E.tensor j, 0) 2)
  have hs := synth_coordinates (fun j => W (L (A j false))) (fun j => W (L (A j true))) v
    (fun j => (x_zero_iff _).mpr (hW _)) (fun j => (x_zero_iff _).mpr (hW _))
  change _ =ᵐ[volume] W (L vE)
  apply Canonical.SmallBranch.ae_eq_of_coordinates_eq hs.1 ((x_zero_iff _).mpr (hW _))
  dsimp only [vE, grazingEnergySynthesis]
  rw [hs.2, hcoord, (synth_coordinates (fun j => A j false) (fun j => A j true)
    v (fun j => hAxis j false) (fun j => hAxis j true)).2]
  simp only [hcoord, map_sum, map_add, map_smul]

/-- The two joint energy bounds at orders zero and one transfer to the
actual first Hamiltonian velocity with one power of the same carrier.
The radius and constant are uniform over all signed closed waits. -/
theorem grazingAxisRate_bound_of_energySynthesis (F : EinsteinFlow c)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    ∃ δ₀ > 0, δ₀ ≤ F.size ∧ ∃ B ≥ 0,
      ∀ {x : Realized c} {w : Field x} (E : BumpFrame w) (z : Label) {δ K t : ℝ},
      δ ∈ Ioc 0 δ₀ → xNorm 6 (energyData c z) ≤ δ → |t| ≤ F.time / δ →
      0 ≤ K → ∀ (v : Fin E.n → Bool → ℝ),
      normAmp (grazingEnergySynthesis E K v) ≤ M₀ * Real.sqrt K * ‖grazingQuadratureVector v‖ →
      xNorm 1 (grazingEnergySynthesis E K v) ≤ M₁ * (K * Real.sqrt K) * ‖grazingQuadratureVector v‖ →
      let G := grazingAxisRate F z E K t
      normAmp (PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
        (B * K) * ‖grazingQuadratureVector v‖ := by
  obtain ⟨r, hr, hrG, hessianBound⟩ := pilotHessian_orderOne F.gradient
  obtain ⟨A, hA, hessian⟩ := hessianBound r hr.le
  have hg : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let δ₀ := min F.size (r / (2 * F.growth))
  have hδ₀ : 0 < δ₀ := lt_min F.sizes.1 (div_pos hr (by positivity))
  let B := Real.sqrt (c.hbar⁻¹ * ((A * M₀) * (4 * A * M₁)))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨δ₀, hδ₀, min_le_left .., B, hB, ?_⟩
  intro x w E z δ K t hδ hsize ht hK v h₀ h₁
  let y := F.flow (energyData c z) t
  let u := grazingEnergySynthesis E K v
  let g := F.gradient.linearization y u
  let V := ‖grazingQuadratureVector v‖
  have hz := CarrierLabels.smoothLabels c z
  have hd := F.dynamics hz hsize ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩
  have hyTime : t ∈ Icc (-(F.time / δ)) (F.time / δ) := abs_le.mp ht
  have hyS : SmoothEnergy y := (hd.1.2 t hyTime).2.1
  have hyg : F.growth * δ ≤ r / 2 := by
    have hδg := (le_div_iff₀ (show 0 < 2 * F.growth by positivity)).mp (hδ.2.trans (min_le_right ..))
    linarith
  have hy₆ : xNorm 6 y ≤ r / 2 := (hd.2.2 t ht).1.trans hyg
  have hy : inBall r y := ⟨hyS 2,
    ((lower_X (show 2 ≤ 6 by decide) (hyS 6)).2.trans hy₆).trans_lt (half_lt_self hr)⟩
  have hy₃ : xNorm 3 y ≤ r :=
    ((lower_X (show 3 ≤ 6 by decide) (hyS 6)).2.trans hy₆).trans (half_le_self hr.le)
  have h := hessian hy hyS hy₃ (grazingEnergySynthesis_smooth E K v)
  have hq : normAmp g ≤ A * (M₀ * Real.sqrt K * V) :=
    h.1.trans (mul_le_mul_of_nonneg_left h₀ hA.le)
  have hp : xNorm 1 g ≤ (4 * A) * (M₁ * (K * Real.sqrt K) * V) :=
    h.2.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hsq : normAmp (toAmp c (vectorField g)) ^ 2 ≤ ((B * K) * V) ^ 2 := by
    calc
      _ ≤ c.hbar⁻¹ * (normAmp g * xNorm 1 g) := pilotHamiltonianVelocity_sq
        (F.gradient.linearization_X y u)
      _ ≤ c.hbar⁻¹ * (A * (M₀ * Real.sqrt K * V) * ((4 * A) * (M₁ * (K * Real.sqrt K) * V))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hq hp (xNorm_nonneg _ _)
          (by dsimp [V]; positivity)) (inv_nonneg.mpr c.quantum.le)
      _ = _ := by
        calc
          _ = (c.hbar⁻¹ * ((A * M₀) * (4 * A * M₁))) * K * (Real.sqrt K) ^ 2 * V ^ 2 := by ring
          _ = _ := by
            dsimp only [B]
            rw [Real.sq_sqrt hK, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr c.quantum.le) (by positivity))]
            ring
  have ha := (infraredGenerator_apply (c := c) (F.gradient.linearization_X y u)).1
  dsimp only
  rw [normCongr (grazingAxisRate_synthesis F z E K t v ⟨hy.1, hy.2.trans_le hrG⟩),
    ← ampLp_norm (amplitude_neg ha), ampLp_neg ha, norm_neg, ampLp_norm ha]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

end QG.Scalar.Laboratory.NativePilotAdmission
