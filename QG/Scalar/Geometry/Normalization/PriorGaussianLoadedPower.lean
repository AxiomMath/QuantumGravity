import QG.Scalar.Geometry.Normalization.RecenterWeighted
import QG.Scalar.Geometry.Flow.CutAmplitudeEnergyGraph
import QG.Scalar.Geometry.Normalization.PriorGaussianPreparedCarrierPowerGraphs
import QG.Canonical.FactorBounds
import QG.Boson.Vacuum
import QG.Spectral.Atoms
import QG.Scalar.Geometry.Normalization.PriorGaussianLoadedEnergy

/-! Free-energy graphs of the full ordered calibration load. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition Spectral

variable {c : Constants} {x : Realized c}

private theorem applyGraphControl {H : Hilbert} {A : Spectrum H} {U : Unitary H H}
    (hU : GraphControl A U) (v : ℕ → H.E)
    (hv : ∀ p ≥ (0 : ℝ), ∃ y : ℕ → H.E, (∀ i, Graph (A.power p) (v i) (y i)) ∧
      Summable (fun i => ‖y i‖ ^ 2))
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ z : ℕ → H.E, (∀ i, Graph (A.power p) (U (v i)) (z i)) ∧
      Summable (fun i => ‖z i‖ ^ 2) := by
  obtain ⟨q, C, hq, hC, h⟩ := hU p hp
  obtain ⟨y, hy, hSum⟩ := hv q hq
  have hGraph (i : ℕ) : ∃ z, Graph (A.power p) (U (v i)) z ∧ ‖z‖ ≤ C * ‖y i‖ := by
    obtain ⟨z, hz, hzNorm⟩ := h ⟨v i, (hy i).choose⟩
    rw [graphValue (hy i) _] at hzNorm
    exact ⟨z, hz, hzNorm⟩
  choose z hz hzNorm using hGraph
  refine ⟨z, hz, Summable.of_nonneg_of_le (fun i => sq_nonneg ‖z i‖) (fun i => ?_)
    (hSum.mul_left (C ^ 2))⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hzNorm i) 2

set_option maxHeartbeats 1000000 in
private theorem loadOrder_graphControl {f : Factors x} (hAssigned : Assigned x f)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    {R : ℝ} (hL : 0 < length c R) {y s b : Amp} (hs : recentered D x R s)
    (hy : Amplitude (R • dilate (length c R) (toAmp units y)))
    (hb : Amplitude (dilate (length c R) (R⁻¹ • b)))
    (hyWeight : ∀ m : ℕ,
      Amplitude (weightAmp (labelWeight m) (R • dilate (length c R) (toAmp units y))))
    (hbWeight : ∀ m : ℕ,
      Amplitude (weightAmp (labelWeight m) (dilate (length c R) (R⁻¹ • b)))) :
    GraphControl x.F.energy ((loadOrder w R y s b).trans x.energyMap) := by
  let L := length c R
  let Y : Amp := R • dilate L (toAmp units y)
  let V : Amp := dilate L (R⁻¹ • b)
  let J := x.J.trans x.energyMap
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hS : x.F.D (dilate L s) = E.W S B (dilate L s) := by
    ext u
    rw [E.W_apply, recentered_shift_zero D hL hs, E.twist_zero]
    rw [hF]
    rfl
  have hLoad : (loadOrder w R y s b).trans x.energyMap =
      (((x.F.D (dilate L s)).trans (E.W S B Y)).trans (E.W S B V)).trans J := by
    ext u
    simp only [loadOrder, LinearIsometryEquiv.trans_apply, L, Y, V, J]
    rw [Fields.field_action x E S B hx w hy, Fields.field_action x E S B hx w hb]
  have hsGraph : GraphControl x.F.energy (x.F.D (dilate L s)) := by
    rw [hS, hF]
    exact cutAmplitude_energy_graphControl E S B (dilate_valid hL hs.1)
      (recentered_weighted D hL hs)
  have hyGraph : GraphControl x.F.energy (E.W S B Y) := by
    rw [hF]
    exact cutAmplitude_energy_graphControl E S B hy hyWeight
  have hbGraph : GraphControl x.F.energy (E.W S B V) := by
    rw [hF]
    exact cutAmplitude_energy_graphControl E S B hb hbWeight
  rw [hLoad]
  exact Canonical.graphControl_trans (Canonical.graphControl_trans
    (Canonical.graphControl_trans hsGraph hyGraph) hbGraph) hAssigned.2.2.2.1

/-- A fixed-scale bound on the exact fully loaded columns. The two given
physical field amplitudes have their label weights at the tested scale. -/
theorem loaded_power_columns {f : Factors x} (hAssigned : Assigned x f)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    {R : ℝ} (hL : 0 < length c R) {y s b : Amp} (hs : recentered D x R s)
    (hy : Amplitude (R • dilate (length c R) (toAmp units y)))
    (hb : Amplitude (dilate (length c R) (R⁻¹ • b)))
    (hyWeight : ∀ m : ℕ,
      Amplitude (weightAmp (labelWeight m) (R • dilate (length c R) (toAmp units y))))
    (hbWeight : ∀ m : ℕ,
      Amplitude (weightAmp (labelWeight m) (dilate (length c R) (R⁻¹ • b))))
    (ρ : State x.H)
    (hρ : ∀ p ≥ (0 : ℝ), ∃ y : ℕ → x.H.E,
      (∀ i, Graph (x.F.energy.power p) (ρ.vec i) (y i)) ∧ Summable (fun i => ‖y i‖ ^ 2))
    (q : ℝ) (hq : 0 ≤ q) :
    ∃ z : ℕ → x.H.E, (∀ i, Graph (x.F.energy.power q)
      (x.energyMap (loadOrder w R y s b (ρ.vec i))) (z i)) ∧
      Summable (fun i => ‖z i‖ ^ 2) :=
  applyGraphControl (loadOrder_graphControl hAssigned E S B hx w D hL hs hy hb hyWeight hbWeight)
    ρ.vec hρ q hq

/-- Square summability in the shifted half-power graph gives the true
first moment of the physical law. -/
theorem loaded_integrable_of_power_columns (w : Field x) (ρ σ : State x.H)
    (R : ℝ) (y s b : Amp) (hσ : ∀ i, σ.vec i = loadOrder w R y s b (ρ.vec i))
    (z : ℕ → x.H.E)
    (hz : ∀ i, Graph (x.F.energy.power (1 / 2))
      (x.energyMap (loadOrder w R y s b (ρ.vec i))) (z i))
    (hSum : Summable (fun i => ‖z i‖ ^ 2)) : Integrable id (moments σ x.D.energy) := by
  have hp : x.F.energy.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  have hd (i : ℕ) : x.energyMap (loadOrder w R y s b (ρ.vec i)) ∈ x.F.energy.root.domain :=
    halfPowerDomain hp ▸ (hz i).choose
  let u (i : ℕ) := x.F.energy.root ⟨_, hd i⟩
  have hu (i : ℕ) : Graph x.F.energy.root
      (x.energyMap (loadOrder w R y s b (ρ.vec i))) (u i) := ⟨hd i, rfl⟩
  apply (loaded_energy_integrability_iff w ρ R y s b σ hσ).mpr
  refine ⟨u, hu, Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hSum⟩
  rw [halfPowerNorm hp (hu i) (hz i)]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem assigned_vacuum {f : Factors x} (hAssigned : Assigned x f) :
    x.J x.o = x.o := by
  have hFix (U : Unitary x.H x.H)
      (hU : U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding,
        f.clockRotation, f.occupied, f.emission]) : U x.o = x.o := by
    change U x.C.D.S.vacuum = x.C.D.S.vacuum
    rw [x.Q.vacuum]
    exact (f.symmetries U hU).1
  have hClock : f.clockRotation.symm x.o = x.o :=
    f.clockRotation.symm_apply_eq.mpr (hFix f.clockRotation (by simp)).symm
  rw [hAssigned.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply,
    hFix f.emission (by simp), hFix f.occupied (by simp), hClock, hFix f.binding (by simp),
    hFix f.placement (by simp), hFix f.regular (by simp), hFix f.particle (by simp)]

/-- The actual fresh state has a physical square-root graph on the same
weighted macroscopic input as the ordered preparation. -/
theorem fresh_root_of_labelWeights {f : Factors x} (hAssigned : Assigned x f)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) (R : ℝ) {y : Amp}
    (hy : Amplitude (R • dilate (length c R) (toAmp units y)))
    (hyWeight : ∀ m : ℕ,
      Amplitude (weightAmp (labelWeight m) (R • dilate (length c R) (toAmp units y)))) :
    fresh w R y ∈ x.D.energy.root.domain := by
  let F : Amp := R • dilate (length c R) (toAmp units y)
  have hEnergy : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hCut : GraphControl x.F.energy (E.W S B F) := by
    rw [hEnergy]
    exact cutAmplitude_energy_graphControl E S B hy hyWeight
  obtain ⟨q, C, _, _, h⟩ := Canonical.graphControl_trans hCut hAssigned.2.2.2.1
    (1 / 2) (by norm_num)
  have hVac : Graph (x.F.energy.power q) x.o x.o := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    apply (graphCongr x.F.energy (powerMeas q) bbOne.1 ?_).mpr (graphOne _ _)
    have h0 : Graph x.F.energy.operator x.F.o ((0 : ℝ) • x.F.o) := by
      rw [zero_smul]
      exact vacuum_energy x.F
    filter_upwards [(eigenLaw x.F.energy 0 x.F.o).mp h0] with e he
    simp [he, powerSymbol]
  obtain ⟨z, hz, _⟩ := h ⟨x.o, hVac.choose⟩
  apply (fresh_energy_root_iff w R y).mpr
  rw [← halfPowerDomain (Boson.freeOrbit x.F c.quantum).positive]
  unfold fresh
  rw [← assigned_vacuum hAssigned, Fields.field_action x E S B hx w hy]
  exact hz.choose

set_option maxHeartbeats 1000000 in
/-- The same Gaussian preparation has both physical first-moment domain
conditions at every sufficiently large scale where the two actual field
amplitudes carry every label weight. -/
theorem exists_physical_prepared_gaussian_of_labelWeights {f : Factors x} (hAssigned : Assigned x f)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude v)
    (hweights : ∀ᶠ R in atTop, ∀ m : ℕ,
      Amplitude (weightAmp (labelWeight m) (R • dilate (length c R) (toAmp units (A.y a)))) ∧
      Amplitude (weightAmp (labelWeight m)
        (dilate (length c R) (R⁻¹ • (multiplier D M • v))))) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, physical T R := by
  obtain ⟨ρ, _, hρ, T, hD, hM, hV, hT⟩ :=
    exists_loaded_prepared_gaussian_with_power_columns (w := w) D M v
  refine ⟨T, hD, hM, hV, ?_⟩
  filter_upwards [hT, hweights, eventually_gt_atTop (0 : ℝ)] with R hTR hW hR
  obtain ⟨hP, s, hs, hσ⟩ := hTR
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  let ρR := installCarrierDensity x.F (carrier D) ρ (length c R)
  have hyR : Amplitude (R • dilate (length c R) (toAmp units (A.y a))) :=
    amplitude_smul (R : ℂ) (dilate_valid hL hy)
  have hvR : Amplitude (dilate (length c R) (R⁻¹ • (multiplier D M • v))) :=
    dilate_valid hL (amplitude_smul (↑R⁻¹ : ℂ) (amplitude_smul (↑(multiplier D M) : ℂ) hv))
  obtain ⟨z, hz, hSum⟩ := loaded_power_columns hAssigned E S B hx w D hL hs hyR hvR
    (fun m => (hW m).1) (fun m => (hW m).2) ρR (hρ _ hL) (1 / 2) (by norm_num)
  have hI := loaded_integrable_of_power_columns w ρR (T.ρ R) R
    (A.y a) s (multiplier D M • v) hσ z hz hSum
  refine ⟨?_, hI, fresh_root_of_labelWeights hAssigned E S B hx w R hyR (fun m => (hW m).1)⟩
  rw [hD, hM, hV]
  exact hP

end QG.Scalar.Geometry.PriorGaussian
