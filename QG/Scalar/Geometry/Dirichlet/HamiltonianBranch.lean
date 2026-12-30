import QG.Scalar.Geometry.Dirichlet.StrongBranch
import QG.Scalar.Geometry.Dirichlet.RelativeFlow
import QG.Scalar.Geometry.Flow.CutContinue
import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity
import QG.Canonical.Evolution

/-! Uniqueness, stability and both conserved quantities on one Hamiltonian
branch. Compactness supplies the reference speed for any canonical solve,
even when no high-order bound was specified in advance. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace QG.Scalar.Geometry
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {c : Constants}

/-- Each weighted norm is bounded on a solved closed interval. -/
theorem solves_xNorm_bounded {r T : ℝ} {grad : Amp → Amp} {y : Amp} {f : ℝ → Amp}
    (hf : solves r grad y f T) (m : ℕ) :
    ∃ M : ℝ, ∀ t, |t| ≤ T → xNorm m (f t) ≤ M := by
  have hc : ContinuousOn (fun t => coordinates m (f t)) (Icc (-T) T) :=
    fun t ht => (solves_coordinates_hasDerivAt hf m t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨Real.sqrt (Fintype.card Component) * M, fun t ht => ?_⟩
  have h := abs_le.mp ht
  exact (xNorm_le_coordinates ((hf.2 t h).2.1 m)).trans
    (mul_le_mul_of_nonneg_left (hM t h) (Real.sqrt_nonneg _))

/-- Quantitative stability on a smaller ball, with the reference size in X₃. -/
theorem Dirichlet.PhaseGradient.stability {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0, ∀ {s T M : ℝ} {y z : Amp} {u v : ℝ → Amp},
      s ≤ r → solves s G.grad y u T → solves s G.grad z v T →
      (∀ t, |t| ≤ T → xNorm 3 (v t) ≤ M) → ∀ t, |t| ≤ T →
        normAmp (u t - v t) ≤ 2 * normAmp (y - z) * Real.exp (K * M * |t|) := by
  obtain ⟨r, hr, hG, K, hK, hs⟩ := G.stability_bound
  obtain ⟨b, hb, _, D, hD, hd⟩ := G.hamiltonian_speed
  refine ⟨min r b, lt_min hr hb, (min_le_left ..).trans hG, K * D, mul_pos hK hD, ?_⟩
  intro s T M y z u v hsr hu hv hM t ht
  have hspeed (τ : ℝ) (hτ : |τ| ≤ T) :
      ‖coordinates 2 (vectorField (G.grad (v τ)))‖ ≤ D * M := by
    have h := hv.2 τ (abs_le.mp hτ)
    obtain ⟨hx, hn⟩ := hd (v τ) ⟨h.1.1, h.1.2.trans_le (hsr.trans (min_le_right _ _))⟩ h.2.1
    exact (coordinates_norm_le_xNorm hx).trans
      (hn.trans (mul_le_mul_of_nonneg_left (hM τ hτ) hD.le))
  have hDM := (norm_nonneg _).trans (hspeed t ht)
  simpa only [max_eq_right hDM, mul_assoc] using
    hs (hsr.trans (min_le_left _ _)) hu hv hspeed t ht

structure HamiltonianBranch (c : Constants) extends StrongBranch c where
  stable : ∃ K > 0, ∀ {s T M : ℝ} {y z : Amp} {u v : ℝ → Amp},
    s ≤ radius → solves s gradient.grad y u T → solves s gradient.grad z v T →
    (∀ t, |t| ≤ T → xNorm 3 (v t) ≤ M) → ∀ t, |t| ≤ T →
      normAmp (u t - v t) ≤ 2 * normAmp (y - z) * Real.exp (K * M * |t|)

/-- Choose all witnesses together, allowing the radius to be further capped. -/
theorem hamiltonian_branch_exists (c : Constants) {cap : ℝ} (hcap : 0 < cap) :
    ∃ H : HamiltonianBranch c, H.radius ≤ cap := by
  obtain ⟨G⟩ := phaseGradient_exists (einsteinStationary c)
  obtain ⟨r, hr, _, K, hK, hs⟩ := G.stability
  let S := strongBranchOf G (lt_min hr hcap)
  have hr' : S.radius ≤ min r cap := min_le_right _ _
  refine ⟨⟨S, K, hK, ?_⟩, hr'.trans (min_le_right ..)⟩
  intro s T M y z u v h
  exact hs (h.trans (hr'.trans (min_le_left ..)))

def solveHamiltonian (c : Constants) : HamiltonianBranch c :=
  (hamiltonian_branch_exists c zero_lt_one).choose

namespace HamiltonianBranch

variable (H : HamiltonianBranch c)

theorem unique {s T : ℝ} {y : Amp} {u v : ℝ → Amp} (hs : s ≤ H.radius)
    (hu : solves s H.gradient.grad y u T) (hv : solves s H.gradient.grad y v T)
    {t : ℝ} (ht : |t| ≤ T) : u t =ᵐ[volume] v t := by
  obtain ⟨_, _, h⟩ := H.stable
  obtain ⟨_, hM⟩ := solves_xNorm_bounded hv 3
  have h₀ := h hs hu hv hM t ht
  rw [sub_self, Boson.normAmp_zero, mul_zero, zero_mul] at h₀
  have hx := x_sub (hu.2 t (abs_le.mp ht)).1.1 (hv.2 t (abs_le.mp ht)).1.1
  have he := norm_eq_zero_ae (amplitude_norm_of_X hx).1 (h₀.antisymm (Real.sqrt_nonneg _))
  exact he.mono fun k hk => sub_eq_zero.mp hk

theorem conserved {s T : ℝ} {y : Amp} {u : ℝ → Amp} (hs : s ≤ H.radius)
    (hu : solves s H.gradient.grad y u T) {t : ℝ} (ht : |t| ≤ T) :
    H.base.E (u t) = H.base.E y ∧ flux (u t) = flux y :=
  ⟨solves_energy_conserved H.gradient (hs.trans H.subset) hu ht,
    solves_flux_conserved H.gradient (hs.trans H.subset) hu ht⟩

theorem local_cut (n : ℕ) {y : Amp} (hy : inBall H.radius y) :
    ∃ T > 0, ∃ f : ℝ → Amp,
      solves H.radius (fun z => energyCutoff n (H.gradient.grad z)) (energyCutoff n y) f T ∧
      ∀ t ∈ Icc (-T) T, energyCutoff n (f t) =ᵐ[volume] f t ∧
        H.base.E (f t) = H.base.E (energyCutoff n y) :=
  H.gradient.cutFlow_solves_exists n H.subset hy

/-- The canonical buffer already includes the open-time solves and
reconstruction at every admissible datum, by using a constant family. -/
theorem buffer_interval {small time : ℝ} {flow : Amp → ℝ → Amp}
    (h : TangentBuffer.Flow c H.radius small time H.gradient.grad H.base.lift flow)
    {y : Amp} {δ : ℝ} (hy : SmoothEnergy y) (hd : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 small) :
    solves H.radius H.gradient.grad y (flow y) (time / δ) ∧
      RegularSlices.Reconstructs c H.base.lift (flow y) (time / δ) := by
  let z := fun _ : Fin 0 → ℝ => y
  have hz : TangentBuffer.SmoothFamily z univ :=
    ⟨fun _ _ => hy, fun m => by change ContDiffOn ℝ ∞ (fun _ : Fin 0 → ℝ => coordinates m y) univ; exact contDiffOn_const⟩
  obtain ⟨N⟩ := h.near 0 z univ 0 δ isOpen_univ (mem_univ _) hz hd hδ
  obtain ⟨_, _, hs, hr⟩ := N.equation _ N.centre
  have hi := Icc_subset_Icc (neg_le_neg N.timeBuffer.le) N.timeBuffer.le
  obtain ⟨I, ho, hI, hf⟩ := hr.smooth
  exact ⟨⟨hs.1, fun t ht => hs.2 t (hi ht)⟩,
    ⟨⟨I, ho, hi.trans hI, hf⟩, fun t ht => hr.velocity t (hi ht)⟩⟩

/-- Reduction to the remaining constructive requirements of Evolution.
The buffer supplies the open neighbourhood of every closed time interval. -/
def evolution {small time bound : ℝ} {flow : Amp → ℝ → Amp}
    (hp : 0 < small ∧ 0 < time ∧ H.bound ≤ bound ∧ bound * small < H.radius)
    (buffer : TangentBuffer.Flow c H.radius small time H.gradient.grad H.base.lift flow)
    (dynamics : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 small →
      ∀ t, |t| ≤ time / δ → xNorm 6 (flow y t) ≤ bound * δ ∧
        ∀ r, fieldEq c (metricPath c H.base.lift (flow y)) (scalarPath (flow y)) (t,r) = 0) :
    Canonical.Evolution (einsteinChart c) where
  radius := H.radius
  small := small
  time := time
  bound := bound
  positive := ⟨H.positive, hp.1, hp.2.1, H.bound_ge_one.trans hp.2.2.1, hp.2.2.2⟩
  E := H.base.E
  grad := H.gradient.grad
  lift := H.base.lift
  flow := flow
  buffer := buffer
  strongAnalytic := H.strongAnalytic
  stationaryBranch := H.stationaryBranch
  analytic y hy := by
    obtain ⟨hx, h, ha⟩ := H.analytic y hy
    exact ⟨hx, h.trans (mul_le_mul_of_nonneg_right hp.2.2.1 (xNorm_nonneg _ _)), ha⟩
  slope y hy w hw := by
    obtain ⟨he, v, hv, hn⟩ := H.slope y hy w hw
    exact ⟨he, v, hv, hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp.2.2.1 (xNorm_nonneg _ _)) (Real.sqrt_nonneg _))⟩
  agrees := H.agrees
  constrained y hy hs := by
    obtain ⟨ha, hi, he⟩ := H.constrained y hy hs
    exact ⟨ha, inverseBound_mono hi hp.2.2.1, he⟩
  liftDescends := H.liftDescends
  regularSlices _ _ hy hd hδ := (H.buffer_interval buffer hy hd hδ).2
  evolution y δ hy hd hδ := by
    have h := (H.buffer_interval buffer hy hd hδ).1
    refine ⟨h, fun _ hf _ ht => H.unique le_rfl hf h ht, fun t ht => ?_⟩
    obtain ⟨h₆, he⟩ := dynamics y δ hy hd hδ t ht
    obtain ⟨hE, hF⟩ := H.conserved le_rfl h ht
    exact ⟨h₆, hE, hF, he⟩

end HamiltonianBranch
end QG.Scalar.Geometry
