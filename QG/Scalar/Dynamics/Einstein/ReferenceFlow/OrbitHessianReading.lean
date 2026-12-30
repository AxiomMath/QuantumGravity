import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistency
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceRegistered

/-! `sp:II:dy:fit-theorem`. The original incident list reads the gradient at every fixed
smooth test point in a slightly larger mass interval. Its indices and its dilation bounds
stay fixed for this test. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

private theorem hessian_mass {e m a : ℝ} (hm : 0 < m) (he : e ∈ Icc (63/64*m) (65/64*m))
    {L d : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hd : Tendsto d atTop (𝓝 m)) :
    0 < e ∧ ∀ᶠ n in atTop, 2*a < L n*e ∧
      L n*e ∈ Icc (31/32*(L n*d n)) (33/32*(L n*d n)) := by
  have he₀ := (mul_pos (by norm_num : (0:ℝ) < 63/64) hm).trans_le he.1
  have hLo : 31/32*m < e := by linarith only [he.1,hm]
  have hHi : e < 33/32*m := by linarith only [he.2,hm]
  refine ⟨he₀,?_⟩
  filter_upwards [hL.eventually_gt_atTop (2*a/e),
    (hd.const_mul _).eventually_le_const hLo,
    (hd.const_mul _).eventually_const_le hHi] with n hN h₁ h₂
  refine ⟨(div_lt_iff₀ he₀).mp hN,?_,?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₁ (hl n).le
  · rw [mul_left_comm (33/32:ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ (hl n).le

/-- A small smooth perturbation is used only as a reference at date zero.
In particular it does not select a different finite Hamiltonian. -/
theorem orbit_hessian_reading (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ → ∀ {r : ℝ}, 0 < r → r ≤ newtonPhaseRadius c S.blocks.a →
    ∃ η > (0:ℝ), ∀ {T : ℝ} {u : Amp} {q : ℝ → Amp},
      OrbitReference c S.blocks.a r T u q →
    ∀ {L d : ℕ → ℝ} {B : ℕ → Finset ℕ}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
      Tendsto d atTop (𝓝 (normAmp (newtonStrongCentre c u)^2)) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*d n) (B n)) →
    ∀ {D : ℝ}, 0 ≤ D → ∀ {f : ℕ → ℕ → E → ℝ},
      (∀ᶠ n in atTop, ∀ (hl : 0 < L n) i, i ∈ B n → ∀ hi : S.blocks.trialPower ≤ i,
        1 ≤ L n / scale i → OrbitRowReading S.design trial.stages hl hi (f n i) ∧
          OrbitRowRegular r D (f n i)) →
    ∀ {w : Amp}, SmoothEnergy w → xNorm 6 w ≤ η →
      let m := normAmp (newtonStrongCentre c u)^2
      let x := newtonStrongCentre c w
      let p := newtonPoint x
      normAmp x^2 ∈ Icc (63/64*m) (65/64*m) →
        xNorm 6 x ≤ r/2 ∧ Tendsto (fun n =>
          weakHilbert (newtonGradient (fun z => ∑ i ∈ B n, f n i z) p))
          atTop (𝓝 (weakHilbert ((trialEinsteinPhysicalGradient c).gradient p))) := by
  obtain ⟨a₁,ha₁,rows⟩ := orbit_consistency_uniform c
  obtain ⟨a₂,ha₂,reference⟩ := orbit_reference_registered c
  obtain ⟨M,hM,r₁,hr₁,rate⟩ := orbit_reference_rate c
  refine ⟨min a₁ a₂,lt_min ha₁ ha₂,?_⟩
  intro A S b ℓ C₀ trial ha r hr hR
  obtain ⟨δ,hδ,τ,hτ,aux⟩ := reference ⟨S.blocks.a_pos,ha.trans (min_le_right _ _)⟩ hr
  obtain ⟨D₀⟩ := QG.Scalar.Integration.exists_registeredSlab c zero_lt_one hδ hτ
  refine ⟨min r₁ D₀.e.small,lt_min hr₁ D₀.e.positive.2.1,?_⟩
  intro T u q ref L d B hL hl hd hLive D hD f hRows w hw hSize m x p hMass
  obtain ⟨he,hBand⟩ := hessian_mass (a := c.mass*S.blocks.a) ref.positive hMass hL hl hd
  have hx := newton_centre_smooth c hw
  have hp : 0 < xNorm 6 w := by
    have hx₀ := lt_of_le_of_ne (show 0 ≤ normAmp x from Real.sqrt_nonneg _)
      (Ne.symm (sq_pos_iff.mp he))
    have h := hx₀.trans_le ((amplitude_norm_of_order (hx 6)).2.trans
      (rate hw (hSize.trans (min_le_left _ _))))
    exact pos_of_mul_pos_right h (zero_le_one.trans hM)
  obtain ⟨T',hT',_,ref'⟩ := aux D₀ le_rfl le_rfl hw hp
    (hSize.trans (min_le_right _ _)) (t := 0) (by rw [abs_zero,zero_mul]; exact D₀.e.positive.2.2.1.le)
  have h₀ := ref'.orbit.smooth 0 hT'.le
  have hEq : newtonPoint (newtonStrongCentre c (D₀.e.flow w 0)) = p := by
    unfold p newtonPoint
    rw [Canonical.SmallBranch.coordinates_congr (h₀ 2) (hx 2) ref'.initial]
  refine ⟨(xNorm_eq_of_ae 6 ref'.initial).symm.trans_le (ref'.six 0 hT'.le),?_⟩
  let g := (trialEinsteinPhysicalGradient c).gradient p
  obtain ⟨R,_,live⟩ := orbit_reference_live ref S.blocks.a_pos hR hL hl hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hCost : 0 < ε/10 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rows S trial (ha.trans (min_le_left _ _)) hr hR
    ref' hD R hCost)
  filter_upwards [hLive,hRows,hBand,live (max S.blocks.trialPower N)] with n hB hf hE hn
  have hScale := (hn.2 _ hB 0 (abs_zero.le.trans ref.orbit.time)).2.2.2
  have hAt (i : ℕ) (hi : i ∈ B n) := hf (hl n) i hi
    ((le_max_left _ _).trans (hScale i hi).1) (hScale i hi).2.1
  let V (z : E) := ∑ i ∈ B n, f n i z
  have hPair (i : ℕ) (hi : i ∈ B n) := (hAt i hi).2.pair p
  have hFree : newtonGradient (fun z => strongFree z + V z) p = p + newtonGradient V p := by
    apply newton_gradient_eq
    rw [map_add]
    exact (strongFree_hasFDerivAt p).add (newton_gradient_sum hPair).1
  have hErr := orbit_reference_gradient_error S trial hB hn.1 he hE.1 hE.2
    ((einsteinStationary c).E w - normAmp x^2) p g (f n) hCost.le hPair
  have hDiff : weakNorm (newtonGradient V p - g) ≤ 5 * (ε/10) := by
    rw [hFree,add_sub_add_left_eq_sub] at hErr
    apply hErr
    intro i hi
    have h := hN i ((le_max_right _ _).trans (hScale i hi).1)
      ((le_max_left _ _).trans (hScale i hi).1) (hl n) (hScale i hi).2
      (f n i) (hAt i hi).1 (hAt i hi).2 0 (abs_le.mp hT'.le)
    dsimp only at h
    rw [hEq,orbit_reference_free (hx 2)] at h
    exact h
  rw [dist_eq_norm,← map_sub]
  exact hDiff.trans_lt (by linarith only [hε])

end QG.Scalar.Dynamics.Einstein
