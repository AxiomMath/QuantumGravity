import QG.Scalar.Dynamics.Einstein.Opening.OpeningProfileMask
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSmallSquare
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadControl

/-! Rapid removal of the opening mask on small joint input columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Canonical.CellRegion (carrier carrier_measurable shellSetObservable
  shellSetProjection shellSetProjection_wave)
open Scattering.RadialRegistration (base)
open private carrier_perm realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private opening_frame from QG.Scalar.Dynamics.Einstein.Opening.OpeningRaw

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    {L b : ℕ → ℝ} {f : ℕ → Amp}

private theorem opening_mask_error {R : Op completedHilbert}
    (hR : ∀ x, ‖R x‖ ≤ ‖x‖) (u w : completedHilbert.E) :
    ‖R u - u‖ ≤ 2 * ‖u - w‖ + ‖R w - w‖ := by
  have hContract : ‖R u - R w‖ ≤ ‖u - w‖ := by
    rw [← map_sub]
    exact hR _
  calc
    _ ≤ ‖R u - R w‖ + (‖R w - w‖ + ‖w - u‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (R w) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ w _))
    _ ≤ _ := by
      rw [norm_sub_rev w u]
      linarith only [hContract]

/-- The opening mask differs from the identity by arbitrarily small inverse
powers on the displaced and scaled joint column. -/
theorem opening_small_mask_column (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) (hx : MiddleInput b f)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-(5/8 : ℝ)))
    (hI : BroadIntervals c W L (fun n => toEnergy c (f n)))
    {v : ℕ → completedHilbert.E}
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v) :
    let U (n : ℕ) := (completedSectors.displacement (L n • f n)).trans
      (completedSectors.scaling (L n))
    ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ∀ j i : ℕ, L n^(2/3 : ℝ) ≤ r (Z.window.d + i) →
      ‖Y.mask j i (U n (v n)) - U n (v n)‖ ≤ L n^(-p) := by
  intro U p hp
  obtain ⟨K, hK, square⟩ := hx.opening_square c W hL hb (by norm_num : (0 : ℝ) < 5/8)
    (by norm_num) hSmall
  have hy := (hx.labels (c := c) hL hb).1
  have hInputs := broad_joint_inputs c hL hv
  let A (m : ℕ) := {k : Shell m | ¬ carrier c W Ec k}
  have hA (m : ℕ) : MeasurableSet (A m) := (carrier_measurable c W Ec m).compl
  have hPerm (m : ℕ) (σ : Equiv.Perm (Fin m)) (k : Shell m) : k ∘ σ ∈ A m ↔ k ∈ A m :=
    not_congr (carrier_perm c W Ec σ k)
  let P : Op completedHilbert := shellSetProjection (base c) A hA hPerm
  have hContract (u : completedHilbert.E) : ‖P u‖ ≤ ‖u‖ :=
    response_projection_contract (x := base c)
      ((shellSetObservable A hA hPerm).spectral (realizedSectors (base c)))
      (measurableSet_singleton 1) u
  have hWave (m : ℕ) (u : completedHilbert.E) :
      ∀ᵐ k ∂volume, completedSectors.wave m (P u) k =
        if k ∈ A m then completedSectors.wave m u k else 0 := by
    filter_upwards [shellSetProjection_wave (base c) A hA hPerm m u] with k hk
    by_cases hKeep : k ∈ A m
    · rw [ite_eq_left hKeep]
      exact hk.trans (ite_eq_left hKeep)
    · rw [ite_eq_right hKeep]
      exact hk.trans (ite_eq_right hKeep)
  have hp₁ : 0 < p + 1 := by linarith
  have hp₂ : 0 < p + 2 := by linarith
  filter_upwards [square v hv (p+1) hp₁, hInputs.excluded hL hy hI Ec hp₂,
    hInputs.cut completedSectors rfl hL hy.centre (p+2) hp₂, hL.eventually (broad_energy_join c),
    hL.eventually (opening_profile_mask_fixed Y hδ ha hK), hL.eventually_ge_atTop 10]
    with n hSquare hCarrier hEnergy hJoin hFixed hL₁₀
  have hL₁ : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 10).trans hL₁₀
  have hL₀ := zero_lt_one.trans_le hL₁
  let u := U n (v n)
  let d := L n^(-(p+1))
  have hPrice : L n^(-(p+2)) * L n = d := by
    dsimp only [d]
    rw [← Real.rpow_add_one hL₀.ne', show -(p+2) + 1 = -(p+1) by ring]
  obtain ⟨z, hz, hSquare⟩ := hSquare
  obtain ⟨carrierApprox, hCarrierDist, hCarrier⟩ := hCarrier
  obtain ⟨e, he, _, _, hEnergy⟩ := hEnergy
  rw [opening_frame c _ (hx.valid n), hPrice] at hCarrierDist he
  let w : completedHilbert.E := carrierApprox
  have hw : ‖u - w‖ ≤ d := hCarrierDist
  obtain ⟨x, hxNear, hSupport⟩ := hJoin (u := u) (z := z) (b := e) (d := d) hz he hEnergy
  have hwFixed : P w = w := by
    apply completedSectors.ext
    intro m
    filter_upwards [hWave m w, hCarrier m] with k hk hMiss
    by_cases hKeep : k ∈ A m
    · exact hk.trans (ite_eq_left hKeep)
    · have hZero : completedSectors.wave m w k = 0 := by
        by_contra hn
        exact hKeep (fun hc => hMiss hn (Or.inr hc))
      exact (hk.trans (ite_eq_right hKeep)).trans hZero.symm
  have hDist : ‖u - P x‖ ≤ 5 * d := calc
    _ ≤ ‖u - w‖ + ‖w - P x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖u - w‖ + ‖P (w - x)‖ := by rw [map_sub, hwFixed]
    _ ≤ d + ‖w - x‖ := add_le_add hw (hContract _)
    _ ≤ d + (d + 3 * d) := add_le_add le_rfl
      ((norm_sub_le_norm_sub_add_norm_sub _ u _).trans
        (add_le_add (by rwa [norm_sub_rev]) hxNear))
    _ = _ := by ring
  have hPxSupport (m : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave m (P x) k ≠ 0 →
      Canonical.RadialDelay.energy c k ≤ L n^(5/4 : ℝ) ∧
        (∑ l, frequency c (k l)^2) ≤ K * (W.stage (L n^5) : ℝ)^(-5/8 : ℝ) := by
    filter_upwards [hWave m x, hSupport m, hSquare m] with k hk hE hSq hn
    by_cases hKeep : k ∈ A m
    · have hNZ : completedSectors.wave m x k ≠ 0 := fun hZero =>
        hn ((hk.trans (ite_eq_left hKeep)).trans hZero)
      exact ⟨(hE hNZ).1.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)),
        by simpa only [neg_div] using (hSq (hE hNZ).2).le⟩
    · exact (hn (hk.trans (ite_eq_right hKeep))).elim
  have hPxOutside (j m : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave m (P x) k ≠ 0 →
      ¬ carrier c W Ec k ∨
        (∑ l, frequency c (k l)^2) < (W.stage (r j) : ℝ)^(-2/3 : ℝ) := by
    filter_upwards [hWave m x] with k hk hn
    exact Or.inl (fun hHit => hn (hk.trans (ite_eq_right (fun hKeep => hKeep hHit))))
  intro j i hs
  have hMaskFix := hFixed j i hs (P x) hPxSupport (hPxOutside j)
  change ‖Y.mask j i u - u‖ ≤ _
  calc
    _ ≤ 2 * ‖u - P x‖ + ‖Y.mask j i (P x) - P x‖ :=
      opening_mask_error (Y.masks j i).contract u (P x)
    _ ≤ 10 * d := by
      rw [hMaskFix, sub_self, norm_zero, add_zero]
      linarith only [hDist]
    _ ≤ L n * d := mul_le_mul_of_nonneg_right hL₁₀ (Real.rpow_nonneg hL₀.le _)
    _ = _ := by
      dsimp only [d]
      rw [mul_comm, ← Real.rpow_add_one hL₀.ne', show -(p+1) + 1 = -p by ring]

/-- Rapid Hilbert approximation by joint columns suffices for the same mask
removal estimate. -/
theorem opening_small_mask_approx (Y : NewtonRows Z visible Ec δ a)
    (hδ : 0 < δ) (ha : 0 < a) (hx : MiddleInput b f)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-(5/8 : ℝ)))
    (hI : BroadIntervals c W L (fun n => toEnergy c (f n)))
    {v : ℕ → completedHilbert.E}
    (hv : BroadApproxColumn (completedSectors.jointEnergy c.hbar 1) L v) :
    let U (n : ℕ) := (completedSectors.displacement (L n • f n)).trans
      (completedSectors.scaling (L n))
    ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ∀ j i : ℕ, L n^(2/3 : ℝ) ≤ r (Z.window.d + i) →
      ‖Y.mask j i (U n (v n)) - U n (v n)‖ ≤ L n^(-p) := by
  intro U p hp
  have hp₁ : 0 < p + 1 := by linarith
  obtain ⟨w, hw, hNear⟩ := hv (p+1) hp₁
  filter_upwards [hNear, opening_small_mask_column Y hδ ha hx hL hb hSmall hI hw (p+1) hp₁,
    hL.eventually_ge_atTop (3 : ℝ)] with n hn hMask hL₃
  intro j i hs
  have hL₀ : 0 < L n := (by norm_num : (0 : ℝ) < 3).trans_le hL₃
  have hDist : ‖U n (v n) - U n (w n)‖ ≤ L n^(-(p+1)) := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hn
  calc
    _ ≤ 2 * ‖U n (v n) - U n (w n)‖ + ‖Y.mask j i (U n (w n)) - U n (w n)‖ :=
      opening_mask_error (Y.masks j i).contract (U n (v n)) (U n (w n))
    _ ≤ 3 * L n^(-(p+1)) := by
      have hMask' := hMask j i hs
      change ‖Y.mask j i (U n (w n)) - U n (w n)‖ ≤ L n^(-(p+1)) at hMask'
      linarith only [hDist, hMask']
    _ ≤ L n * L n^(-(p+1)) := mul_le_mul_of_nonneg_right hL₃ (Real.rpow_nonneg hL₀.le _)
    _ = _ := by
      rw [mul_comm, ← Real.rpow_add_one hL₀.ne', show -(p+1) + 1 = -p by ring]

end QG.Scalar.Dynamics.Einstein
