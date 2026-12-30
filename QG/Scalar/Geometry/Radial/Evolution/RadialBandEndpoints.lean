import QG.Scalar.Geometry.Radial.Evolution.RadialBandFlow
import QG.Scalar.Geometry.Radial.Evolution.RadialBandPairing

/-! Opposite entrance dates for the same radial band equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open private weightedAmp_X from QG.Scalar.Geometry.Dirichlet.SpectralLoad
open private radial_band_pair from QG.Scalar.Geometry.Radial.Evolution.RadialBandPairing

/-- Moving a real band taper from one endpoint to its paired endpoint
gives the identity for the maps with a taper at both ends. -/
theorem radial_band_paired_endpoints (c : Constants) (χ : Space3 → ℝ)
    {f₀ f₁ g₀ g₁ x y : Amp}
    (hf : f₀ =ᵐ[volume] weightedAmp x χ)
    (hg : g₁ =ᵐ[volume] weightedAmp y χ)
    (h : (pairAmp (toAmp c f₀) (toAmp c g₀)).im =
         (pairAmp (toAmp c f₁) (toAmp c g₁)).im) :
    (pairAmp (toAmp c (weightedAmp f₁ χ)) (toAmp c y)).im =
    (pairAmp (toAmp c x) (toAmp c (weightedAmp g₀ χ))).im := by
  have hc (v : Amp) : toAmp c (weightedAmp v χ) = weightedAmp (toAmp c v) χ := by
    funext k
    simp only [toAmp, weightedAmp, smul_smul, mul_comm (χ k)]
  have hf' : toAmp c f₀ =ᵐ[volume] weightedAmp (toAmp c x) χ := by
    rw [← hc]
    filter_upwards [hf] with k hk
    simp only [toAmp, weightedAmp, hk]
  have hg' : toAmp c g₁ =ᵐ[volume] weightedAmp (toAmp c y) χ := by
    rw [← hc]
    filter_upwards [hg] with k hk
    simp only [toAmp, weightedAmp, hk]
  rw [QG.Boson.realFrame_pair_congr hf' EventuallyEq.rfl, QG.Boson.realFrame_pair_congr
    (EventuallyEq.rfl) hg'] at h
  rw [hc, hc, radial_band_pair, ← radial_band_pair (u := toAmp c x) (v := toAmp c g₀)]
  exact h.symm

/-- Select the two smooth, supported band trajectories with entrances at
dates zero and d. The projected generator is evaluated at the same
physical date in both trajectories. The pairing compares the original
inputs with the outputs tapered once more. -/
theorem radial_band_paths_between_endpoints (c : Constants)
    {L H : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase) {d C : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-d-1) (2*d+1)))
    (hB : ∀ s ∈ Icc (-d-1) (2*d+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-d-1) (2*d+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 1 y) = coordinates 0 (L s y))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x y : Amp} (hx : X 0 x) (hy : X 0 y)
    (hH : ∀ s ∈ Icc 0 d, ∀ u, X 0 u →
      let χ := radialBandTaper a b
      weightedAmp (L s (weightedAmp u χ)) χ =ᵐ[volume] radialBandRate χ (H s) u)
    (hSym : ∀ s ∈ Icc 0 d, ∀ u v, X 0 u → X 0 v →
      let χ := radialBandTaper a b
      (pairAmp (H s (weightedAmp u χ)) (weightedAmp v χ)).re =
        (pairAmp (H s (weightedAmp v χ)) (weightedAmp u χ)).re) :
    let χ := radialBandTaper a b
    ∃ f g : ℝ → Amp,
      f 0 =ᵐ[volume] weightedAmp x χ ∧ g d =ᵐ[volume] weightedAmp y χ ∧
      (∀ s ∈ Icc 0 d,
        (SmoothEnergy (f s) ∧ SmoothEnergy (g s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (f r))
          (coordinates m (weightedAmp (L s (weightedAmp (f s) χ)) χ)) s ∧
          HasDerivAt (fun r => coordinates m (g r))
          (coordinates m (weightedAmp (L s (weightedAmp (g s) χ)) χ)) s)) ∧
      (pairAmp (toAmp c (weightedAmp (f d) χ)) (toAmp c y)).im =
        (pairAmp (toAmp c x) (toAmp c (weightedAmp (g 0) χ))).im := by
  let χ := radialBandTaper a b
  have hsub : Icc (-d-1) (d+1) ⊆ Icc (-d-1) (2*d+1) :=
    Icc_subset_Icc le_rfl (by linarith)
  have hsub' (s : ℝ) (hs : s ∈ Icc (-d-1) (d+1)) : s+d ∈ Icc (-d-1) (2*d+1) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨_,f,hf₀,hfS,hf⟩ := radial_band_flow_of_loss_one B hd hC
    (fun p => (hBc p).mono hsub) (fun s hs => hB s (hsub hs))
    (fun s hs z hz => hL s (hsub hs) z hz) ha hb hx
  obtain ⟨_,g₁,hg₁,hgS,hg⟩ := radial_band_flow_of_loss_one (L := fun s => L (s+d))
    (fun s => B (s+d)) hd hC
    (fun p => (hBc p).comp (continuous_id.add continuous_const).continuousOn (fun s hs => hsub' s hs))
    (fun s hs => hB (s+d) (hsub' s hs))
    (fun s hs z hz => hL (s+d) (hsub' s hs) z hz) ha hb hy
  let g (s : ℝ) := g₁ (s-d)
  have hg₀ : g d =ᵐ[volume] weightedAmp y χ := by simpa only [g, sub_self] using hg₁
  have hfD (s : ℝ) (hs : s ∈ Icc 0 d) (m : ℕ) := (hf s ⟨by linarith [hs.1], hs.2⟩).2 m
  have hgD (s : ℝ) (hs : s ∈ Icc 0 d) (m : ℕ) :
      HasDerivAt (fun r => coordinates m (g r))
        (coordinates m (weightedAmp (L s (weightedAmp (g s) χ)) χ)) s := by
    have h := (hg (s-d) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2 m
    simpa only [g, sub_add_cancel] using h.comp_sub_const s d
  have hχ := (radialBandTaper_smooth a b).continuous.measurable
  have hχB (k : Space3) : |χ k| ≤ 1 := by
    rw [abs_of_nonneg (radialBandTaper_mem a b k).1]
    exact (radialBandTaper_mem a b k).2
  have hEquation (u : ℝ → Amp) (s : ℝ) (hs : s ∈ Icc 0 d)
      (hu : SmoothEnergy (u s))
      (hD : HasDerivAt (fun r => coordinates 0 (u r))
        (coordinates 0 (weightedAmp (L s (weightedAmp (u s) χ)) χ)) s) :
      X 0 (radialBandRate χ (H s) (u s)) ∧
        HasDerivAt (fun r => coordinates 0 (u r))
          (coordinates 0 (radialBandRate χ (H s) (u s))) s := by
    have ht : s ∈ Icc (-d-1) (2*d+1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hRaw := weightedAmp_X
      ((hL s ht _ (fun m => weightedAmp_X (hu m) hχ hχB)).1 0) hχ hχB
    have hE := hH s hs _ (hu 0)
    have hOut := x_of_ae hRaw hE
    exact ⟨hOut, hD.congr_deriv (QG.Canonical.SmallBranch.coordinates_congr hRaw hOut hE)⟩
  refine ⟨f,g,hf₀,hg₀,fun s hs => ⟨⟨(hfS s).1,(hgS (s-d)).1⟩,
    fun m => ⟨hfD s hs m,hgD s hs m⟩⟩, ?_⟩
  apply radial_band_paired_endpoints c χ hf₀ hg₀
  have hcut : ∀ k : Space3, ‖k‖ < a → χ k = 0 :=
    fun k hk => radialBandTaper_zero_low ha b hk.le
  apply radial_band_symplectic_of_energy c χ H hd ha hcut
  · exact fun s hs => hSym s (Ioo_subset_Icc_self hs) (f s) (g s) ((hfS s).1 0) ((hgS (s-d)).1 0)
  · exact fun s hs => ⟨(hfS s).1 0, (hf s ⟨by linarith [hs.1], hs.2⟩).1⟩
  · exact fun s hs => ⟨(hgS (s-d)).1 0, (hg (s-d) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1⟩
  · exact fun s hs => (hfD s hs 0).continuousAt.continuousWithinAt
  · exact fun s hs => (hgD s hs 0).continuousAt.continuousWithinAt
  · exact fun s hs => hEquation f s (Ioo_subset_Icc_self hs) (hfS s).1 (hfD s (Ioo_subset_Icc_self hs) 0)
  · exact fun s hs => hEquation g s (Ioo_subset_Icc_self hs) (hgS (s-d)).1 (hgD s (Ioo_subset_Icc_self hs) 0)

end QG.Scalar.Geometry.Dirichlet
