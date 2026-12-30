import QG.Scalar.Geometry.Radial.Evolution.RadialBandEndpoints
import QG.Scalar.Geometry.Radial.Evolution.RadialWeakAmplitudeEndpoint

/-! Signed radial band trajectories constructed at order six and their energy limits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open private weightedAmp_X from QG.Scalar.Geometry.Dirichlet.SpectralLoad
open private radial_band_pair from QG.Scalar.Geometry.Radial.Evolution.RadialBandPairing

/-- Select the two smooth, supported band trajectories with entrances at
dates zero and d. The projected generator is evaluated at the same
physical date in both trajectories and is realized from order seven to
order six. The pairing compares the original
inputs with the outputs tapered once more. -/
theorem radial_band_paths_between_endpoints_at_six (c : Constants)
    {L H : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase) {d C : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-d-1) (2*d+1)))
    (hB : ∀ s ∈ Icc (-d-1) (2*d+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-d-1) (2*d+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 7 y) = coordinates 6 (L s y))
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
      (∀ s, SmoothEnergy (f s) ∧ SmoothEnergy (g s)) ∧
      (∀ s ∈ Icc (-d) d, ∀ m,
        HasDerivAt (fun r => coordinates m (f r))
          (coordinates m (weightedAmp (L s (weightedAmp (f s) χ)) χ)) s ∧
        HasDerivAt (fun r => coordinates m (g (r+d)))
          (coordinates m (weightedAmp (L (s+d) (weightedAmp (g (s+d)) χ)) χ)) s) ∧
      (pairAmp (toAmp c (weightedAmp (f d) χ)) (toAmp c y)).im =
        (pairAmp (toAmp c x) (toAmp c (weightedAmp (g 0) χ))).im := by
  let χ := radialBandTaper a b
  have hsub : Icc (-d-1) (d+1) ⊆ Icc (-d-1) (2*d+1) :=
    Icc_subset_Icc le_rfl (by linarith)
  have hsub' (s : ℝ) (hs : s ∈ Icc (-d-1) (d+1)) : s+d ∈ Icc (-d-1) (2*d+1) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨_,f,hf₀,hfS,hf⟩ := radial_band_flow_of_loss_one_at_order 6 B hd hC
    (fun p => (hBc p).mono hsub) (fun s hs => hB s (hsub hs))
    (fun s hs z hz => hL s (hsub hs) z hz) ha hb hx
  obtain ⟨_,g₁,hg₁,hgS,hg⟩ := radial_band_flow_of_loss_one_at_order 6 (L := fun s => L (s+d))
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
  refine ⟨f,g,hf₀,hg₀,fun s => ⟨(hfS s).1,(hgS (s-d)).1⟩,fun s hs m => ⟨(hf s hs).2 m,?_⟩,?_⟩
  · simpa only [g,add_sub_cancel_right] using (hg s hs).2 m
  · apply radial_band_paired_endpoints c χ hf₀ hg₀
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

/-- If the real tapers eventually fix the two annular entrances, the
tapered endpoint identities pass to the limits of the raw outgoing
solutions in order-zero energy. -/
theorem radial_band_endpoint_pairing_of_energy_limits (c : Constants)
    {u v : ℕ → Amp} {y z f b : Amp} {χ : ℕ → Space3 → ℝ}
    (hu : ∀ n, X 0 (u n)) (hv : ∀ n, X 0 (v n)) (hy : X 0 y) (hz : X 0 z)
    (hf : Annular f) (hb : Annular b)
    (hU : Tendsto (fun n => coordinates 0 (u n)) atTop (𝓝 (coordinates 0 y)))
    (hV : Tendsto (fun n => coordinates 0 (v n)) atTop (𝓝 (coordinates 0 z)))
    (hF : ∀ᶠ n in atTop, weightedAmp f (χ n) =ᵐ[volume] f)
    (hB : ∀ᶠ n in atTop, weightedAmp b (χ n) =ᵐ[volume] b)
    (hPair : ∀ᶠ n in atTop,
      (pairAmp (toAmp c (weightedAmp (u n) (χ n))) b).im =
        (pairAmp f (toAmp c (weightedAmp (v n) (χ n)))).im) :
    (pairAmp (toAmp c y) b).im = (pairAmp f (toAmp c z)).im := by
  have hUntapered : ∀ᶠ n in atTop,
      (pairAmp (toAmp c (u n)) b).im = (pairAmp f (toAmp c (v n))).im := by
    filter_upwards [hF, hB, hPair] with n hFn hBn hPairn
    have hComm (w : Amp) :
        toAmp c (weightedAmp w (χ n)) = weightedAmp (toAmp c w) (χ n) := by
      funext k
      simp only [toAmp, weightedAmp, smul_smul, mul_comm (χ n k)]
    rw [hComm, hComm, radial_band_pair,
      ← radial_band_pair (u := f) (v := toAmp c (v n)),
      QG.Boson.realFrame_pair_congr EventuallyEq.rfl hBn,
      QG.Boson.realFrame_pair_congr hFn EventuallyEq.rfl] at hPairn
    exact hPairn
  have hLeft := radial_annular_pairing_of_energy_limit c hu hy hb hU
  have hRight := (radial_annular_pairing_of_energy_limit c hv hz hf hV).neg
  have hSwap (w q : Amp) : -(pairAmp w q).im = (pairAmp q w).im := by
    rw [← QG.Boson.pair_conj w q, Complex.conj_im]
  simp_rw [hSwap] at hRight
  exact tendsto_nhds_unique (hLeft.congr' hUntapered) hRight

/-- Positive inner radii tending to zero and outer radii tending to
infinity give an eventual unit plateau on the support of an annular
entrance. -/
theorem radial_band_taper_eventually_fixes_annular {a b : ℕ → ℝ} {f : Amp}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hInner : Tendsto a atTop (𝓝 0)) (hOuter : Tendsto b atTop atTop)
    (hf : Annular f) :
    ∀ᶠ n in atTop, weightedAmp f (radialBandTaper (a n) (b n)) =ᵐ[volume] f := by
  obtain ⟨r, R, hr, _, hs⟩ := hf.2.2
  filter_upwards [hInner.eventually_lt_const (half_pos hr), hOuter.eventually_ge_atTop R]
    with n hn hR
  apply Eventually.of_forall
  intro k
  by_cases hk : ‖k‖ ∈ Icc r R
  · have hPlateau := radialBandTaper_one (ha n) (hb n)
      ((show 2 * a n ≤ r by linarith).trans hk.1) (hk.2.trans hR)
    rw [weightedAmp, hPlateau, one_smul]
  · simp only [weightedAmp, hs k hk, smul_zero]

end QG.Scalar.Geometry.Dirichlet
