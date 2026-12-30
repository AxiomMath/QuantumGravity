import QG.Boson.Cyclic
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

/-! Strong continuity and compactness for the rotated one-particle amplitudes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields.FlightRotationCompact

open ScalarModel Boson Recognition QG.Scalar.Binding
open private ampLp_of_ae moving_boost from QG.Boson.Motion.Continuity
open private wickVertexDyadic_restFrame wickVertexDyadic_restFrame_continuous from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem transform_ampLp_dist (A : Lorentz) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    dist (ampLp (transformAmp A f)) (ampLp (transformAmp A g)) =
      dist (ampLp f) (ampLp g) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have hf' := transform_valid A hf
  have hg' := transform_valid A hg
  simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ampLp_inner hf' hf', ampLp_inner hf' hg', ampLp_inner hg' hg',
    ampLp_inner hf hf, ampLp_inner hf hg, ampLp_inner hg hg,
    transform_pair A hf hf, transform_pair A hf hg, transform_pair A hg hg]

private theorem flight_label_continuous (z : Label) :
    Continuous (fun g : VacancySO3 =>
      ampLp (transformAmp (wickVertexDyadic_restFrame g) (amplitude 1 z))) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hz := amplitude_valid one_pos z
  have hValid (r : VacancySO3) := transform_valid (wickVertexDyadic_restFrame r) hz
  refine ampLp_of_ae hValid (hValid g) (fun r => ?_) ?_
  · rw [transform_pair _ hz hz, transform_pair _ hz hz]
  filter_upwards [ae_momentum_ne_zero] with k hk
  exact fun a => (moving_boost wickVertexDyadic_restFrame_continuous hk z a g).tendsto

theorem flight_rotation_continuous {f : Amp} (hf : Amplitude f) :
    Continuous (fun g : VacancySO3 => ampLp (transformAmp (wickVertexDyadic_restFrame g) f)) := by
  refine Metric.continuous_iff'.mpr fun g ε hε => ?_
  have hThird : 0 < ε / 3 := by positivity
  obtain ⟨z, hz⟩ := label_approx one_pos hf
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hz (ε / 3) hThird).exists
  have hValid := amplitude_valid one_pos (z n)
  have hNear := Metric.continuousAt_iff'.mp
    ((flight_label_continuous (z n)).continuousAt (x := g)) (ε / 3) hThird
  filter_upwards [hNear] with r hr
  refine (dist_triangle4 _ (ampLp (transformAmp (wickVertexDyadic_restFrame r) (amplitude 1 (z n))))
    (ampLp (transformAmp (wickVertexDyadic_restFrame g) (amplitude 1 (z n)))) _).trans_lt ?_
  rw [transform_ampLp_dist _ hf hValid, transform_ampLp_dist _ hValid hf,
    dist_comm (ampLp f)]
  linarith only [hn, hr]

theorem flight_rotation_compact {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hValid : ∀ f ∈ K, Amplitude f) :
    IsCompact (ampLp '' {a : Amp | ∃ f ∈ K, ∃ g : VacancySO3, ∃ s ∈ Icc (0:ℝ) 1,
      a = s • transformAmp (wickVertexDyadic_restFrame g) f}) := by
  classical
  let P := ↥(ampLp '' K)
  let S := ↥(Icc (0 : ℝ) 1)
  have hRep (u : P) : ∃ f ∈ K, ampLp f = u.val := u.property
  choose repr hMem hEq using hRep
  have hAmp (u : P) : Amplitude (repr u) := hValid _ (hMem u)
  let rho (q : P × VacancySO3) : RealFrameAmbient :=
    ampLp (transformAmp (wickVertexDyadic_restFrame q.2) (repr q.1))
  have hRho : Continuous rho := by
    refine Metric.continuous_iff'.mpr fun q ε hε => ?_
    have hHalf : 0 < ε / 2 := by positivity
    have hFirst : ∀ᶠ p : P × VacancySO3 in 𝓝 q, dist p.1 q.1 < ε / 2 :=
      Metric.continuousAt_iff'.mp continuous_fst.continuousAt _ hHalf
    have hOrbit : Continuous (fun g : VacancySO3 => rho (q.1, g)) :=
      flight_rotation_continuous (hAmp q.1)
    have hSecond : ∀ᶠ p : P × VacancySO3 in 𝓝 q,
        dist (rho (q.1, p.2)) (rho q) < ε / 2 :=
      Metric.continuousAt_iff'.mp (hOrbit.comp continuous_snd).continuousAt _ hHalf
    filter_upwards [hFirst, hSecond] with p hp hs
    have hDist : dist (rho p) (rho (q.1, p.2)) = dist p.1 q.1 := by
      dsimp only [rho]
      rw [transform_ampLp_dist _ (hAmp _) (hAmp _)]
      exact congrArg₂ dist (hEq p.1) (hEq q.1)
    refine (dist_triangle (rho p) (rho (q.1, p.2)) (rho q)).trans_lt ?_
    rw [hDist]
    linarith only [hp, hs]
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let scaled (p : (P × VacancySO3) × S) : RealFrameAmbient :=
    ((p.2.val : ℝ) : ℂ) • rho p.1
  have hScaled : Continuous scaled :=
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).smul
      (hRho.comp continuous_fst)
  have hSmul (s : ℝ) {a : Amp} (ha : Amplitude a) :
      ampLp (s • a) = (s : ℂ) • ampLp a := by
    exact ampLp_smul (s : ℂ) ha
  convert isCompact_range hScaled using 1
  ext y
  constructor
  · rintro ⟨_, ⟨f, hf, g, s, hs, rfl⟩, rfl⟩
    let u : P := ⟨ampLp f, ⟨f, hf, rfl⟩⟩
    refine ⟨((u, g), ⟨s, hs⟩), ?_⟩
    have hRotate : rho (u, g) = ampLp (transformAmp (wickVertexDyadic_restFrame g) f) := by
      apply dist_eq_zero.mp
      dsimp only [rho]
      rw [transform_ampLp_dist _ (hAmp u) (hValid f hf), hEq]
      exact dist_self _
    change (s : ℂ) • rho (u, g) = _
    rw [hRotate, hSmul s (transform_valid _ (hValid f hf))]
  · rintro ⟨⟨⟨u, g⟩, s⟩, rfl⟩
    exact ⟨s.val • transformAmp (wickVertexDyadic_restFrame g) (repr u),
      ⟨repr u, hMem u, g, s.val, s.property, rfl⟩,
      hSmul s.val (transform_valid _ (hAmp u))⟩

end QG.Scalar.Fields.FlightRotationCompact
