import QG.Canonical.FactorBounds
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

/-! Ordinary energy graphs before and after either orientation of placement. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral

variable {c : Constants} {x : Realized c}

/-- A fixed placement with ordinary graph control in both directions has
    uniformly bounded placed graphs at each fixed output order. -/
theorem response_annular_vacuum_placement_energy_graphs
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (factors : Factors x)
    (hF : x.F = S.fock c.hbar) (hFactors : FactorBounds factors)
    {f : Amp} (hf : Annular f) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let ψ := x.J.symm (w.W (dilate L f) (x.J S.vac))
      (S.fock c.hbar).energy.graphBound q (factors.placement ψ) C ∧
        (S.fock c.hbar).energy.graphBound q (factors.placement.symm ψ) C := by
  let E := (S.fock c.hbar).energy
  have hP := hFactors factors.placement (by simp)
  rw [hF] at hP
  have hBound (U : Unitary x.H x.H) (hU : GraphControl E U) :
      ∃ K > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
        E.graphBound q (U (x.J.symm (w.W (dilate L f) (x.J S.vac)))) K := by
    obtain ⟨r, D, hr, hD, hControl⟩ := hU q hq
    obtain ⟨A, hA, hInput⟩ :=
      response_annular_vacuum_first_kick_energy_graph w a S B hx hf hr
    refine ⟨D * A, mul_pos hD hA, ?_⟩
    filter_upwards [hInput] with L hInputL
    obtain ⟨z, hz, hn⟩ := hInputL
    obtain ⟨y, hy, hyn⟩ := hControl ⟨_, hz.choose⟩
    rw [graphValue hz _] at hyn
    exact ⟨y, hy, hyn.trans (mul_le_mul_of_nonneg_left hn hD.le)⟩
  obtain ⟨A, hA, hForward⟩ := hBound _ hP.1
  obtain ⟨D, hD, hInverse⟩ := hBound _ hP.2
  refine ⟨max A D, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hForward, hInverse] with L hForwardL hInverseL
  obtain ⟨y, hy, hyn⟩ := hForwardL
  obtain ⟨z, hz, hzn⟩ := hInverseL
  exact ⟨⟨y, hy, hyn.trans (le_max_left _ _)⟩, ⟨z, hz, hzn.trans (le_max_right _ _)⟩⟩

/-- If the installed placement fixes the strict low-square spectral band,
    the graph of its difference with the identity decays at every fixed
    ordinary energy order. The constants are uniform in the cut and gap. -/
theorem response_annular_vacuum_placement_difference_graphs
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (factors : Factors x)
    (hF : x.F = S.fock c.hbar) (hFactors : FactorBounds factors)
    {f : Amp} (hf : Annular f) (N : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {J η : ℝ}, 0 < η → responseCoherentSquareCenter (dilate L f) + η ≤ J →
      (∀ v, factors.placement ((responseSquareObservable.spectral S).P (Set.Iio J) v) =
        (responseSquareObservable.spectral S).P (Set.Iio J) v) →
      let ψ := x.J.symm (w.W (dilate L f) (x.J S.vac))
      (S.fock c.hbar).energy.graphBound q (factors.placement ψ - ψ)
        (C * (η^N)⁻¹ * ((L^2)⁻¹)^N) ∧
      (S.fock c.hbar).energy.graphBound q (factors.placement.symm ψ - ψ)
        (C * (η^N)⁻¹ * ((L^2)⁻¹)^N) := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  have hq₂ : 0 ≤ 2*q := mul_nonneg (by norm_num) hq
  obtain ⟨K, hK, hMoment⟩ :=
    response_annular_vacuum_first_kick_square_moment w a S B hx hf (2*N)
  obtain ⟨A, hA, hInput⟩ :=
    response_annular_vacuum_first_kick_energy_graph w a S B hx hf hq₂
  obtain ⟨D, hD, hPlaced⟩ :=
    response_annular_vacuum_placement_energy_graphs w a S B hx factors hF hFactors hf hq₂
  let C := Real.sqrt (2*K*(D+A))
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hC₂ : C^2 = 2*K*(D+A) := Real.sq_sqrt (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hMoment, hInput, hPlaced] with L hMomentL hInputL hPlacedL
  intro J η hη hGap hFix
  let ψ := x.J.symm (w.W (dilate L f) (x.J S.vac))
  obtain ⟨z, hz, hzn⟩ := hMomentL
  obtain ⟨v, hv, hvn⟩ := hInputL
  have hErrors := response_weak_placement_one_end S factors.placement hη hGap hFix (2*N) hz
  have hOne (U : Unitary x.H x.H) (hU : E.graphBound (2*q) (U ψ) D)
      (hUn : ‖U ψ - ψ‖ ≤ 2 * (η^(2*N))⁻¹ * ‖z‖) :
      E.graphBound q (U ψ - ψ) (C * (η^N)⁻¹ * ((L^2)⁻¹)^N) := by
    obtain ⟨y, hy, hyn⟩ := hU
    have hZero : Graph (E.power 0) (U ψ - ψ) (U ψ - ψ) := (powerZero _ _ _).2 rfl
    obtain ⟨u, hu, hun⟩ := powerMidpoint hE hq₂ hZero (graphSub hy hv)
    rw [show (0 + 2*q)/2 = q by ring] at hu
    refine ⟨u, hu, (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hun.trans ?_)⟩
    have hNorm : ‖U ψ - ψ‖ ≤ 2 * (η^(2*N))⁻¹ * (K * ((L^2)⁻¹)^(2*N)) :=
      hUn.trans (mul_le_mul_of_nonneg_left hzn (by positivity))
    have hTop : ‖y - v‖ ≤ D + A := (norm_sub_le _ _).trans (add_le_add hyn hvn)
    refine (mul_le_mul hNorm hTop (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow, mul_pow, hC₂, ← Nat.mul_comm N 2, pow_mul, pow_mul, ← inv_pow]
    ring
  exact ⟨hOne _ hPlacedL.1 hErrors.1, hOne _ hPlacedL.2 hErrors.2⟩

end QG.Scalar.Fields
