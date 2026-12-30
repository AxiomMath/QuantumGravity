import QG.Scalar.Scattering.Delay.FieldPairFourier

/-! Strict Fourier energy transfer for one relative position multiplier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Scattering Canonical.RadialDelay
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private pairFourier_density pairFourier_pairing from QG.Scalar.Scattering.Delay.FieldPairFourier

set_option autoImplicit false

variable {n : ℕ}

local notation "P" => Position n
local notation "vol" => (volume : Measure P)
local notation "H" => Lp ℂ 2 vol
local notation "E" => (fun (c : Constants) (z : P) => Prod.fst (freeTotal (Constants.hbar c) (toShell z)))

private theorem transferEnergy_measurable (c : Constants) : Measurable (E c : P → ℝ) := by
  simp only [freeTotal_time]
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp (toShell_preserving n).measurable).norm).const_mul c.hbar

/-- The output Fourier wave is supported in the open energy neighbourhood
of any measurable energy set supporting the input Fourier wave. -/
def EnergySpread (c : Constants) (w : ℝ) (A : H →L[ℂ] H) : Prop :=
  ∀ {t : Set ℝ}, MeasurableSet t → ∀ v : H,
    (∀ᵐ z ∂vol, (𝓕 v : H) z ≠ 0 → E c z ∈ t) →
    ∀ᵐ z ∂vol, (𝓕 (A v) : H) z ≠ 0 → ∃ y ∈ t, |E c z - y| < w

/-- If every shift in the Fourier density changes the energy by less than
`w`, the relative position multiplier has strict energy spread `w`. -/
theorem pair_energy_spread (c : Constants) (g : Bump) {w : ℝ}
    (S : Space3 → P) (hS : Measurable S) (L : P → Space3)
    (had : ∀ r z, ⟪S r, z⟫_ℝ = ⟪r, L z⟫_ℝ) (A : H →L[ℂ] H)
    (hA : ∀ u, ⇑(A u) =ᵐ[vol] fun z => (g.g (L z) : ℂ) * u z)
    (hd : ∀ r, pairFourier_density g r ≠ 0 → ∀ z, |E c z - E c (z - S r)| < w) :
    EnergySpread c w A := by
  intro t ht v hv
  let O := {x : ℝ | ∃ y ∈ t, |x - y| < w}
  have hO : IsOpen O := by
    have he : O = ⋃ y ∈ t, Metric.ball y w := by
      ext x
      simp only [O, mem_ofPred_eq, mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop]
    rw [he]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let T := E c ⁻¹' t
  let B := (E c ⁻¹' O)ᶜ
  have hE : Measurable (E c : P → ℝ) := transferEnergy_measurable c
  have hT : MeasurableSet T := ht.preimage hE
  have hB : MeasurableSet B := (hO.measurableSet.preimage hE).compl
  let F := Lp.fourierTransformₗᵢ P ℂ
  let u := F v
  let a := F (A v)
  let U := T.indicator ⇑u
  let W := B.indicator ⇑a
  have hUm : Measurable U := (Lp.stronglyMeasurable u).measurable.indicator hT
  have hWm : Measurable W := (Lp.stronglyMeasurable a).measurable.indicator hB
  have hU : ⇑u =ᵐ[vol] U := by
    filter_upwards [hv] with z hz
    change u z = T.indicator ⇑u z
    by_cases htz : z ∈ T
    · rw [indicator_of_mem htz]
    · rw [indicator_of_notMem htz]
      by_contra hne
      exact htz (hz hne)
  let hMem := (Lp.memLp a).indicator hB.nullMeasurableSet
  let cut := hMem.toLp W
  have hW : ⇑cut =ᵐ[vol] W := hMem.coeFn_toLp
  have hPair : ⟪F.symm cut, A (F.symm u)⟫_ℂ =
      ∫ z, ∫ r, pairFourier_density g r * (conj (W z) * U (z - S r)) :=
    pairFourier_pairing g S hS L had A hA cut u hWm hUm hW hU
  have hIntegrand (z : P) (r : Space3) :
      pairFourier_density g r * (conj (W z) * U (z - S r)) = 0 := by
    by_cases hr : pairFourier_density g r = 0
    · rw [hr, zero_mul]
    · by_cases hz : z ∈ B
      · have hNot : z - S r ∉ T := fun hs => hz ⟨E c (z - S r), hs, hd r hr z⟩
        rw [show U (z - S r) = 0 from indicator_of_notMem hNot _, mul_zero, mul_zero]
      · rw [show W z = 0 from indicator_of_notMem hz _, map_zero, zero_mul, mul_zero]
  have hOrthogonal : ⟪cut, a⟫_ℂ = 0 := by
    calc
      _ = ⟪F.symm cut, F.symm a⟫_ℂ := (F.symm.inner_map_map _ _).symm
      _ = ⟪F.symm cut, A (F.symm u)⟫_ℂ := by
        change ⟪F.symm cut, F.symm (F (A v))⟫_ℂ = ⟪F.symm cut, A (F.symm (F v))⟫_ℂ
        rw [F.symm_apply_apply, F.symm_apply_apply]
      _ = 0 := by rw [hPair]; simp only [hIntegrand, integral_zero]
  have hSelf : ⟪cut, cut⟫_ℂ = ⟪cut, a⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW] with z hz
    rw [hz]
    by_cases hzB : z ∈ B
    · simp only [W, indicator_of_mem hzB]
    · simp only [W, indicator_of_notMem hzB, inner_zero_left]
  have hCutZero : cut = 0 := inner_self_eq_zero.mp (hSelf.trans hOrthogonal)
  have hOutside : ∀ᵐ z ∂vol, W z = 0 := by
    rw [hCutZero] at hW
    filter_upwards [hW, Lp.coeFn_zero ℂ 2 vol] with z hz hZero
    exact hz.symm.trans hZero
  change ∀ᵐ z ∂vol, a z ≠ 0 → E c z ∈ O
  filter_upwards [hOutside] with z hz hNe
  by_contra hNot
  exact hNe ((indicator_of_mem (show z ∈ B from hNot) _).symm.trans hz)


end QG.Scalar.Integration.RegisteredNearby
