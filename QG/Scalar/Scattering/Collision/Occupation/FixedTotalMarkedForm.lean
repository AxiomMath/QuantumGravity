import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedEnvelopeMoments
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAsymmetricSchur

/-! Uniform form convergence for transported marked coefficients and their adjoints. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private phaseTwo_mass_ne_top from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedPairing

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

theorem exists_fixedTotalMarkedCoeff_formError {I : Type*} {f : Filter I} [f.IsCountablyGenerated]
    (K : Shell 2 × Shell 3 → ℂ) (hK : Measurable K) (a : Fin 3)
    (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n)))
    (hbound : FixedTotalMarkedSoftBound K a)
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q))
    (hcont : ∀ᵐ z ∂μ[n], ContinuousAt (fun R => fixedTotalMarkedCoeff K n i j k l r R z) Q) :
    let Δ (x : I) (z : SpectatorShells 0 1 n) :=
      fixedTotalMarkedCoeff K n i j k l r (P x) z - fixedTotalMarkedCoeff K n i j k l r Q z
    (∀ u : RestSector (0+n), ∃ e : I → ℝ, Tendsto e f (𝓝 0) ∧ ∀ᶠ x in f, 0 ≤ e x ∧
      ∀ v : RestSector (1+n),
        ‖∫ z, conj (fixedTotalOccupationWave v z.2 r) *
          Δ x z * fixedTotalOccupationWave u z.1 l ∂μ[n]‖ ≤ e x * ‖v‖) ∧
    (∀ v : RestSector (1+n), ∃ e : I → ℝ, Tendsto e f (𝓝 0) ∧ ∀ᶠ x in f, 0 ≤ e x ∧
      ∀ u : RestSector (0+n),
        ‖∫ z, conj (fixedTotalOccupationWave u z.1 l) *
          conj (Δ x z) * fixedTotalOccupationWave v z.2 r ∂μ[n]‖ ≤ e x * ‖u‖) := by
  intro Δ
  let L := invariantMass Q / 2
  let U := invariantMass Q + 1
  have hQm := invariantMass_pos_of_future Q hQ
  have hL : 0 < L := by unfold L; positivity
  have hLQ : L < invariantMass Q := half_lt_self hQm
  have hQU : invariantMass Q < U := lt_add_one _
  have hU : 0 ≤ U := hQm.le.trans hQU.le
  obtain ⟨B,hB,hpoint⟩ := hbound L hL
  have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  have hmPQ := hm.continuousAt.tendsto.comp hPQ
  have hband : ∀ᶠ x in f, L ≤ invariantMass (P x) ∧ invariantMass (P x) ≤ U :=
    (hmPQ.eventually (Ioo_mem_nhds hLQ hQU)).mono fun _ hx => ⟨hx.1.le,hx.2.le⟩
  let E (z : SpectatorShells 0 1 n) := fixedTotalMarkedSoftEnvelope a
    (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)
  have hE : Measurable E := (measurable_fixedTotalMarkedSoftEnvelope a).comp
    (((measurable_spectatorActiveShell 0 n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell 1 n).comp measurable_snd))
  have hE₀ (z) : 0 ≤ E z := nonneg_fixedTotalMarkedSoftEnvelope _ _
  have hD (x : I) : Measurable (Δ x) :=
    (measurable_fixedTotalMarkedCoeff hK n i j k l r (hP x)).sub
    (measurable_fixedTotalMarkedCoeff hK n i j k l r hQ)
  let D := 2 * (U * B)
  have hD₀ : 0 ≤ D := by unfold D; positivity
  have hd : ∀ᶠ x in f, ∀ᵐ z ∂μ[n], ‖Δ x z‖ ≤ D * E z := by
    filter_upwards [hband] with x hx
    filter_upwards [ae_fixedTotalMarkedCoeff_bound a n i j k l r hB
      (fun p q hp he hm hq R hR hL _ => hpoint p q hp he hm hq R hR hL)] with z hz
    exact (norm_sub_le _ _).trans ((add_le_add (hz _ (hP x) hx.1 hx.2)
      (hz _ hQ hLQ.le hQU.le)).trans_eq (by unfold D E; ring))
  have hlim : ∀ᵐ z ∂μ[n], Tendsto (fun x => Δ x z) f (𝓝 0) := by
    filter_upwards [hcont] with z hz
    have hc : Tendsto (fun _ : I => fixedTotalMarkedCoeff K n i j k l r Q z) f
        (𝓝 (fixedTotalMarkedCoeff K n i j k l r Q z)) := tendsto_const_nhds
    simpa only [Δ, Function.comp_apply, sub_self] using (hz.tendsto.comp hPQ).sub hc
  obtain ⟨C,hC,hmoments⟩ := exists_fixedTotalMarkedEnvelope_moments
  have hroot (A : ℝ≥0∞) (hA : A ≠ ⊤) (t : ℝ) :
      ENNReal.ofReal ((Real.sqrt A.toReal)^2 * t^2) = A * ENNReal.ofReal (t^2) := by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hA]
  let uW (u : RestSector (0+n)) (z : SpectatorShells 0 1 n) :=
    fixedTotalOccupationWave u z.1 l
  let vW (v : RestSector (1+n)) (z : SpectatorShells 0 1 n) :=
    fixedTotalOccupationWave v z.2 r
  have hu (u) : Measurable (uW u) := (measurable_fixedTotalOccupationWave u l).comp measurable_fst
  have hv (v) : Measurable (vW v) := (measurable_fixedTotalOccupationWave v r).comp measurable_snd
  constructor
  · intro u
    have hfin : (∫⁻ z, ENNReal.ofReal (E z ^ (2 : ℕ)) * ‖uW u z‖ₑ ^ (2 : ℕ) ∂μ[n]) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
        (hmoments a n u 0 l r).1
    have hout (v) : (∫⁻ z, ENNReal.ofReal ((1 : ℝ) ^ (2 : ℕ)) *
        ‖vW v z‖ₑ ^ (2 : ℕ) ∂μ[n]) ≤
        ENNReal.ofReal ((Real.sqrt (phaseTwo univ).toReal)^2 * ‖v‖^2) := by
      rw [hroot _ phaseTwo_mass_ne_top]
      simpa only [one_pow, ENNReal.ofReal_one, one_mul] using (hmoments a n u v l r).2.2
    exact exists_asymmetricSchurFormError_of_dominated (uW u) vW norm E (fun _ => 1)
      hD₀ (Real.sqrt_nonneg _) (hu u) hv norm_nonneg hE measurable_const hE₀
      (fun _ => zero_le_one) (Eventually.of_forall hD)
      (hd.mono fun _ hx => hx.mono fun _ hz => by simpa only [mul_one] using hz) hfin hout hlim
  · intro v
    have hfin : (∫⁻ z, ENNReal.ofReal ((1 : ℝ) ^ (2 : ℕ)) *
        ‖vW v z‖ₑ ^ (2 : ℕ) ∂μ[n]) ≠ ⊤ := by
      simp only [one_pow, ENNReal.ofReal_one, one_mul]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top phaseTwo_mass_ne_top ENNReal.ofReal_ne_top)
        (hmoments a n 0 v l r).2.2
    have hout (u) : (∫⁻ z, ENNReal.ofReal (E z ^ (2 : ℕ)) *
        ‖uW u z‖ₑ ^ (2 : ℕ) ∂μ[n]) ≤ ENNReal.ofReal ((Real.sqrt C.toReal)^2 * ‖u‖^2) := by
      rw [hroot _ hC]
      exact (hmoments a n u v l r).1
    exact exists_asymmetricSchurFormError_of_dominated (K := fun x z => conj (Δ x z))
      (vW v) uW norm (fun _ => 1) E hD₀ (Real.sqrt_nonneg _) (hv v) hu norm_nonneg
      measurable_const hE (fun _ => zero_le_one) hE₀
      (Eventually.of_forall fun x => Complex.continuous_conj.measurable.comp (hD x))
      (hd.mono fun _ hx => hx.mono fun _ hz => by simpa only [one_mul, Complex.norm_conj] using hz)
      hfin hout (hlim.mono fun z hz => by
        have hc : Tendsto (fun i => conj (Δ i z)) f (𝓝 (conj (0 : ℂ))) :=
          (Complex.continuous_conj.tendsto 0).comp hz
        rw [map_zero] at hc
        exact hc)

theorem exists_fixedTotalAddedMarkCoeff_formError {I : Type*} {f : Filter I} [f.IsCountablyGenerated]
    (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2) (a : Fin 3)
    (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n)))
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q)) :
    let K (pq : Shell 2 × Shell 3) := addedMarkSlot A c pq.1 pq.2 a i j
    let Δ (x : I) (z : SpectatorShells 0 1 n) :=
      fixedTotalMarkedCoeff K n i j k l r (P x) z - fixedTotalMarkedCoeff K n i j k l r Q z
    (∀ u : RestSector (0+n), ∃ e : I → ℝ, Tendsto e f (𝓝 0) ∧ ∀ᶠ x in f, 0 ≤ e x ∧
      ∀ v : RestSector (1+n),
        ‖∫ z, conj (fixedTotalOccupationWave v z.2 r) *
          Δ x z * fixedTotalOccupationWave u z.1 l ∂μ[n]‖ ≤ e x * ‖v‖) ∧
    (∀ v : RestSector (1+n), ∃ e : I → ℝ, Tendsto e f (𝓝 0) ∧ ∀ᶠ x in f, 0 ≤ e x ∧
      ∀ u : RestSector (0+n),
        ‖∫ z, conj (fixedTotalOccupationWave u z.1 l) *
          conj (Δ x z) * fixedTotalOccupationWave v z.2 r ∂μ[n]‖ ≤ e x * ‖u‖) := by
  intro K
  exact exists_fixedTotalMarkedCoeff_formError K (measurable_addedMarkSlot A c a i j) a n i j k l r
    (fixedTotalAddedMarkSlot_softBound A c hA a i j) hP hQ hPQ
    ((ae_continuousAt_fixedTotalAddedMarkCoeff A c a n i j k l r).mono fun _ hz => hz Q hQ)

end QG.Scalar.Scattering
