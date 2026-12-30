import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorCoefficients
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorBounds

/-! Supported finite Taylor paths for a bounded physical colour contact. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private idealColourTaylorLabels idealColourTaylorLp idealColourTaylorPolar_diag
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorAlgebra
open private idealColourTaylor_coefficients from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorCoefficients
open private idealColourTaylorCentre idealColourTaylorDerivative idealColourTaylor_make_path idealColourTaylor_map_centre
  idealColourTaylor_map_derivative
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorPath
open private idealColourTaylor_centre_remainders idealColourTaylor_velocity_remainder
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorBounds

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A Taylor polynomial of degree `m` with the original pointwise centre at
zero. For either signed comparison interval, its centre and velocity lie in
the last support set and its velocity defect starts at order `m`. -/
theorem idealColourFinite_taylor_path (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∀ {H : Hilbert} (S : Sectors H) (c : Constants) (A : Op H), IsSelfAdjoint A →
      ∀ {K D t : ℝ}, (3/c.hbar)*‖A‖ ≤ K → 0 ≤ K → 0 ≤ D → K*D ≤ 1 → |t| ≤ 1 →
      ∀ (I : ℕ → Set Space3), (∀ i j, i ≤ j → j ≤ m → I i ⊆ I j) →
      (∀ j ≤ m, MeasurableSet (I j)) →
      ∀ {r R : ℝ}, 0 < r → I m ⊆ {k | ‖k‖ ∈ Icc r R} →
      (∀ j < m, ∀ {u v : Amp} (hu : Amplitude u) (hv : Amplitude v),
        (∀ k ∉ I j, u k = 0) → (∀ k ∉ I j, v k = 0) →
        ∀ᵐ k ∂volume, k ∉ I (j+1) → idealColourVelocityPolar S c A hu hv k = 0) →
      ∀ {X₀ : Amp} (hX₀ : Amplitude X₀), (∀ k ∉ I 0, X₀ k = 0) → normAmp X₀ ≤ D →
      ∃ X : IdealColourFinitePath (-1/c.hbar) t,
        X.centre 0 = X₀ ∧ X.action 0 = 0 ∧
        (∀ s, X.scalar s = (idealColourSymbol S A (X.centre s) (X.centre s)).re) ∧
        ∀ s ∈ uIcc 0 t,
          (∀ k ∉ I m, X.centre s k = 0 ∧ X.velocity s k = 0) ∧
          normAmp (X.centre s - X₀) ≤ C*K*D^2 ∧
          normAmp (X.centre s - X₀ - s • idealColourVelocity S c A hX₀) ≤ C*K^2*D^3 ∧
          normAmp (idealColourVelocity S c A (X.amplitude s) - X.velocity s) ≤ C*K*D^2*(K*D)^m := by
  let C := ((m : ℝ)+1)^2
  have hm₀ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hC : (m : ℝ) ≤ C := by dsimp only [C]; nlinarith [sq_nonneg (m : ℝ)]
  have hC₁ : 1 ≤ C := by dsimp only [C]; nlinarith [sq_nonneg (m : ℝ)]
  refine ⟨C, hC₁, ?_⟩
  intro H S c A _ K D t hA hK hD hKD ht I hI hMeas r R hr hIR hStep X₀ hX₀ hSupp hX
  obtain ⟨f, h₀, hF, hNorm, hRec⟩ :=
    idealColourTaylor_coefficients S c A hA hK hD m I hI hMeas hStep hX₀ hSupp hX
  obtain ⟨X, hCentre, hVelocity, hAction, hScalar⟩ := idealColourTaylor_make_path S c A f m t hr
    (fun j hj k hk => hIR (hI j m hj le_rfl (by
      by_contra h
      exact hk (hF j hj k h))))
  have hCentre₀ : X.centre 0 = X₀ := by
    rw [hCentre]
    change idealColourTaylorLabels.subtype (idealColourTaylorCentre f m 0) = X₀
    rw [idealColourTaylor_map_centre]
    rw [Finset.sum_range_succ']
    simp [h₀]
  have hVel₀ : idealColourTaylorLp (f 1) = ampLp (idealColourVelocity S c A hX₀) := by
    have h := hRec 0 hm
    have hh : idealColourTaylorLp (f 1) = ampLp (idealColourVelocity S c A (f 0).property) := by
      simpa only [Nat.cast_zero, zero_add, one_smul, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, idealColourTaylorPolar_diag] using h
    have hSame {U V : Amp} (hU : Amplitude U) (hV : Amplitude V) (he : U = V) :
        idealColourVelocity S c A hU = idealColourVelocity S c A hV := by
      subst V
      rfl
    rw [hh, hSame (f 0).property hX₀ h₀]
  refine ⟨X, hCentre₀, hAction, hScalar, ?_⟩
  intro s hs
  have hAbs : |s| ≤ 1 := abs_le.mpr ⟨le_min (by norm_num) (abs_le.mp ht).1 |>.trans hs.1,
    hs.2.trans (max_le (by norm_num) (abs_le.mp ht).2)⟩
  let F := idealColourTaylorCentre f m s
  let G := idealColourTaylorDerivative f m s
  have hF' : (F : Amp) = X.centre s := (hCentre s).symm
  have hG' : (G : Amp) = X.velocity s := (hVelocity s).symm
  have hGamp := (X.velocity_amplitude s hs).1
  have hg₀ := idealColourVelocity_amplitude S c A hX₀
  have hg := idealColourVelocity_amplitude S c A (X.amplitude s)
  have hLpF : idealColourTaylorLp F = ampLp (X.centre s) := congrArg ampLp hF'
  have hLpG : idealColourTaylorLp G = ampLp (X.velocity s) := congrArg ampLp hG'
  have hLp₀ : idealColourTaylorLp (f 0) = ampLp X₀ := congrArg ampLp h₀
  have ⟨hFirst, hSecond⟩ := idealColourTaylor_centre_remainders f hm hD (mul_nonneg hK hD) hKD hAbs hNorm
  have hThird := idealColourTaylor_velocity_remainder S c A f hA hK hD hKD hAbs hNorm hRec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    constructor
    · rw [← hF']
      change idealColourTaylorLabels.subtype (idealColourTaylorCentre f m s) k = 0
      rw [idealColourTaylor_map_centre, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Pi.smul_apply, Submodule.subtype_apply, hF j h k (fun h' => hk (hI _ m h le_rfl h')), smul_zero]
    · rw [← hG']
      change idealColourTaylorLabels.subtype (idealColourTaylorDerivative f m s) k = 0
      rw [idealColourTaylor_map_derivative, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have h : j+1 ≤ m := Finset.mem_range.mp hj
      rw [Pi.smul_apply, Submodule.subtype_apply, hF (j+1) h k (fun h' => hk (hI _ m h le_rfl h')), smul_zero]
  · rw [← ampLp_norm (amplitude_sub (X.amplitude s) hX₀), ampLp_sub (X.amplitude s) hX₀, ← hLpF, ← hLp₀]
    exact hFirst.trans (by calc
      (m : ℝ)*D*(K*D) = (m : ℝ)*K*D^2 := by ring
      _ ≤ C*K*D^2 := by gcongr)
  · have hSg : Amplitude (s • idealColourVelocity S c A hX₀) := amplitude_smul (s : ℂ) hg₀
    have hLpSg : ampLp (s • idealColourVelocity S c A hX₀) =
        s • ampLp (idealColourVelocity S c A hX₀) := ampLp_smul (s : ℂ) hg₀
    have hf := amplitude_sub (X.amplitude s) hX₀
    rw [← ampLp_norm (amplitude_sub hf hSg), ampLp_sub hf hSg, ampLp_sub (X.amplitude s) hX₀,
      ← hLpF, ← hLp₀, hLpSg, ← hVel₀]
    exact hSecond.trans (by calc
      (m : ℝ)*D*(K*D)^2 = (m : ℝ)*K^2*D^3 := by ring
      _ ≤ C*K^2*D^3 := by gcongr)
  · have hSame {U V : Amp} (hU : Amplitude U) (hV : Amplitude V) (he : U = V) :
        idealColourVelocity S c A hU = idealColourVelocity S c A hV := by
      subst V
      rfl
    rw [← ampLp_norm (amplitude_sub hg hGamp), ampLp_sub hg hGamp, ← hLpG,
      ← hSame F.property (X.amplitude s) hF', ← idealColourTaylorPolar_diag S c A F]
    exact hThird.trans_eq (by change C * (K*D^2*(K*D)^m) = _; ring)

end QG.Scalar.Dynamics.Radiation
