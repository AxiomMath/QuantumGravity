import QG.Scalar.Fields.Transfers.MovingOrderedWaitGraph
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellOperator
import QG.Scalar.BlackHoles.Records.Outgoing.AutonomousSpectrum

/-! Realization of the ordered shell sum on the full free domain. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral QG.Scalar.Scattering
open QG.Scalar.Records (spectrumOfRealResolvent)

variable {H : Hilbert}

/-- The original ordered shells supply the dyadic operator construction
when their measured bounds fit the common relative energy budget.
The support input for the soft row uses the upper-subtracted mass
gate, and the hard projector is used for the collision row only. -/
theorem movingOrderedWait_trialShellBounds (E : Spectrum H)
    (A : ℕ → MovingOrderedWaitShell H) {a ζ : ℝ} (ha : 0 < a) (hζ : 0 ≤ ζ)
    (hSA : ∀ j, IsSelfAdjoint ((A j).interaction ((2 : ℝ)^j)))
    (hSupport : ∀ j, let P := E.P (trialShell a j)
      Commute P (A j).strongGuard ∧
      P*(A j).massGate = (A j).massGate ∧ (A j).massGate*P = (A j).massGate ∧
      P*(A j).hardProjection = (A j).hardProjection ∧
      (A j).hardProjection*P = (A j).hardProjection)
    (hPrice : ∀ j, let R := A j; let r : ℝ := 2^j
      (‖R.strongGuard‖*‖R.massGate‖)^2 *
        (r*‖R.soft‖ + ‖R.upperGuard‖^2*‖R.upper‖ +
          (‖R.intermediateAngle‖*‖R.intermediateGuard‖)^2*‖R.intermediate‖) +
        (‖R.hardProjection‖*‖R.ordinaryWindow‖)^2*‖R.collision‖ ≤ ζ*a*r/6) :
    TrialShellBounds E (fun j => (A j).interaction ((2 : ℝ)^j)) a ζ := by
  refine ⟨ha,hζ,?_,?_,hSA⟩
  · intro j
    obtain ⟨hU,hD₁,hD₂,hP₁,hP₂⟩ := hSupport j
    exact (A j).interaction_support _ _ hU hD₁ hD₂ hP₁ hP₂
  · intro j
    exact ((A j).interaction_norm (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)).trans (hPrice j)

private theorem movingOrderedWait_minusOne_gap {E : Spectrum H} (hE : E.nonnegative) (v : H.E) :
    ∀ᵐ e : ℝ ∂E.law v, 1 ≤ ‖(e : ℂ) - (-1 : ℂ)‖ := by
  filter_upwards [positiveAE hE v] with e he
  rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  linarith

/-- The full ordered sum has a real resolvent and its Stone group on the
unchanged free domain. A real resolvent suffices to construct the
unbounded spectral resolution on the same Hilbert space. -/
theorem movingOrderedWait_exists_spectrum {E : Spectrum H} (hE : E.nonnegative)
    {T : ℕ → Op H} {a ζ : ℝ} (D : TrialShellBounds E T a ζ) (hζ : ζ < 1) :
    ∃ X : Spectrum H, Stone X (movingOrderedFreeGroup X).U ∧ X.operator = D.operator ∧
      (∀ v w, Graph X.operator v w ↔
        ∃ b, Graph E.operator v b ∧ w = b + ∑' j, T j v) ∧
      (∀ v w, Graph E.operator v w → (∀ j, E.P (trialShell a j) v = 0) →
        Graph X.operator v w) := by
  obtain ⟨U,hU,_,_⟩ := inverseAtOfSpectralGap E (-1 : ℂ)
    (by norm_num : 0 < (1 : ℝ)) (movingOrderedWait_minusOne_gap hE)
  have hD (v : H.E) : ‖resolventDifference D.operator_domain hU v‖ ≤ ζ*‖v‖ := by
    let u : E.operator.domain := ⟨U v,(hU.graph v).choose⟩
    have hu : Graph E.operator (u : H.E) (E.operator u) := ⟨u.property,rfl⟩
    have hv : E.operator u + (u : H.E) = v := by
      have he : E.operator u = v + (-1 : ℂ) • U v := (hU.graph v).choose_spec
      rw [he]
      simp [u]
    have hp := (nonnegative_iff E).mp hE _ _ hu
    have hn : ‖E.operator u‖ ≤ ‖v‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← hv, norm_add_sq (𝕜 := ℂ), ← inner_conj_symm,
        RCLike.re_to_complex, Complex.conj_re]
      linarith only [hp,sq_nonneg ‖(u : H.E)‖]
    rw [resolventDifference_apply D.operator_domain hU]
    change ‖D.operator u - (v + (-1 : ℂ) • U v)‖ ≤ _
    rw [← (hU.graph v).choose_spec]
    exact (D.operator_relative u).trans (mul_le_mul_of_nonneg_left hn D.price_nonneg)
  obtain ⟨B,hB,hBNorm⟩ := exists_boundedResolventDifference D.operator_domain hU D.price_nonneg hD
  obtain ⟨_,_,hR⟩ := inverseAt_perturbation D.operator_domain hU hB (hBNorm.trans_lt hζ)
  obtain ⟨X,hX⟩ := spectrumOfRealResolvent (D.operator_selfAdjoint hζ)
    (show InverseAt D.operator ((-1 : ℝ) : ℂ) _ by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hR)
  have hGraph (v w : H.E) : Graph X.operator v w ↔
      ∃ b, Graph E.operator v b ∧ w = b + ∑' j, T j v := by
    rw [hX]
    constructor
    · rintro ⟨hv,hw⟩
      exact ⟨E.operator ⟨v,hv⟩,⟨hv,rfl⟩,hw.symm⟩
    · rintro ⟨b,⟨hv,hb⟩,rfl⟩
      exact ⟨hv,by rw [← hb]; rfl⟩
  refine ⟨X,movingOrderedFreeGroup_stone X,hX,hGraph,?_⟩
  intro v w hv hP
  apply (hGraph v w).mpr
  refine ⟨w,hv,?_⟩
  have hzero (j : ℕ) : T j v = 0 := by
    calc
      T j v = T j (E.P (trialShell a j) v) :=
        (DFunLike.congr_fun (D.support j).2 v).symm
      _ = 0 := by rw [hP j,map_zero]
  simp only [hzero,tsum_zero,add_zero]

end QG.Scalar.Fields
