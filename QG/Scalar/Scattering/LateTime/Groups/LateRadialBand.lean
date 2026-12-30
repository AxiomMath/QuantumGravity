import QG.Scalar.Scattering.LateTime.Groups.LateRadialFibre
import QG.Scalar.Scattering.LateTime.Groups.LateRadialPhysical
import QG.Scalar.Scattering.LateTime.Groups.LateRadialProduct

/-! The width-independent comparison in the product norm of the
physical spectator and log-mass fibres. -/

noncomputable section
open MeasureTheory Filter Set
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {v : X → Space3}

/-- A moving log-mass band and an integrable square bound for the first
radial jet. Empty fibres impose no restrictions on spatial momentum. -/
def LateRadialBand (ϑ : Cutoff) (v : X → Space3) (a b m E : ℝ) (M : X → ℝ)
    (u : RadialProductL2 μ) : Prop :=
  Integrable (fun p => M p ^ 2) μ ∧
  ∀ᵐ p ∂μ, 0 ≤ M p ∧ ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧
    ⇑(radialSection u p) =ᵐ[volume] f ∧ (∀ y ∉ Icc a b, f y = 0) ∧
    (f = 0 ∨ ∀ y ∈ Icc (a-2) (b+2), m ≤ massAt ϑ y ∧ (momentumAt ϑ (v p) y).1 ≤ E ∧
      ‖f y‖ ≤ M p ∧ ‖deriv f y‖ ≤ M p)

private theorem late_radial_indicator {a b : ℝ} (D : ℝ) :
    let f := (Icc (a-1) (b+1)).indicator (fun _ => D)
    Integrable (fun x => f x ^ 2) volume ∧
      (∫ x, f x ^ 2) = volume.real (Icc (a-1) (b+1)) * D^2 := by
  intro f
  have he : (fun x => f x ^ 2) = (Icc (a-1) (b+1)).indicator (fun _ => D^2) := by
    funext x
    by_cases hx : x ∈ Icc (a-1) (b+1) <;> simp [f,hx]
  rw [he]
  exact ⟨(integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
    measurableSet_Icc, by rw [integral_indicator measurableSet_Icc, setIntegral_const,smul_eq_mul]⟩

/-- The power, mass floor and energy ceiling are independent of w. In
particular a single choice of N works for every signed quartic band. -/
theorem LateRadialBand.compare {ϑ : Cutoff} {a b m E : ℝ} {M : X → ℝ}
    {u : RadialProductL2 μ} (h : LateRadialBand ϑ v a b m E M u) (hv : Measurable v)
    {K w t N : ℝ} (hK : 0 ≤ K)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hm : 0 < m) (hE : 0 < E) (hw : 0 < w) (hw₁ : w ≤ 1) (hN : 1 ≤ N) (ht : N^3 ≤ |t|) :
    ‖productRadialConjugate ϑ hv (radialFourierOperator ϑ w) t u -
      lateRadialProduct ϑ hv w t u‖^2 ≤
      volume.real (Icc (a-1) (b+1)) * (52 * K * (1+E/m^2+2*E)^3 / N)^2 *
        ∫ p, M p ^ 2 ∂μ := by
  let D := 52 * K * (1+E/m^2+2*E)^3 / N
  let I := Icc (a-1) (b+1)
  let F (p : X) := I.indicator (fun _ => 52 * K * M p * (1+E/m^2+2*E)^3 / N)
  have hF (p : X) : Integrable (fun x => F p x ^ 2) volume ∧
      (∫ x, F p x ^ 2) = volume.real I * D^2 * M p ^ 2 := by
    have h' := late_radial_indicator (a := a) (b := b) (52 * K * M p * (1+E/m^2+2*E)^3 / N)
    exact ⟨h'.1,h'.2.trans (by unfold I D; ring)⟩
  have hi : Integrable (fun p => ∫ x, F p x ^ 2) μ := by
    simp_rw [fun p => (hF p).2]
    exact h.1.const_mul _
  have hprice : (∫ p, ∫ x, F p x ^ 2 ∂volume ∂μ) =
      volume.real I * D^2 * ∫ p, M p ^ 2 ∂μ := by
    simp_rw [fun p => (hF p).2]
    rw [integral_const_mul]
  refine le_trans (late_radial_product_le ϑ hv hw hw₁ t u (lateRadialProduct ϑ hv w t u)
    hi ?_) hprice.le
  filter_upwards [h.2,lateRadialProduct_section ϑ hv w t u] with p hp hprincipal
  obtain ⟨hM,f,hf,hu,hs,hb⟩ := hp
  refine ⟨(hF p).1,f,hf,hu,?_⟩
  filter_upwards [hu,hprincipal] with x hux hg
  rw [hg,hux]
  rcases hb with rfl | hb
  · have hN₀ := one_pos.trans_le hN
    have hpos : 0 ≤ F p x := indicator_nonneg (fun _ _ => by positivity) _
    simpa [freeRadialColumn] using hpos
  · exact late_radial_compact ϑ (v p) hM hK hm hE hw hw₁ hN ht hf hc hs hb x

end QG.Scalar.Scattering
