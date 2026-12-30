import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalPairing
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreLorentz
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer

/-! Invariance of the two measures in a signed Wick matrix element.
Disintegrating the outgoing shell alone avoids changing variables in
the four-dimensional approximation to the conservation delta. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private momentumMap_snoc from QG.Scalar.Scattering.Collision.Occupation.OccupationFibreLorentz
open private lintegral_spectatorMomentumMeasure_snoc measurable_onShell from
  QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

/-- The diagonal action on a finite list, including the empty list. -/
def boostShell (L : Lorentz) (n : ℕ) : Shell n ≃ᵐ Shell n where
  toFun k := momentumMap L ∘ k
  invFun k := momentumMap (inverseBoost L) ∘ k
  left_inv k := funext fun i => momentum_inverse L (k i)
  right_inv k := funext fun i => momentum_inverse_right L (k i)
  measurable_toFun := Measurable.of_eval fun i =>
    (continuous_momentumMap L).measurable.comp (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i =>
    (continuous_momentumMap (inverseBoost L)).measurable.comp (measurable_pi_apply i)

private theorem boostShell_spectator_lintegral (L : Lorentz) (n : ℕ)
    {F : Shell n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂spectatorMomentumMeasure n) =
      ∫⁻ p, F (boostShell L n p) ∂spectatorMomentumMeasure n := by
  induction n with
  | zero => exact lintegral_congr fun p => congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    have hG : Measurable (fun z : Shell n × Space3 => F (Fin.snoc z.1 z.2)) :=
      hF.comp (measurable_shell_snoc n)
    have hM : Measurable (fun k => ∫⁻ p, F (Fin.snoc p k) ∂spectatorMomentumMeasure n) :=
      hG.lintegral_prod_left
    rw [lintegral_spectatorMomentumMeasure_snoc n hF,
      lintegral_spectatorMomentumMeasure_snoc n (F := fun p => F (boostShell L (n+1) p))
        (hF.comp (boostShell L _).measurable)]
    refine (lintegral_radialLegMeasure_lorentz L hM).trans (lintegral_congr fun k => ?_)
    have hFk : Measurable (fun p : Shell n => F (Fin.snoc p (momentumMap L k))) :=
      hG.comp measurable_prodMk_right
    refine (ih hFk).trans (lintegral_congr fun p => ?_)
    exact congrArg F (momentumMap_snoc L p k).symm

theorem boostShell_spectator_preserving (L : Lorentz) (n : ℕ) :
    MeasurePreserving (boostShell L n) (spectatorMomentumMeasure n) (spectatorMomentumMeasure n) := by
  refine ⟨(boostShell L n).measurable, Measure.ext fun B hB => ?_⟩
  have hm := measurable_one.indicator hB (β := ℝ≥0∞)
  rw [← lintegral_indicator_one hB, lintegral_map hm (boostShell L n).measurable,
    ← boostShell_spectator_lintegral L n hm, lintegral_indicator_one hB]

private theorem boostShell_incoming_lintegral (L : Lorentz) (a : ℕ)
    {F : Shell (2+a) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationSpectralMeasure a) =
      ∫⁻ p, F (boostShell L (2+a) p) ∂occupationSpectralMeasure a := by
  have hμ : occupationSpectralMeasure a =
      ENNReal.ofReal ((2 * Real.pi)^4) • spectatorMomentumMeasure (2+a) := by
    rw [occupationSpectralMeasure, spectatorMomentumMeasure,
      ← withDensity_smul _ (measurable_onShell (2+a))]
    congr 1
    funext p
    exact ENNReal.ofReal_mul (by positivity)
  rw [hμ, lintegral_smul_measure, lintegral_smul_measure, boostShell_spectator_lintegral L _ hF]

private theorem boostShell_packets_lintegral {c : Constants} {x : Realized c}
    (p : Packets x) (L : Lorentz) (a b : ℕ)
    {F : Shell (2+a) × Shell (2+b) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂p.measure (2+a) (2+b)) =
      ∫⁻ z, F (boostShell L (2+a) z.1, boostShell L (2+b) z.2) ∂p.measure (2+a) (2+b) := by
  have hm : Measurable (fun z : Shell (2+a) × Shell (2+b) =>
      F (boostShell L (2+a) z.1, boostShell L (2+b) z.2)) :=
    hF.comp (((boostShell L (2+a)).measurable.comp measurable_fst).prodMk
    ((boostShell L (2+b)).measurable.comp measurable_snd))
  have ht : Measurable (total (n := 2+a)) := by unfold total nullVec; fun_prop
  have hG : Measurable (fun u : Shell (2+a) => ∫⁻ v, F (u,v) ∂occupationFibreMeasure b (total u)) := by
    convert measurable_occupationFibreIntegral_param b ht hF using 1
    funext u
    exact lintegral_occupationFibreMeasure b (total u) (hF.comp (measurable_prodMk_left (x := u)))
  rw [lintegral_packets_measure_incoming p a b hF, lintegral_packets_measure_incoming p a b hm,
    boostShell_incoming_lintegral L a hG]
  refine congrArg (conservingNormalization * ·) (lintegral_congr fun u => ?_)
  have hu : Measurable (fun v => F (boostShell L (2+a) u, v)) := hF.comp measurable_prodMk_left
  rw [lintegral_occupationFibreMeasure b _ hu, lintegral_occupationFibreMeasure b _
    (F := fun v => F (boostShell L (2+a) u, boostShell L (2+b) v))
    (hu.comp (boostShell L (2+b)).measurable)]
  change occupationFibreIntegral b (total (momentumMap L ∘ u)) _ = _
  rw [ordinary_total_momentumMap, occupationFibreIntegral_lorentz L b _ hu]
  rfl

/-- Every conserving packet measure is invariant, with its given global
normalization. This works also for the reversed active arities. -/
theorem boostShell_packets_preserving {c : Constants} {x : Realized c}
    (p : Packets x) (L : Lorentz) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    MeasurePreserving ((boostShell L r).prodCongr (boostShell L s))
      (p.measure r s) (p.measure r s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  let e := (boostShell L (2+a)).prodCongr (boostShell L (2+b))
  refine ⟨e.measurable, Measure.ext fun B hB => ?_⟩
  have hm := measurable_one.indicator hB (β := ℝ≥0∞)
  rw [← lintegral_indicator_one hB, lintegral_map hm e.measurable]
  exact (boostShell_packets_lintegral p L a b hm).symm.trans (lintegral_indicator_one hB)

end QG.Scalar.Scattering
