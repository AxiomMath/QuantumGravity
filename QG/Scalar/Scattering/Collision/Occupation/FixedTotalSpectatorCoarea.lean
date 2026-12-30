import QG.Scalar.Scattering.Collision.Generators.OrdinaryConservation
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Disintegrate every active collision block with shared spectator legs at
one total. The base measure uses independent incoming/outgoing conditional
occupation measures at a common active total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

abbrev SpectatorShells (a b n : ℕ) := Shell (2+(a+n)) × Shell (2+(b+n))

def snocSharedSpectator (a b n : ℕ) (z : SpectatorShells a b n) (k : Space3) :
    SpectatorShells a b (n+1) := (Fin.snoc z.1 k, Fin.snoc z.2 k)

theorem measurable_snocSharedSpectator (a b n : ℕ) :
    Measurable (Function.uncurry (snocSharedSpectator a b n)) :=
  ((measurable_shell_snoc _).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((measurable_shell_snoc _).comp (measurable_fst.snd.prodMk measurable_snd))

/-- A common total on the two shell configurations at every active arity.
The last spectator is integrated against its invariant one-leg measure. -/
def fixedTotalSpectatorIntegral (a b : ℕ) : (n : ℕ) → Four →
    (SpectatorShells a b n → ℝ≥0∞) → ℝ≥0∞
  | 0, P, F => ∫⁻ u, ∫⁻ v, F (u,v) ∂occupationFibreMeasure b P ∂occupationFibreMeasure a P
  | n+1, P, F => ∫⁻ k, fixedTotalSpectatorIntegral a b n (P - nullVec k)
      (fun z => F (snocSharedSpectator a b n z k)) ∂occupationLegMeasure

private theorem measurable_occupation_fibre_param {X : Type*} [MeasurableSpace X] (n : ℕ)
    {Q : X → Four} (hQ : Measurable Q) {F : X × Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x => ∫⁻ z, F (x,z) ∂occupationFibreMeasure n (Q x)) := by
  have h := measurable_occupationFibreIntegral_param n hQ hF
  convert h using 1
  funext x
  exact lintegral_occupationFibreMeasure n (Q x) (hF.comp (measurable_prodMk_left (x := x)))

theorem measurable_fixedTotalSpectatorIntegral_param {X : Type*} [MeasurableSpace X]
    (a b n : ℕ) {Q : X → Four} (hQ : Measurable Q)
    {F : X × SpectatorShells a b n → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x => fixedTotalSpectatorIntegral a b n (Q x) (fun z => F (x,z))) := by
  induction n generalizing X with
  | zero =>
    let J (z : X × Shell (2+a)) := ∫⁻ v, F (z.1, (z.2,v)) ∂occupationFibreMeasure b (Q z.1)
    have hm : Measurable (fun z : (X × Shell (2+a)) × Shell (2+b) => F (z.1.1,(z.1.2,z.2))) :=
      hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hJ : Measurable J := measurable_occupation_fibre_param b (hQ.comp measurable_fst) hm
    exact measurable_occupation_fibre_param a hQ hJ
  | succ n ih =>
    let R (z : X × Space3) := Q z.1 - nullVec z.2
    have hR : Measurable R := by
      have hnull : Measurable nullVec := by unfold nullVec; fun_prop
      exact (hQ.comp measurable_fst).sub (hnull.comp measurable_snd)
    let G (w : (X × Space3) × SpectatorShells a b n) :=
      F (w.1.1, snocSharedSpectator a b n w.2 w.1.2)
    have hG : Measurable G := hF.comp (measurable_fst.fst.prodMk
      ((measurable_snocSharedSpectator a b n).comp (measurable_snd.prodMk measurable_fst.snd)))
    exact (ih hR hG).lintegral_prod_right'

/-- The invariant spectator iteration over the actual active measure
specified by `Packets`. -/
def spectatorLiftIntegral {c : Constants} {x : Realized c} (p : Packets x) (a b : ℕ) :
    (n : ℕ) → (SpectatorShells a b n → ℝ≥0∞) → ℝ≥0∞
  | 0, F => ∫⁻ z, F z ∂p.measure (2+a) (2+b)
  | n+1, F => ∫⁻ k, spectatorLiftIntegral p a b n
      (fun z => F (snocSharedSpectator a b n z k)) ∂occupationLegMeasure

/-- Exact global disintegration of every active block and all spectators.
This uses the same normalization for every arity. -/
theorem lintegral_spectatorLiftIntegral {c : Constants} {x : Realized c} (p : Packets x) (a b n : ℕ)
    {F : SpectatorShells a b n → ℝ≥0∞} (hF : Measurable F) :
    spectatorLiftIntegral p a b n F =
      conservingNormalization * (∫⁻ P : Four, fixedTotalSpectatorIntegral a b n P F) := by
  induction n with
  | zero =>
    let G (z : Four × Shell (2+a)) := ∫⁻ v, F (z.2,v) ∂occupationFibreMeasure b z.1
    have hm : Measurable (fun z : (Four × Shell (2+a)) × Shell (2+b) => F (z.1.2,z.2)) :=
      hF.comp (measurable_fst.snd.prodMk measurable_snd)
    have hG : Measurable G := measurable_occupation_fibre_param b measurable_fst hm
    rw [spectatorLiftIntegral, lintegral_packets_measure_incoming p a b hF]
    change conservingNormalization * (∫⁻ u, G (total u,u) ∂occupationSpectralMeasure a) = _
    rw [lintegral_occupationSpectralMeasure_total a hG]
    refine congrArg (conservingNormalization * ·) (lintegral_congr fun P => ?_)
    have hGP : Measurable (fun u : Shell (2+a) => G (P,u)) :=
      hG.comp (measurable_prodMk_left (x := P))
    exact (lintegral_occupationFibreMeasure a P hGP).symm
  | succ n ih =>
    let G (k : Space3) (z : SpectatorShells a b n) := F (snocSharedSpectator a b n z k)
    have hm : Measurable (fun z : (Four × Space3) × SpectatorShells a b n => G z.1.2 z.2) :=
      hF.comp ((measurable_snocSharedSpectator a b n).comp (measurable_snd.prodMk measurable_fst.snd))
    have hG (k : Space3) : Measurable (G k) :=
      (hF.comp (measurable_snocSharedSpectator a b n)).comp (measurable_id.prodMk measurable_const)
    have hJ : Measurable (fun z : Four × Space3 => fixedTotalSpectatorIntegral a b n z.1 (G z.2)) :=
      measurable_fixedTotalSpectatorIntegral_param a b n measurable_fst hm
    calc
      _ = ∫⁻ k, conservingNormalization * (∫⁻ P : Four,
          fixedTotalSpectatorIntegral a b n P (G k)) ∂occupationLegMeasure :=
        lintegral_congr fun k => ih (hG k)
      _ = conservingNormalization * (∫⁻ P : Four, ∫⁻ k,
          fixedTotalSpectatorIntegral a b n (P - nullVec k) (G k) ∂occupationLegMeasure) := by
        rw [lintegral_const_mul' conservingNormalization _
          (show conservingNormalization ≠ ⊤ from ENNReal.ofReal_ne_top)]
        exact congrArg (conservingNormalization * ·) (lintegral_occupation_last_leg_shift hJ)
      _ = _ := rfl

end QG.Scalar.Scattering
