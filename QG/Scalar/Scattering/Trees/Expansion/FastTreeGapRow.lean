import QG.Scalar.Scattering.DatedPackets.DatedGapContact
import QG.Scalar.Scattering.Trees.Expansion.FastTreeGap

/-! The three-screen gap coefficient on the physical one-particle wave. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields

open private pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private pairTotal_pullback singleShell_preserving
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private orderedPlaneCoefficient screen_sum_left
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

/-- The dated gap row acts on the parent wave through its screened gap
coefficient times the scalar shell filter. -/
theorem fastTreeGap_row {H : Hilbert} (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    ∀ᵐ k : Shell 2 ∂volume, ∀ b : Spins 2,
      datedGapRow c cut D n (S.wave 1 v) k b =
        (Real.sqrt 2 : ℂ) * ∑ d : Component,
          ((rareReturn_gapShell cut D n (k 0, k 1) : ℂ) * fastTreeGap c (b 0) (b 1) d (k 0, k 1)) *
            S.wave 1 v (fun _ => k 0 + k 1) (fun _ => d) := by
  have hScreen := (singleShell_preserving.quasiMeasurePreserving.comp pairTotal_pullback).ae
    (S.valid 1 v).2.2
  filter_upwards [hScreen, pairTotal_pullback.ae QG.Boson.ae_momentum_ne_zero,
    pairMomenta_preserving.quasiMeasurePreserving.ae rareSplitGap_pos_ae] with k hk hp hg b
  change k 0 + k 1 ≠ 0 at hp
  change 0 < rareSplitGap (k 0, k 1) at hg
  have hx : k 0 ≠ 0 := by
    intro h
    simp [rareSplitGap, h] at hg
  let f (d : Component) := S.wave 1 v (fun _ => k 0 + k 1) (fun _ => d)
  have hUpdate (d : Component) :
      Function.update (fun _ : Fin 1 => sc) 0 d = fun _ => d := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  have hf : Screen (k 0 + k 1) f := by
    change ∀ t : Spins 1, ∀ i : Fin 1, Screen (k 0 + k 1)
      (fun d => S.wave 1 v (fun _ => k 0 + k 1) (Function.update t i d)) at hk
    simpa only [f, hUpdate] using hk (fun _ => sc) 0
  let K := orderedPlaneCoefficient c cut D n (k 0, k 1) (b 0) (b 1)
  unfold datedGapRow
  congr 1
  change (∑ t, K t * f t) = _
  calc
    _ = ∑ t : Component, ∑ d : Component,
        (K t * screenCoordinate d (k 0 + k 1) t) * f d := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← screen_sum_left hp hf t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ d : Component, ∑ t : Component,
        (K t * screenCoordinate d (k 0 + k 1) t) * f d := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_mul]
      exact congrArg (· * f d) (fastTreeGap_plane c cut D n (b 0) (b 1) d (k 0, k 1) hx hp hg)

end QG.Scalar.Scattering
