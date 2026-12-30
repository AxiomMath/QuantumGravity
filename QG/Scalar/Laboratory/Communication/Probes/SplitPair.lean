import QG.Scalar.Laboratory.Communication.Probes.SplitFlight
import QG.Scalar.Laboratory.Communication.Probes.SplitResidual

/-! The physical pair at its original free offset on two coherent
inputs. Both orders use the very same Wick and vacuum vectors. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (fifth timeBump centerBump)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {F : Factors x}
    (ha : Assigned x F) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)

include ha hx hY hV hPair

theorem split_pair (s : ℝ) (v u : fifth x) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hv : x.J.symm v.val = S.expVec f) (hu : x.J.symm u.val = S.expVec g) :
    ∃ (U : SplitValues a S b (S.expVec (freeFlight s f)))
      (W : SplitValues a S b (S.expVec (freeFlight s g)))
      (O : SplitValues a S b S.vac), ∀ z w : Label,
      let A := amplitude c.hbar z
      let B := amplitude c.hbar w
      let m := Complex.exp (pairAmp f g)
      ⟪v.val, labSplitPair V T s z w u⟫_ℂ =
        (pairAmp (freeFlight s f) A - pairAmp A (freeFlight s g)) *
          (pairAmp B (freeFlight s g) - pairAmp (freeFlight s f) B) * m +
          U.residual W O m z w := by
  obtain ⟨U,hU⟩ := split_flight a S b hx Y hY v hf hv s
  obtain ⟨W,hW⟩ := split_flight a S b hx Y hY u hg hu s
  obtain ⟨O,hO⟩ := split_vacuum ha a S b hx V hV
  have hOverlap : ⟪v.val, u.val⟫_ℂ = Complex.exp (pairAmp f g) := by
    rw [← x.J.symm.inner_map_map v.val u.val, hv, hu, S.coherent_pair hf hg]
  have hFlight : Complex.exp (pairAmp (freeFlight s f) (freeFlight s g)) =
      Complex.exp (pairAmp f g) := by
    rw [← S.coherent_pair (freeFlight_valid s hf) (freeFlight_valid s hg),
      ← S.onFreeFlight c.quantum s hf, ← S.onFreeFlight c.quantum s hg,
      ← translations_time (S.fock c.hbar) s (S.expVec f),
      ← translations_time (S.fock c.hbar) s (S.expVec g),
      (translations (S.fock c.hbar).charge c.hbar (-s, 0)).inner_map_map, S.coherent_pair hf hg]
  refine ⟨U,W,O,?_⟩
  intro z w
  have gram := U.gram (freeFlight_valid s hf) (freeFlight_valid s hg) W O z w
  dsimp only at gram ⊢
  rw [hFlight] at gram
  simp only [labSplitPair, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Submodule.subtype_apply, inner_sub_right, inner_smul_right_eq_smul, inner_add_right,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    hOverlap, hPair]
  rw [← x.J.symm.inner_map_map (Y v s z) (Y u s w),
    ← x.J.symm.inner_map_map (Y v s w) (Y u s z),
    ← x.J.symm.inner_map_map (V z) (V w), hU, hU, hW, hW, hO, hO]
  exact gram

end QG.Scalar.Measurements.Laboratory
