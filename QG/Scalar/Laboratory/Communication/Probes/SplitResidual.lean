import QG.Scalar.Laboratory.Communication.Probes.SplitValues
import QG.Scalar.Fields.SplitStress.LabSplitGram

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (fifth weight)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem SplitValues.gram {c : Constants} {H : Hilbert} {a : Shear c} {S : Sectors H}
    {b : WhiteBasis} {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (U : SplitValues a S b (S.expVec f)) (V : SplitValues a S b (S.expVec g))
    (O : SplitValues a S b S.vac) (z w : Label) :
    let A := amplitude c.hbar z
    let B := amplitude c.hbar w
    let m := Complex.exp (pairAmp f g)
    let arg : {v : H.E} → SplitValues a S b v → Label → H.E :=
      fun L q => L.linear q - (1 / c.hbar) • L.wick q
    (1/2 : ℂ) * (⟪arg U z, arg V w⟫_ℂ + ⟪arg U w, arg V z⟫_ℂ) -
      (⟪arg O z, arg O w⟫_ℂ).re * m =
        (pairAmp f A - pairAmp A g) * (pairAmp B g - pairAmp f B) * m +
          U.residual V O m z w := by
  intro A B m arg
  have hOrdered (p q : Label) :
      ⟪U.linear p, V.linear q⟫_ℂ - ⟪O.linear p, O.linear q⟫_ℂ * m =
        (pairAmp f (amplitude c.hbar p) - pairAmp (amplitude c.hbar p) g) *
          (pairAmp (amplitude c.hbar q) g - pairAmp f (amplitude c.hbar q)) * m := by
    have hp := amplitude_valid c.quantum p
    have hq := amplitude_valid c.quantum q
    exact labSplitGram_sub_vacuum S hp hq hf hg (generators_spec a S b hp).2
      (generators_spec a S b hq).2 (U.ordinary p) (V.ordinary q) (O.ordinary p) (O.ordinary q)
  have hExpand {u v : H.E} (L : SplitValues a S b u) (M : SplitValues a S b v)
      (p q : Label) :
      ⟪arg L p, arg M q⟫_ℂ = ⟪L.linear p, M.linear q⟫_ℂ + L.correction M p q := by
    simp only [arg, inner_sub_left, inner_sub_right, ← Complex.coe_smul, inner_smul_left,
      inner_smul_right, one_div, Complex.ofReal_inv, SplitValues.correction]
    rw [map_inv₀, Complex.conj_ofReal]
    ring
  have hVacuum :
      ((⟪arg O z, arg O w⟫_ℂ).re : ℂ) =
        (1/2 : ℂ) * (⟪arg O z, arg O w⟫_ℂ + ⟪arg O w, arg O z⟫_ℂ) := by
    rw [Complex.re_eq_add_conj, inner_conj_symm]
    ring
  rw [hVacuum, hExpand U V z w, hExpand U V w z, hExpand O O z w, hExpand O O w z]
  unfold SplitValues.residual
  dsimp only [A, B]
  linear_combination (1/2 : ℂ) * hOrdered z w + (1/2 : ℂ) * hOrdered w z

end QG.Scalar.Measurements.Laboratory
