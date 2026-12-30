import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairCoherent
import QG.Boson.WhiteActions

/-! Identification with the literal product of the two translated probe coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson Removal
open private regularPairProbe_translate from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
open private one_mode_pair from QG.Boson.Removal.Linear

private theorem regularCoherentPairValue_translate_valid (y : Space3) {a : Amp}
    (ha : Amplitude a) : Amplitude (DS.translate y a) := by
  have he : DS.translate y a = spaceAmp y a := by
    funext k p
    simp only [DS.translate, spaceAmp, Pi.smul_apply, smul_eq_mul, cis, real_inner_comm k y]
    congr 2
    push_cast
    ring
  rw [he]
  exact space_valid y ha

/-- The spatial pair eigenvalue is the product of the two native divided
linear probes on the same displaced label. -/
theorem regularCoherentPairValue_eq_pairAmp (j : ℕ) {a b f : Amp}
    (ha : Amplitude a) (hb : Amplitude b) (hf : Amplitude f) (y : Space3) :
    regularCoherentPairValue j a b f y =
      (pairAmp (DS.translate (-y) a) f / (r j : ℂ)) *
        (pairAmp (DS.translate (-y) b) f / (r j : ℂ)) := by
  let a' := DS.translate (-y) a
  let b' := DS.translate (-y) b
  let A (x : Modes 1) := conj (modeProd a' x) * modeProd f x
  let B (x : Modes 1) := conj (modeProd b' x) * modeProd f x
  have hPosition : regularPairPosition (regularPairProbe a b) (modeProd f) y =
      ∫ x, regularPairProbe a' b' x * modeProd f x ∂dm 2 := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change _ = regularPairProbe a' b' x * modeProd f x
      rw [show regularPairProbe a' b' x = _ from regularPairProbe_translate a b x y, mul_assoc]
  have hPres : MeasurePreserving (Removal.joinEquiv 1 1) ((dm 1).prod (dm 1)) (dm 2) := by
    simpa only [funext (Removal.joinEquiv_apply (d := 1) (n := 1)), Function.uncurry_def] using
      Removal.join_preserving 1 1
  have hJoin : (fun x => regularPairProbe a' b' x * modeProd f x) ∘
      Removal.joinEquiv 1 1 = fun x => A x.1 * B x.2 := by
    funext x
    simp only [Function.comp_apply, Removal.joinEquiv_apply, A, B, regularPairProbe,
      modeProd, Fin.prod_univ_two, Fin.prod_univ_one]
    change conj (a' (x.1.1 0) (x.1.2 0) * b' (x.2.1 0) (x.2.2 0)) *
        (f (x.1.1 0) (x.1.2 0) * f (x.2.1 0) (x.2.2 0)) = _
    rw [map_mul]
    ring
  have hA : (∫ x : Modes 1, A x ∂dm 1) = pairAmp a' f :=
    one_mode_pair (regularCoherentPairValue_translate_valid _ ha) hf
  have hB : (∫ x : Modes 1, B x ∂dm 1) = pairAmp b' f :=
    one_mode_pair (regularCoherentPairValue_translate_valid _ hb) hf
  rw [regularCoherentPairValue, hPosition, ← hPres.integral_comp']
  change (∫ x, ((fun x => regularPairProbe a' b' x * modeProd f x) ∘
    Removal.joinEquiv 1 1) x ∂(dm 1).prod (dm 1)) / _ = _
  rw [hJoin,
    integral_prod_mul, hA, hB, pow_two, mul_div_mul_comm]

end QG.Scalar.Fields
