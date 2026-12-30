import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairSupport
import QG.Boson.Removal.Linear

/-! The uncut coherent column on the same divided spatial pair contraction. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson Removal
open private regularPairContract_ae from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairContract
open private regularPairProbe_translate from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairRemoval
open private one_mode_pair from QG.Boson.Removal.Linear

variable {H : Hilbert}

/-- The eigenvalue uses the physical spatial translation and both divided
ladders, with no change in the pair measure. -/
def regularCoherentPairValue (j : ℕ) (a b f : Amp) (y : Space3) : ℂ :=
  regularPairPosition (regularPairProbe a b) (modeProd f) y / ((r j : ℂ) ^ 2)

/-- Two removals from the normalized displaced vacuum leave that very
same column, multiplied by the spatially varying divided pair value. -/
theorem regularUncutPairSector_coherent (S : Sectors H) (h : ℝ) (j n : ℕ)
    (a b : Amp) {f : Amp} (hf : Amplitude f) (y : Space3) :
    let u := (S.fock h).D f (S.fock h).o
    regularUncutPairSector S j n a b u y =ᵐ[volume]
      regularCoherentPairValue j a b f y • S.wave n u := by
  intro u
  let z := Complex.exp (-pairAmp f f / 2)
  have hu : u = z • S.expVec f := by
    have hcol : (S.fock h).D f (S.fock h).o = z • (S.fock h).expVec f := by
      rw [Fock.o, (S.fock h).ordinary f 0 hf zero_amplitude,
        show pairAmp f 0 = 0 by simp [pairAmp], sub_zero, add_zero]
    exact hcol
  have htail : ∀ᵐ p : Modes 2 × Modes n ∂(dm 2).prod (dm n),
      S.wave n (z • S.expVec f) p.2.1 = (z • exponentialSector f n) p.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae
      ((S.wave_smul n z (S.expVec f)).trans ((S.exponential hf n).const_smul z)))
  have hprod : ∀ᵐ p : Modes 2 × Modes n ∂(dm 2).prod (dm n),
      raw (S.wave (2 + n) u) p.1 p.2 = modeProd f p.1 * S.wave n u p.2.1 p.2.2 := by
    rw [hu]
    filter_upwards [ae_join (d := 2) (S.wave_smul (2 + n) z (S.expVec f)),
      raw_coherent_ae (d := 2) (n := n) S hf, htail] with p hp hr hs
    change S.wave (2 + n) (z • S.expVec f) (Removal.join p.1 p.2).1
      (Removal.join p.1 p.2).2 = z * S.wave (2 + n) (S.expVec f)
        (Removal.join p.1 p.2).1 (Removal.join p.1 p.2).2 at hp
    have hs' := congrFun hs p.2.2
    change S.wave n (z • S.expVec f) p.2.1 p.2.2 =
      z * exponentialSector f n p.2.1 p.2.2 at hs'
    calc
      _ = z * raw (S.wave (2 + n) (S.expVec f)) p.1 p.2 := by
        simp only [Removal.raw, hp]
        ring
      _ = _ := by
        rw [hr, hs']
        ring
  filter_upwards [regularPairContract_ae (P := fun (a' : Modes 2) (x : Modes n) =>
    Removal.raw (S.wave (2 + n) u) a' x = modeProd f a' * S.wave n u x.1 x.2) hprod] with q hq
  funext p
  change (∫ a', regularPairProbe (DS.translate (-y) a) (DS.translate (-y) b) a' *
    raw (S.wave (2 + n) u) a' (q, p) ∂dm 2) / _ =
      regularCoherentPairValue j a b f y * S.wave n u q p
  have he : (fun a' => regularPairProbe (DS.translate (-y) a) (DS.translate (-y) b) a' *
      raw (S.wave (2 + n) u) a' (q, p)) =ᵐ[dm 2]
      (fun a' => (cis (-⟪a'.1 0 + a'.1 1, y⟫_ℝ) * (regularPairProbe a b a' * modeProd f a')) * S.wave n u q p) := by
    filter_upwards [hq p] with a' ha'
    rw [ha', regularPairProbe_translate]
    ring
  rw [integral_congr_ae he, integral_mul_const, regularCoherentPairValue, regularPairPosition]
  ring

/-- The coherent pair value is square-integrable in the original spatial
Lebesgue measure. The fibre bound is the one used by the pair carrier. -/
theorem regularCoherentPairValue_memLp (j : ℕ) {a b f : Amp} (hf : Amplitude f)
    (hK : MemLp (regularPairProbe a b) 2 (dm 2)) {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume,
      MemLp (fun z => regularPairProbe a b (regularPairChart (P, z))) 2
        regularPairFibreMeasure ∧
      (∫ z, ‖regularPairProbe a b (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2) :
    MemLp (regularCoherentPairValue j a b f) 2 volume := by
  have h := (regularPairPosition_sq hK (modeProd_memLp hf) hC hKrow).1
  change MemLp (fun y => regularPairPosition (regularPairProbe a b) (modeProd f) y / _) 2 volume
  simpa only [div_eq_mul_inv] using h.mul_const (((r j : ℂ) ^ 2)⁻¹)

end QG.Scalar.Fields
