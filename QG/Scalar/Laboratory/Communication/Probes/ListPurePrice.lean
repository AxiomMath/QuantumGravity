import QG.Scalar.Laboratory.Communication.Probes.ListPure
import QG.Scalar.Laboratory.Communication.Probes.ListDom
import QG.Scalar.Laboratory.Communication.Probes.ListNormalize
import QG.Scalar.Fields.SplitStress.LabSplitPurePrice

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

variable {H : Hilbert} (c : Constants) (S : Sectors H)

namespace SignSplit

variable (P : SignSplit a d e)

theorem pure_price (R : Smoothing) (hl : 2 ≤ d + e) (hu : d + e ≤ 4) (hp : d = 0 ∨ e = 0) :
    ∃ B ≥ (0 : ℝ), ∀ {ρ : ℝ}, 0 < ρ → ∀ {D : ℝ}, 0 < D →
      ∀ K : Modes d × Modes e → ℂ, Measurable K →
        (∀ p, ‖K p‖ ≤ D * listCore R a ρ (P.collect (p.1.1,p.2.1))) →
        JointEstimate c S K (D * (B * ρ^(-3 : ℤ))) := by
  obtain ⟨C, hC, hPrice⟩ := labSplit_pure_price (d := d) (e := e) S c.quantum hu
    timeLeg_measurable radialTail_measurable timeLeg_mem radialTail_mem
  let i : Fin (d + e) := ⟨0, by omega⟩
  let j : Fin (d + e) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro heq
    have hVal : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  let A : Finset (Fin (d + e)) := {i,j}
  have hA : A.card = 2 := Finset.card_pair hij
  let T := labSplitTimeDecayConstant R
  have hT : 0 ≤ T := labSplitTimeDecayConstant_nonneg R
  have hT₁ : 0 < T + 1 := add_pos_of_nonneg_of_pos hT zero_lt_one
  refine ⟨(T + 1) * C, mul_nonneg hT₁.le hC, ?_⟩
  intro ρ hρ D hD K hK hBound
  let G (p : Modes d × Modes e) : ℝ :=
    ∏ l, if l ∈ A then timeLeg (ρ • (Removal.join p.1 p.2).1 l)
      else radialTail ((Removal.join p.1 p.2).1 l)
  have hG (p : Modes d × Modes e) : 0 ≤ G p := by
    refine Finset.prod_nonneg fun l _ => ?_
    split
    · exact (timeLeg_pos _).le
    · exact (radialTail_pos _).le
  have hBase (L : Modes d × Modes e → ℂ) (hL : Measurable L)
      (hDom : ∀ p, ‖L p‖ ≤ G p) : JointEstimate c S L (C * ρ^(-3 : ℤ)) :=
    hPrice A hA ρ hρ L hL hDom
  have hScaled (p : Modes d × Modes e) : ‖K p‖ ≤ (D * (T + 1)) * G p := by
    calc
      _ ≤ D * listCore R a ρ (P.collect (p.1.1,p.2.1)) := hBound p
      _ ≤ D * (T * G p) := mul_le_mul_of_nonneg_left (P.pure_core R hρ hp hA p) hD.le
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hG p)) hD.le
  simpa only [mul_assoc] using scaled_joint hBase (mul_pos hD hT₁) hK hScaled

end SignSplit

end QG.Scalar.Measurements.Laboratory
