import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleRankOne
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPairProfile
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationIndexedRemoval

/-! Append an actual one-leg annihilator to a Cartesian removal. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private countContract_rows countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private wickWave_cast from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPairProfile
open private middle_rankOne_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleRankOne

private theorem middle_join_preserving (d n : ℕ) :
    MeasurePreserving (joinEquiv d n) ((dm d).prod (dm n)) (dm (d+n)) := by
  have h : (joinEquiv d n : Modes d × Modes n → Modes (d+n)) = Function.uncurry (@join d n) :=
    funext joinEquiv_apply
  exact h.symm ▸ join_preserving d n

private theorem middle_raw_append {H : Hilbert} (S : Sectors H) (k m : ℕ)
    (u : H.E) (a : Modes 1) (b : Modes k) (x : Modes m) :
    raw (S.wave ((1+k)+m) u) (join a b) x =
      (Real.sqrt (((k+m).factorial : ℝ) / m.factorial) : ℂ) *
        raw (S.wave (1+(k+m)) u) a (join b x) := by
  have h := Nat.add_assoc 1 k m
  have hw : S.wave ((1+k)+m) u (join (join a b) x).1 (join (join a b) x).2 =
      S.wave (1+(k+m)) u (join a (join b x)).1 (join a (join b x)).2 := by
    simp only [Removal.join, Fin.append_assoc]
    exact wickWave_cast S h u _ _
  rw [raw, raw, hw, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 2
  rw [← h]
  field_simp

/-- Products of two removed-mode tests use the literal joined mode measure. -/
def responseCalibration_joinedProbe {d n : ℕ} (f : Modes d → ℂ) (g : Modes n → ℂ) :
    Modes (d+n) → ℂ := fun x => f ((joinEquiv d n).symm x).1 * g ((joinEquiv d n).symm x).2

theorem responseCalibration_joinedProbe_memLp {d n : ℕ}
    {f : Modes d → ℂ} {g : Modes n → ℂ} (hf : MemLp f 2 (dm d)) (hg : MemLp g 2 (dm n)) :
    MemLp (responseCalibration_joinedProbe f g) 2 (dm (d+n)) := by
  unfold responseCalibration_joinedProbe
  have h := (middle_rankOne_memLp hf hg.star).comp_measurePreserving
    ((middle_join_preserving d n).symm (joinEquiv d n))
  simpa only [Function.comp_def, Pi.star_apply, Complex.star_def,
    RCLike.conj_conj] using h

/-- After one physical annihilation, contracting the next modes is
exactly one product contraction with the original factorial normalization. -/
theorem responseCalibration_countContract_append {H : Hilbert} (S : Sectors H) (k m : ℕ)
    {f : Modes 1 → ℂ} {g : Modes k → ℂ}
    (hf : MemLp f 2 (dm 1)) (hg : MemLp g 2 (dm k)) (u : H.E) :
    relativeEntry_countContract g (S.wave (k+m) (relativeEntry_countAnnihilation S (k+m) hf u))
      =ᵐ[volume]
    relativeEntry_countContract (responseCalibration_joinedProbe f g) (S.wave ((1+k)+m) u) := by
  let A := relativeEntry_countAnnihilation S (k+m) hf
  let D := (Real.sqrt (((k+m).factorial : ℝ) / m.factorial) : ℂ)
  have hA := relativeEntry_countAnnihilation_wave S (k+m) hf u
  have hj := countContract_ae (P := fun b x =>
    S.wave (k+m) (A u) (join b x).1 (join b x).2 =
      relativeEntry_countContract f (S.wave (1+(k+m)) u) (join b x).1 (join b x).2)
    (ae_join (d := k) (n := m) hA)
  filter_upwards [hj, countContract_rows (d := 1+k) (n := m) (S.valid ((1+k)+m) u)] with q hq hRows
  funext s
  let x : Modes m := (q,s)
  let U (a : Modes (1+k)) := responseCalibration_joinedProbe f g a * raw (S.wave ((1+k)+m) u) a x
  let V (p : Modes 1 × Modes k) := (f p.1 * g p.2) * raw (S.wave ((1+k)+m) u) (join p.1 p.2) x
  have hUV : U ∘ joinEquiv 1 k = V := by
    funext p
    change f ((joinEquiv 1 k).symm (joinEquiv 1 k p)).1 *
      g ((joinEquiv 1 k).symm (joinEquiv 1 k p)).2 *
        raw (S.wave ((1+k)+m) u) (joinEquiv 1 k p) x = V p
    rw [MeasurableEquiv.symm_apply_apply, joinEquiv_apply]
  have hV : Integrable V ((dm 1).prod (dm k)) := hUV ▸
    ((middle_join_preserving 1 k).integrable_comp_of_integrable
      ((responseCalibration_joinedProbe_memLp hf hg).integrable_mul (hRows s) : Integrable U _))
  change (∫ b, g b * raw (S.wave (k+m) (A u)) b x ∂dm k) = ∫ a, U a ∂dm (1+k)
  rw [← (middle_join_preserving 1 k).integral_comp' U,
    show (fun a => U (joinEquiv 1 k a)) = V from hUV, integral_prod_symm _ hV]
  apply integral_congr_ae
  filter_upwards [hq s] with b hb
  have hb' : S.wave (k+m) (A u) (join b x).1 (join b x).2 =
      ∫ a, f a * raw (S.wave (1+(k+m)) u) a (join b x) ∂dm 1 := hb
  rw [raw, hb', ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    change g b * (D * (f a * raw (S.wave (1+(k+m)) u) a (join b x))) =
      (f a * g b) * raw (S.wave ((1+k)+m) u) (join a b) x
    rw [middle_raw_append]
    ring

end QG.Scalar.Fields
