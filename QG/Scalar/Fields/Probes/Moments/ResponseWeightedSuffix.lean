import QG.Scalar.Fields.Probes.Moments.ResponseWeightedNormal
import QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion

/-! Identification of the sandwiched Fock form on the exact signed suffix
    and its unsandwiched value on the sector moment graphs. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Boson.Removal
open private responseActualMarkLetters responseWordUnitary_append from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_labSuffix from QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion

/-- The coefficient of the sector moment power, independent of spin. -/
def responseMomentSector {n : ℕ} (d : ℕ) (k : Shell n) : ℝ :=
  Real.sqrt ((1 + ∑ i, responseRemovalLeg (k i)) ^ d)

/-- The moment graph in sector coordinates, using the actual Fock wave map. -/
def ResponseMomentGraph {H : Hilbert} (S : Sectors H) (d : ℕ) (v z : H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, S.wave n z k = (responseMomentSector d k : ℂ) • S.wave n v k

private theorem response_raw_moment {H : Hilbert} (S : Sectors H) {d n : ℕ} {v z : H.E}
    (h : ResponseMomentGraph S d v z) : ∀ᵐ p ∂(dm d).prod (dm n),
    raw (S.wave (d + n) z) p.1 p.2 = (responseMomentPower d (join p.1 p.2) : ℂ) *
      raw (S.wave (d + n) v) p.1 p.2 := by
  filter_upwards [ae_join (d := d) (n := n) (h (d + n))] with p hp
  simp only [raw, hp, Pi.smul_apply, smul_eq_mul]
  change _ * ((responseMomentPower d (join p.1 p.2) : ℂ) * _) = _
  ring

private theorem response_moment_ne_zero {n : ℕ} (d : ℕ) (a : Modes n) :
    (responseMomentPower d a : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold responseMomentPower Removal.J
  have h : 0 ≤ ∑ i, responseRemovalLeg (a.1 i) :=
    Finset.sum_nonneg fun _ _ => responseRemovalLeg_nonneg _
  positivity

/-- Inserting the moment-graph vectors cancels the inverse factors of the
    sandwiched kernel on the same incoming and outgoing modes. -/
theorem response_unsandwich_normal {H : Hilbert} (S : Sectors H) {d e : ℕ}
    (K : Modes d × Modes e → ℂ) {v w z y : H.E}
    (hv : ResponseMomentGraph S d v z) (hw : ResponseMomentGraph S e w y) :
    Removal.form S (responseSandwichedKernel K) z y = Removal.normal S K v w := by
  unfold Removal.form Removal.normal
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [
    (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (response_raw_moment S (n := n) hv),
    (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (response_raw_moment S (n := n) hw)] with p hp hq
  simp only [responseSandwichedKernel, hp, hq, map_mul, Complex.conj_ofReal, entry]
  field_simp [response_moment_ne_zero d (join p.1.1 p.2), response_moment_ne_zero e (join p.1.2 p.2)]

private theorem response_normal_graph_bound {H : Hilbert} (S : Sectors H) {d e : ℕ} (h : d + e = 2)
    {K : Modes d × Modes e → ℂ}
    (hK : AEStronglyMeasurable K ((dm d).prod (dm e)))
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2))
    (hW : MemLp (responseWeightedModes K) 2 ((dm d).prod (dm e))) :
    ∀ {v w z y : H.E}, ResponseMomentGraph S d v z → ResponseMomentGraph S e w y →
      ‖Removal.normal S K v w‖ ≤ (9 * responseEdgeFactor ^ 2 *
        Real.sqrt (∫ p, ‖responseWeightedModes K p‖ ^ 2 ∂(dm d).prod (dm e))) * ‖z‖ * ‖y‖ := by
  obtain ⟨T, hT, heq⟩ := response_sandwiched_normal S h hK hSupport hW
  intro v w z y hv hw
  rw [← response_unsandwich_normal S K hv hw, ← heq]
  calc
    _ ≤ ‖z‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm ‖z‖]
      gcongr

variable {c : Constants} {x : Realized c}

/-- The same matrix-element estimate on the actual signed, marked suffix.
    The fixed initial dilation is passed to the incoming vector and the
    generator acts in the installed cut coordinates. -/
theorem response_normal_signed_suffix (w : Field x) (S : Sectors x.H)
    (s : TestsAtMarks) (L b : ℝ) {front rear : List (ResponseLetter x)} {f : Amp}
    (hs : responseExperimentLetters w L s = front ++ Sum.inr f :: rear)
    {d e : ℕ} (h : d + e = 2) {K : Modes d × Modes e → ℂ}
    (hK : AEStronglyMeasurable K ((dm d).prod (dm e)))
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2))
    (hW : MemLp (responseWeightedModes K) 2 ((dm d).prod (dm e))) :
    ∃ front' rear' : List (ResponseLetter x),
      s.flatMap (responseActualMarkLetters w L) = front' ++ Sum.inr f :: rear' ∧
      rear = rear' ++ [Sum.inl (x.F.scaling L)] ∧
      ∀ {v u z y : x.H.E}, ResponseMomentGraph S d (x.J.symm v) z →
        ResponseMomentGraph S e (x.J.symm (responseWordUnitary w b rear' (x.F.scaling L u))) y →
        ‖Removal.normal S K (x.J.symm v) (x.J.symm (responseWordUnitary w b rear u))‖ ≤
          (9 * responseEdgeFactor ^ 2 *
            Real.sqrt (∫ p, ‖responseWeightedModes K p‖ ^ 2 ∂(dm d).prod (dm e))) * ‖z‖ * ‖y‖ := by
  obtain ⟨front', rear', hl, hr⟩ := response_labSuffix w L s hs
  refine ⟨front', rear', hl, hr, fun {v u z y} hv hw => ?_⟩
  rw [hr, responseWordUnitary_append]
  have he (u : x.H.E) : responseWordUnitary w b [Sum.inl (x.F.scaling L)] u = x.F.scaling L u := by
    rfl
  rw [he]
  exact response_normal_graph_bound S h hK hSupport hW hv hw

end QG.Scalar.Fields
