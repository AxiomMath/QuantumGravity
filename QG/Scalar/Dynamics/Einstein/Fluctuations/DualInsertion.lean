import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport
import QG.Scalar.Dynamics.Einstein.Fluctuations.OrdinaryWords
import QG.Scalar.Geometry.Normalization.CalibrationSignedWaitGraph
import QG.Spectral.Compact

/-! Testing a returned unbounded insertion on finite occupation intervals.
The forward error is paired with the inserted *test* column. The inverse
error acts on the actual operated column. This avoids applying a Stone
operator to the difference of the two propagated inputs. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Scattering Recognition QG.Spectral
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition
open private free_stone from QG.Scalar.Dynamics.Einstein.Fluctuations.OrdinaryWords

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
  {U V : ℕ → Unitary H H} {v a b t r : ℕ → H.E}

def BoundedColumn (v : ℕ → H.E) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ‖v n‖ ≤ C

theorem BoundedColumn.map (ht : BoundedColumn t) (V : ℕ → Unitary H H) :
    BoundedColumn (fun n => V n (t n)) := by
  simpa only [BoundedColumn, LinearIsometryEquiv.norm_map] using ht

theorem BoundedColumn.pair (ht : BoundedColumn t)
    (hv : Tendsto (fun n => ‖v n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪t n,v n⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := ht
  have h := hv.const_mul C
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  exact hC.mono fun n hn => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- Every bounded varying test in any fixed occupation interval. -/
def OccupationTests (S : Sectors H) (v a : ℕ → H.E) : Prop :=
  ∀ N : ℕ, ∀ t : ℕ → H.E, (∀ n, t n ∈ orderedLow S N) → BoundedColumn t →
    Tendsto (fun n => ⟪t n, v n - a n⟫_ℂ) atTop (𝓝 0)

/-- The weak form of the two-ended graph comparison. Both ends use the
same true unitary, including its phase and its inverse. -/
theorem JointTransport.test (h : JointTransport E L U V) (X : Spectrum H)
    (hv : JointColumn E L v) (hb : JointColumn E L b)
    (ha : ∀ᶠ n in atTop, Graph X.operator (U n (v n)) (a n))
    (hba : Tendsto (fun n => ‖b n - a n‖) atTop (𝓝 0))
    (ht : BoundedColumn t) (hr : BoundedColumn r)
    (hV : ∀ n, Graph X.operator (V n (t n)) (V n (r n))) :
    Tendsto (fun n => ⟪t n, (U n).symm (b n)⟫_ℂ - ⟪r n, v n⟫_ℂ) atTop (𝓝 0) := by
  have hlim := ((ht.pair (h.inverse.close b hb)).add ((ht.map V).pair hba)).add
    ((hr.map V).pair (h.close v hv))
  rw [zero_add, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [ha] with n hn
  have hmove : ⟪t n, (V n).symm (b n)⟫_ℂ = ⟪V n (t n), b n⟫_ℂ := by
    rw [← (V n).inner_map_map (t n) ((V n).symm (b n)), LinearIsometryEquiv.apply_symm_apply]
  simp only [inner_sub_right, hmove, LinearIsometryEquiv.inner_map_map,
    symmetricPair (realSymmetric X (f := id) measurable_id) (hV n) hn]
  abel

variable {c : Constants} {x : Realized c} (w : Field x) (S : Sectors x.H)
  (hF : x.F = S.fock c.hbar)

include hF in
private theorem implemented_graph {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (V : Unitary x.H x.H)
    (hV : ∀ s : ℝ, ∀ z, S.displacement (s • f) (V z) = V (S.displacement (s • g) z))
    {t r : x.H.E} (ht : Graph (w.freeΦ g).operator t r) :
    Graph (w.freeΦ f).operator (V t) (V r) := by
  have h := Geometry.signedWait_reference_stone_graph (free_stone w S hF hg)
    (free_stone w S hF hf) V 0 (by
      intro s z
      simp only [hV, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul]) ht
  simp only [sub_zero] at h
  exact h

include hF in
theorem ordinaryTestColumn {N : ℕ} {t : ℕ → x.H.E}
    (ht : ∀ n, t n ∈ orderedLow S N) (htB : BoundedColumn t)
    {g : ℕ → Amp} (hg : ∀ n, Amplitude (g n))
    {A : ℝ} (hA : 0 ≤ A) (hB : ∀ᶠ n in atTop, normAmp (g n) ≤ A) :
    ∃ r : ℕ → x.H.E, (∀ n, Graph (w.freeΦ (g n)).operator (t n) (r n)) ∧
      (∀ n, r n ∈ orderedLow S (N+2)) ∧ BoundedColumn r := by
  obtain ⟨K, hK, h⟩ := ordinaryLetter w S hF N
  choose r hGraph hLow hEstimate using fun n => h (hg n) (ht n)
  obtain ⟨C, hC, hc⟩ := htB
  refine ⟨r, hGraph, hLow, K*A*C, by positivity, ?_⟩
  filter_upwards [hc, hB] with n hn hn'
  exact (hEstimate n).trans (mul_le_mul (mul_le_mul_of_nonneg_left hn' hK) hn
    (norm_nonneg _) (mul_nonneg hK hA))

include hF in
/-- Insert a fixed physical probe and pull it back. The varying fitted
inverse g can be replaced by the limiting inverse j even for a true input
known to agree with a bounded free column only on finite occupations. -/
theorem insert_on_tests {E : Spectrum x.H} {U V : ℕ → Unitary x.H x.H}
    (h : JointTransport E L U V) {f : Amp} (hf : Amplitude f)
    {g j : ℕ → Amp} (hg : ∀ n, Amplitude (g n)) (hj : ∀ n, Amplitude (j n))
    (hgj : Tendsto (fun n => normAmp (g n - j n)) atTop (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ n, normAmp (j n) ≤ B)
    (hV : ∀ n (s : ℝ) z, S.displacement (s • f) (V n z) = V n (S.displacement (s • g n) z))
    {v a b u z : ℕ → x.H.E} (hv : JointColumn E L v) (hb : JointColumn E L b)
    (ha : ∀ᶠ n in atTop, Graph (w.freeΦ f).operator (U n (v n)) (a n))
    (hba : Tendsto (fun n => ‖b n - a n‖) atTop (𝓝 0))
    (hu : BoundedColumn u) (hvu : OccupationTests S v u)
    (hz : ∀ n, Graph (w.freeΦ (j n)).operator (u n) (z n)) :
    OccupationTests S (fun n => (U n).symm (b n)) z := by
  intro N t ht htB
  have hgb : ∀ᶠ n in atTop, normAmp (g n) ≤ 1 + B := by
    filter_upwards [hgj.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hle := norm_add_le_amp (amplitude_sub (hg n) (hj n)) (hj n)
    rw [sub_add_cancel] at hle
    exact hle.trans (add_le_add hn.le (hbound n))
  obtain ⟨r, hr, hrlow, hrB⟩ :=
    ordinaryTestColumn w S hF ht htB hg (by positivity : 0 ≤ 1+B) hgb
  obtain ⟨q, hq, _, _⟩ :=
    ordinaryTestColumn w S hF ht htB hj hB (Eventually.of_forall hbound)
  have hmain := h.test (w.freeΦ f) hv hb ha hba htB hrB fun n =>
    implemented_graph w S hF hf (hg n) (V n) (hV n) (hr n)
  have htail := hvu (N+2) r hrlow hrB
  have hdiff : Tendsto (fun n => ‖r n - q n‖) atTop (𝓝 0) := by
    obtain ⟨C, _, hc⟩ := htB
    obtain ⟨K, hK, hk⟩ := ordinaryLetterDiff w S hF N
    have hlim := (hgj.const_mul K).mul_const C
    rw [mul_zero, zero_mul] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hc] with n hn
    exact (hk (hg n) (hj n) (ht n) (hr n) (hq n)).trans
      (mul_le_mul_of_nonneg_left hn (mul_nonneg hK (Real.sqrt_nonneg _)))
  have hcross := (hu.pair hdiff).star
  rw [star_zero] at hcross
  have hsum := (hmain.add htail).add hcross
  rw [zero_add, zero_add] at hsum
  refine hsum.congr fun n => ?_
  have he := symmetricPair (realSymmetric (w.freeΦ (j n)) (f := id) measurable_id)
    (hq n) (hz n)
  have hstar : star ⟪u n, r n - q n⟫_ℂ = ⟪r n - q n, u n⟫_ℂ := inner_conj_symm _ _
  rw [hstar, inner_sub_left, he, inner_sub_right, inner_sub_right]
  abel

end QG.Scalar.Dynamics.Einstein
