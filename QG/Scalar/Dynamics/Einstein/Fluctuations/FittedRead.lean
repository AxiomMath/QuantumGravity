import QG.Scalar.Dynamics.Einstein.Fluctuations.DualInsertion
import QG.Scalar.Fields.Operators.MarkedCentering

/-! Applied columns at one signed mark. The scalar in the fitted
displacement is removed exactly, then the vacuum test identifies the
error in this scalar relative to the measured quantum mean. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Scattering Recognition QG.Spectral
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {S : Sectors x.H}
  {T : History → Tangent} {L : ℕ → ℝ} {h : ℕ → History} {f : Amp}

/-- Specialize the common mark transport to one fixed probe. -/
structure FittedRead (w : Field x) (S : Sectors x.H) (T : History → Tangent)
    (L : ℕ → ℝ) (h : ℕ → History) (f : Amp) where
  y : ℕ → Amp
  V : ℕ → Unitary x.H x.H
  g : ℕ → Amp
  centre : ∀ n, Amplitude (toAmp c (y n))
  flight : JointTransport (S.jointEnergy c.hbar 1) L (fun n => cutRun w (L n) (h n) (y n)) V
  label : ∀ n, Amplitude (g n)
  limit : Tendsto (fun n => normAmp (g n - (T (h n)).inverse f)) atTop (𝓝 0)
  implements : ∀ n (s : ℝ) z,
    S.displacement (s • f) (V n z) = V n (S.displacement (s • g n) z)

theorem MarkTransport.read {e : Canonical.Background x}
    (ht : MarkTransport w e S T L h) (hf : Probe c f) :
    ∃ R : FittedRead w S T L h f, (∀ n, Amplitude (R.y n)) ∧
      Tendsto (fun n => normAmp (R.y n - Canonical.follow e (h n))) atTop (𝓝 0) := by
  obtain ⟨y, V, hY, hLim, hy, hV, hp⟩ := ht
  obtain ⟨g, hg, hg', hi⟩ := hp f hf
  exact ⟨⟨y, V, g, hy, hV, hg, hg', hi⟩, hY, hLim⟩

private theorem shifted_expectation {L : ℝ} (hL : 0 < L) {d : History}
    (hf : Amplitude f) {m : ℝ} {y : x.H.E}
    (hy : Graph (shifted (w.Φ (dilate L f)) m) (run w L d x.o) y) :
    (⟪run w L d x.o, y⟫_ℂ).re = L * Zmean w L d f - m := by
  let v := run w L d x.o
  let z := L⁻¹ • (y + m • v)
  have hv : ‖v‖ = 1 := ((run w L d).norm_map _).trans (vacuum_norm x)
  have hz : L • z + -m • v = y := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, neg_smul, add_neg_cancel_right]
  have hD : Graph (w.Φ (dilate L f)).operator v (L • z) :=
    (shiftGraph _ (-m) _ _).mp (by simpa only [hz, shifted, sub_eq_add_neg] using hy)
  have hR := (marked_dilated_graph w hL hf v z).mp hD
  change (⟪v, y⟫_ℂ).re = _
  rw [← hz, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [operatorPair hR]
  simp [Zmean, rawMean, ScalarModel.firstMoment, v, sub_eq_add_neg]

namespace FittedRead

variable (R : FittedRead w S T L h f)
  {A : Shear c} {B : WhiteBasis} (hx : x.θ.boundary = A.boundary S B)
  (hF : x.F = S.fock c.hbar) (hPos : ∀ n, 0 < L n) (hf : Probe c f)
  (hInsert : CutInsertion w S L f)
  {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ n, normAmp ((T (h n)).inverse f) ≤ M)

include hx hF hPos hf hInsert hM hBound in
/-- Operate at the actual end, compare to an ordinary column at the
fitted end, and undo the same signed flight on the operated input. -/
theorem insert {v u z : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (hu : BoundedColumn u) (hvu : OccupationTests S v u)
    (hz : ∀ n, Graph (w.freeΦ ((T (h n)).inverse f)).operator (u n) (z n)) :
    ∃ b, JointColumn (S.jointEnergy c.hbar 1) L b ∧
      (∀ᶠ n in atTop, Graph (shifted (w.Φ (dilate (L n) f)) (L n * ell c f (R.y n)))
        (run w (L n) (h n) (cutEntry x (L n) (v n)))
        (run w (L n) (h n) (cutEntry x (L n) (b n)))) ∧
      OccupationTests S b z := by
  let U (n : ℕ) := cutRun w (L n) (h n) (R.y n)
  obtain ⟨a, b, hb, ha, hba⟩ := hInsert _ (R.flight.forward _ hv)
  refine ⟨fun n => (U n).symm (b n), R.flight.backward _ hb, ?_,
    insert_on_tests w S hF R.flight hf.1 R.label (fun n => mapValid (T (h n)).continuous.2 hf.1)
      R.limit hM hBound R.implements hv hb (ha.mono fun _ h => h.1) hba hu hvu hz⟩
  filter_upwards [ha] with n hn
  have hShift := marked_physical_displaced_graph w A S B hx (hPos n) hf.1 (R.centre n) hn.2
  let Q := cutFrame w (L n) (R.y n)
  have he (t : x.H.E) : run w (L n) (h n) (cutEntry x (L n) t) = Q (U n t) :=
    (Q.apply_symm_apply _).symm
  rw [he, he, LinearIsometryEquiv.apply_symm_apply]
  exact hShift

/-- Error in the fitted subtraction in fluctuation units. -/
def offset (n : ℕ) := L n * Zmean w (L n) (h n) f - L n * ell c f (R.y n)

include hx hF hPos hf hInsert hM hBound in
theorem offset_limit (hJ : x.J x.o = x.o) (hL : Tendsto L atTop atTop) :
    Tendsto R.offset atTop (𝓝 0) := by
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hv : JointColumn (S.jointEnergy c.hbar 1) L (fun _ => x.o) := by
    rw [ho]
    exact JointColumn.vacuum S c.hbar hL
  have hbo : BoundedColumn (fun _ : ℕ => x.o) :=
    ⟨1, zero_le_one, Eventually.of_forall fun _ => (vacuum_norm x).le⟩
  have he : OccupationTests S (fun _ => x.o) (fun _ => x.o) := by
    intro N t _ _
    simp
  choose z hz hz₀ using fun n =>
    ordinaryVacuum w S hF (mapValid (T (h n)).continuous.2 hf.1)
  obtain ⟨b, _, hb, hp⟩ := R.insert hx hF hPos hf hInsert hM hBound hv hbo he hz
  have hlim := hp 0 (fun _ => x.o) (fun _ => ho.symm ▸ orderedLow_vac S) hbo
  have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp hlim
  rw [Complex.zero_re] at hre
  refine hre.congr' ?_
  filter_upwards [hb] with n hn
  change (⟪x.o, b n - z n⟫_ℂ).re = R.offset n
  rw [cutEntry_vacuum hJ (hPos n)] at hn
  rw [inner_sub_right, hz₀, sub_zero, ← (cutEntry x (L n)).inner_map_map,
    cutEntry_vacuum hJ (hPos n), ← (run w (L n) (h n)).inner_map_map]
  exact shifted_expectation (hPos n) hf.1 hn

end FittedRead

end QG.Scalar.Dynamics.Einstein
