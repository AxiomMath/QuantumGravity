import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedRead

/-! The measured scalar can be subtracted at each stage of the ordered
word. The true suffix need only be controlled on the joint graph. Its
finite-occupation tests supply the bounded part of the scalar error. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Scattering Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem recenter_tests {H : Hilbert} {S : Sectors H}
    {v u b z : ℕ → H.E} {q : ℕ → ℂ} (hq : Tendsto q atTop (𝓝 0))
    (hu : BoundedColumn u) (hvu : OccupationTests S v u) (hbz : OccupationTests S b z) :
    OccupationTests S (fun n => b n - q n • v n) z := by
  intro N t ht htB
  have hqu : Tendsto (fun n => ‖q n • u n‖) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := hu
    have h := hq.norm.mul_const C
    rw [norm_zero, zero_mul] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [hC] with n hn
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  have hlim := ((hbz N t ht htB).sub (hq.mul (hvu N t ht htB))).sub (htB.pair hqu)
  rw [zero_mul, sub_zero, sub_zero] at hlim
  refine hlim.congr fun n => ?_
  simp only [inner_sub_right, inner_smul_right, mul_sub]
  abel

private theorem recenter_graph {H : Hilbert} {X : Spectrum H} {v b : H.E} {m : ℝ}
    (h : Graph (shifted X m) v b) (a : ℝ) :
    Graph (shifted X a) v (b - (a-m) • v) := by
  have hX : Graph X.operator v (b + m • v) := (shiftGraph X (-m) v _).mp (by
    simpa only [neg_smul, add_neg_cancel_right, shifted, sub_eq_add_neg] using h)
  have h' := (shiftGraph X (-a) v _).mpr hX
  rw [show b - (a-m) • v = b + m • v + -a • v by rw [sub_smul, neg_smul]; abel]
  simpa only [shifted, sub_eq_add_neg] using h'

variable {c : Constants} {x : Realized c} {w : Field x} {S : Sectors x.H}
  {T : History → Tangent} {L : ℕ → ℝ} {h : ℕ → History} {f : Amp}

private theorem centered_graph {l : ℝ} (hl : 0 < l) {d : History} (hf : Amplitude f)
    {v y : x.H.E}
    (h : Graph (shifted (w.Φ (dilate l f)) (l * Zmean w l d f))
      (run w l d v) (run w l d y)) :
    Targets.Evaluates (centered w l (d, f)) v y := by
  have ht := marked_centered_evaluates w hl (d,f) hf
    ((x.F.scaling l).symm v) ((x.F.scaling l).symm y)
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] at ht
  exact ht.mpr h

/-- Insert one original centred test with the *measured* mean, retaining
both its full maximal graph and the comparison against all ordinary
bounded tests of any fixed finite occupation. -/
theorem FittedRead.measured (R : FittedRead w S T L h f)
    {A : Shear c} {B : WhiteBasis} (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (hPos : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) (hf : Probe c f)
    (hInsert : CutInsertion w S L f)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ n, normAmp ((T (h n)).inverse f) ≤ M)
    {v u z : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (hu : BoundedColumn u) (hvu : OccupationTests S v u)
    (hz : ∀ n, Graph (w.freeΦ ((T (h n)).inverse f)).operator (u n) (z n)) :
    ∃ y, JointColumn (S.jointEnergy c.hbar 1) L y ∧ OccupationTests S y z ∧
      ∀ᶠ n in atTop, Targets.Evaluates (centered w (L n) (h n, f))
        (cutEntry x (L n) (v n)) (cutEntry x (L n) (y n)) := by
  obtain ⟨b, hb, hGraph, hbz⟩ := R.insert hx hF hPos hf hInsert hM hBound hv hu hvu hz
  let q (n : ℕ) : ℂ := R.offset n
  have hq : Tendsto q atTop (𝓝 0) := by
    have h := R.offset_limit hx hF hPos hf hInsert hM hBound hJ hL
    have hlim := (Complex.continuous_ofReal.tendsto 0).comp h
    rw [Complex.ofReal_zero] at hlim
    exact hlim
  have hBounded : ∀ᶠ n in atTop, ‖q n‖ ≤ 1 := hq.norm.eventually_le_const (by simp)
  refine ⟨fun n => b n - q n • v n, hb.sub (hv.smul zero_le_one hBounded),
    recenter_tests hq hu hvu hbz, ?_⟩
  filter_upwards [hGraph] with n hn
  apply centered_graph (hPos n) hf.1
  rw [map_sub, map_smul, map_sub, map_smul]
  simpa only [q, offset, Complex.coe_smul] using
    recenter_graph hn (L n * Zmean w (L n) (h n) f)

end QG.Scalar.Dynamics.Einstein
