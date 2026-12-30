import QG.Scalar.Dynamics.Einstein.MarkedWords.CutDisplacement
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedRead

/-! The centred Weyl letter on the same cuts as the measured graph
insertion. Only the actual unit-norm Weyl suffixes enter the phase error. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Recognition
open private marked_field_commute instantaneous_pair_toAmp
  from QG.Scalar.Fields.Operators.MarkedInstantaneous

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {w : Field x} {S : Sectors x.H}
  {T : History → Tangent} {L : ℕ → ℝ} {h : ℕ → History} {f : Amp}
  {A : Shear c} {B : WhiteBasis}

theorem CutInsertion.displacement (hi : CutInsertion w S L f) (hF : x.F = S.fock c.hbar)
    (hPos : ∀ n, 0 < L n) (hf : Probe c f) :
    ∀ v : ℕ → x.H.E, JointColumn (S.jointEnergy c.hbar 1) L v →
      JointColumn (S.jointEnergy c.hbar 1) L (fun n => S.displacement f (v n)) ∧
      Tendsto (fun n => ‖w.W (dilate (L n) f) (cutEntry x (L n) (v n)) -
        cutEntry x (L n) (S.displacement f (v n))‖) atTop (𝓝 0) := by
  have he (n : ℕ) : cutEntry x (L n) = (S.scaling (L n)).trans x.J := by
    rw [cutEntry, hF]
    rfl
  simp only [he]
  apply cutDisplacement_of_insertion S hPos w hF hf
  intro v hv
  obtain ⟨a,b,_,hGraph,he'⟩ := hi v hv
  exact ⟨a,b,by simpa only [he] using hGraph,he'⟩

private theorem phase_at_cut (hx : x.θ.boundary = A.boundary S B)
    {l : ℝ} (hl : 0 < l) {y : Amp} (hy : Amplitude (toAmp c y)) (hf : Amplitude f)
    (d : History) (v : x.H.E) :
    run w l d (fluctuation w l (d,f) (cutEntry x l v)) =
      cis (-(l * Zmean w l d f - l * ell c f y)) •
        w.W (l • dilate l (toAmp c y))
          (w.W (dilate l f) (cutEntry x l (cutRun w l d y v))) := by
  let D := w.W (l • dilate l (toAmp c y))
  let P := run w l d
  have he : P (cutEntry x l v) = D (cutEntry x l (cutRun w l d y v)) :=
    ((cutFrame w l y).apply_symm_apply _).symm
  have hs : 2 * (pairAmp (l • dilate l (toAmp c y)) (dilate l f)).im = l * ell c f y := by
    change 2 * (pairAmp ((l : ℂ) • dilate l (toAmp c y)) (dilate l f)).im = _
    rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, dilate_pair hl, ell, instantaneous_pair_toAmp]
    ring
  change P (cis (-l * Zmean w l d f) •
    P.symm (w.W (dilate l f) (P (cutEntry x l v)))) = _
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, he]
  dsimp only [D]
  rw [marked_field_commute w A S B hx (dilate_valid hl hf)
    (line_valid (dilate_valid hl hy) l), hs, smul_smul]
  congr 1
  rw [cis, cis, cis, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The same fitted inverse used on the adjoint test graph supplies
the measured displacement on every unit controlled suffix. -/
theorem FittedRead.displacement (R : FittedRead w S T L h f)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (hPos : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) (hf : Probe c f)
    (hi : CutInsertion w S L f)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ n, normAmp ((T (h n)).inverse f) ≤ M)
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (hN : ∀ n, ‖v n‖ = 1) :
    JointColumn (S.jointEnergy c.hbar 1) L (fun n => S.displacement (R.g n) (v n)) ∧
      Tendsto (fun n => ‖fluctuation w (L n) (h n,f) (cutEntry x (L n) (v n)) -
        cutEntry x (L n) (S.displacement (R.g n) (v n))‖) atTop (𝓝 0) := by
  let U (n : ℕ) := cutRun w (L n) (h n) (R.y n)
  let I (n : ℕ) := cutEntry x (L n)
  let z (n : ℕ) := S.displacement (R.g n) (v n)
  have he (n : ℕ) : S.displacement f (R.V n (v n)) = R.V n (z n) := by
    simpa only [one_smul, z] using R.implements n 1 (v n)
  have hz : JointColumn (S.jointEnergy c.hbar 1) L z := by
    have h := (hi.displacement hF hPos hf _ (R.flight.leading v hv)).1
    simpa only [he, LinearIsometryEquiv.symm_apply_apply] using R.flight.reverse _ h
  refine ⟨hz, ?_⟩
  have hphase : Tendsto (fun n => ‖cis (-R.offset n) - 1‖) atTop (𝓝 0) := by
    have hc : Continuous fun t : ℝ => ‖cis (-t) - 1‖ := by unfold cis; fun_prop
    have h0 := R.offset_limit hx hF hPos hf hi hM hBound hJ hL
    simpa [Function.comp_def, cis] using (hc.tendsto 0).comp h0
  have hprobe := (hi.displacement hF hPos hf _ (R.flight.forward v hv)).2
  have hlim := ((hphase.add hprobe).add (R.flight.close v hv)).add (R.flight.close z hz)
  rw [zero_add, zero_add, zero_add] at hlim
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro n
  let P := run w (L n) (h n)
  let D := w.W (L n • dilate (L n) (toAmp c (R.y n)))
  let W := w.W (dilate (L n) f)
  let a := W (I n (U n (v n)))
  let b := I n (S.displacement f (U n (v n)))
  let d := I n (R.V n (z n))
  let u := I n (U n (z n))
  let α := cis (-R.offset n)
  have hP : P (I n (z n)) = D u :=
    ((cutFrame w (L n) (R.y n)).apply_symm_apply _).symm
  have hα : ‖α • a - a‖ = ‖α - 1‖ := by
    rw [show α • a - a = (α - 1) • a by rw [sub_smul, one_smul], norm_smul]
    simp only [a, LinearIsometryEquiv.norm_map, hN, mul_one]
  have hbd : ‖b - d‖ = ‖U n (v n) - R.V n (v n)‖ := by
    dsimp only [b, d]
    rw [← he, ← map_sub, LinearIsometryEquiv.norm_map, ← map_sub,
      LinearIsometryEquiv.norm_map]
  have hdu : ‖d - u‖ = ‖U n (z n) - R.V n (z n)‖ := by
    dsimp only [d, u]
    rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
  rw [← P.norm_map (_ - _), map_sub, phase_at_cut hx (hPos n) (R.centre n) hf.1]
  change ‖α • D a - P (I n (z n))‖ ≤ _
  rw [hP, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub _ d _).trans (add_le_add ?_ hdu.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans (add_le_add ?_ hbd.le)
  exact (norm_sub_le_norm_sub_add_norm_sub _ a _).trans (add_le_add hα.le le_rfl)

end QG.Scalar.Dynamics.Einstein
