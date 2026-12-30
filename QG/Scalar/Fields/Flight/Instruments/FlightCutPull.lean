import QG.Scalar.Fields.Operators.MarkedInstantaneous
import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport

/-! The singleton physical flight on the same signed cut as II. The
phase in the returned operator uses the fitted physical displacement. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Spectral QG.Scalar.Dynamics.Einstein QG.Scalar.Laboratory
open private marked_field_commute from QG.Scalar.Fields.Operators.MarkedInstantaneous

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

/-- The true flight is exactly conjugation of the scaled cut Weyl by the displaced run,
with the character of `sp:III:first-return` removed. The comparison vector is arbitrary and
the time has either sign. -/
theorem flight_cut_pull_norm (w : Field x)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {l : ℝ} (hl : 0 < l) (z : Label) (t : ℝ)
    {y f : Amp} (hy : Amplitude (toAmp c y)) (hf : Amplitude f) (v u : x.H.E) :
    let U := cutRun w l [(z,t)] y
    ‖(cis (-2*l*(pairAmp (toAmp c y) f).im) • (faceFlight w z l t).pull
      (unitaryOp (w.W (dilate l f)))) v - u‖ =
      ‖(S.scaling l).symm (A.W S B (dilate l f) (S.scaling l (U v))) - U u‖ := by
  intro U
  let P := (cutEntry x l).trans (run w l [(z,t)])
  let D := w.W (l • dilate l (toAmp c y))
  let W := w.W (dilate l f)
  let a := (pairAmp (toAmp c y) f).im
  have hPull : (faceFlight w z l t).pull (unitaryOp W) v = P.symm (W (P v)) := by
    rw [faceFlight_pull]
    rfl
  have he (q : x.H.E) : P q = D (cutEntry x l (U q)) :=
    ((cutFrame w l y).apply_symm_apply _).symm
  have hPair : 2 * (pairAmp (l • dilate l (toAmp c y)) (dilate l f)).im = 2*l*a := by
    change 2 * (pairAmp ((l : ℂ) • dilate l (toAmp c y)) (dilate l f)).im = _
    rw [pair_smul_left,Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,dilate_pair hl]
    exact (mul_assoc _ _ _).symm
  have hW (q : x.H.E) : W (D q) = cis (2*l*a) • D (W q) := by
    rw [← hPair]
    exact marked_field_commute w A S B hx (dilate_valid hl hf)
      (line_valid (dilate_valid hl hy) l) q
  have hEntry (q : x.H.E) : W (cutEntry x l q) =
      cutEntry x l ((S.scaling l).symm (A.W S B (dilate l f) (S.scaling l q))) := by
    rw [cutEntry,hF]
    change w.W (dilate l f) (x.J (S.scaling l q)) =
      x.J (S.scaling l ((S.scaling l).symm _))
    rw [field_action x A S B hx w (dilate_valid hl hf),LinearIsometryEquiv.apply_symm_apply]
  have hc : cis (-2*l*a) * cis (2*l*a) = 1 := by
    rw [cis,cis,← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  change ‖cis (-2*l*a) • (faceFlight w z l t).pull (unitaryOp W) v - u‖ = _
  rw [hPull,← P.norm_map,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply,
    he v,he u,hW,smul_smul,hc,one_smul,hEntry,← map_sub,LinearIsometryEquiv.norm_map,
    ← map_sub,LinearIsometryEquiv.norm_map]

/-- Two isometries close on the fixed joint graph core are close on
each fixed Hilbert vector, even when both isometries move. -/
theorem flight_joint_compare {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {l : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    (U V : ℕ → Unitary H H)
    (hCore : ∀ v : H.E, JointColumn (S.jointEnergy h 1) l (fun _ => v) →
      Tendsto (fun n => ‖U n v - V n v‖) atTop (𝓝 0)) (v : H.E) :
    Tendsto (fun n => ‖U n v - V n v‖) atTop (𝓝 0) := by
  let E := S.jointEnergy h 1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 3 := by positivity
  let w : (E.power 0).domain := ⟨v,((powerZero E v v).mpr rfl).choose⟩
  obtain ⟨b,hb,hApprox⟩ := (S.joint_power_core hh zero_le_one (le_refl (0:ℝ))).2 w _ hp
  have hd : ‖v-b.val‖ < ε/3 := (sq_lt_sq₀ (norm_nonneg _) hp.le).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hApprox)
  have hJ : JointColumn E l (fun _ => b.val) := by
    intro m p hp
    let a : (E.power m).domain :=
      ⟨b.val,(S.joint_power_core hh zero_le_one (Nat.cast_nonneg m)).1 hb⟩
    refine ⟨‖(E.power m) a‖,norm_nonneg _,?_⟩
    filter_upwards [hl.eventually (eventually_ge_atTop 1)] with n hn
    exact ⟨_,⟨a.property,rfl⟩,le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow hn hp.le)⟩
  filter_upwards [(hCore b.val hJ).eventually (gt_mem_nhds hp)] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V n b.val) _).trans_lt ?_
  apply (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ (U n b.val) _) _).trans_lt
  rw [← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometryEquiv.norm_map,
    norm_sub_rev b.val]
  linarith only [hd,hn]

end QG.Scalar.Fields
