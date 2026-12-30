import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Additivity and scalar multiplication for mixed Ward jets. -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

private theorem ward_timeJet_contDiffAt {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {m : ℕ∞ω}
    (k : ℕ) (hf : ContDiffAt ℝ (m + k) f q) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ => iteratedDeriv k (fun t => f (t,p.2)) p.1) q := by
  induction k generalizing m with
  | zero => simpa only [Nat.cast_zero, add_zero, iteratedDeriv_zero] using hf
  | succ k ih =>
    let F (p : ℝ × ℝ) := iteratedDeriv k (fun t => f (t,p.2)) p.1
    have hF : ContDiffAt ℝ (m + 1) F q :=
      ih (by simpa only [Nat.cast_succ, add_assoc, add_comm (1 : ℕ∞ω)] using hf)
    let φ (pt : (ℝ × ℝ) × ℝ) := (pt.2,pt.1.2)
    have hφ : ContDiffAt ℝ (m + 1) φ (q,q.1) :=
      contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)
    have hJoint : ContDiffAt ℝ (m + 1)
        (Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) => F (t,p.2))) (q,q.1) :=
      hF.comp (q,q.1) hφ
    simp only [iteratedDeriv_succ]
    change ContDiffAt ℝ m (fun p : ℝ × ℝ => fderiv ℝ (fun t => F (t,p.2)) p.1 1) q
    exact (hJoint.fderiv contDiffAt_fst le_rfl).clm_apply contDiffAt_const

def flightFrameWardMixedJet (n k : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedDeriv n (fun r => iteratedDeriv k (fun t => f (t,r)) q.1) q.2

theorem flight_frame_ward_mixed_add {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (n k : ℕ)
    (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g q) :
    flightFrameWardMixedJet n k (fun p => f p + g p) q =
      flightFrameWardMixedJet n k f q + flightFrameWardMixedJet n k g q := by
  let T (F : ℝ × ℝ → ℝ) (r : ℝ) := iteratedDeriv k (fun t => F (t,r)) q.1
  have hT {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ ∞ F q) :
      ContDiffAt ℝ n (T F) q.2 := by
    have hJoint := ward_timeJet_contDiffAt (m := (n : ℕ∞ω)) k
      (by simpa only [Nat.cast_add] using (contDiffAt_infty.mp hF) (n+k))
    exact hJoint.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hLine : ContinuousAt (fun r : ℝ => (q.1,r)) q.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hAdd : T (fun p => f p + g p) =ᶠ[𝓝 q.2] fun r => T f r + T g r := by
    filter_upwards [hLine.tendsto.eventually (((contDiffAt_infty.mp hf) k).eventually (by simp)),
      hLine.tendsto.eventually (((contDiffAt_infty.mp hg) k).eventually (by simp))] with r hrf hrg
    exact iteratedDeriv_fun_add
      (hrf.comp q.1 (contDiffAt_id.prodMk contDiffAt_const))
      (hrg.comp q.1 (contDiffAt_id.prodMk contDiffAt_const))
  exact ((hAdd.iteratedDeriv n).eq_of_nhds).trans (iteratedDeriv_fun_add (hT hf) (hT hg))

theorem flight_frame_ward_mixed_scale (n k : ℕ) (a : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    flightFrameWardMixedJet n k (fun p => a * f p) q =
      a * flightFrameWardMixedJet n k f q := by
  simp only [flightFrameWardMixedJet, iteratedDeriv_const_mul_field]

end QG.Scalar.Fields
