import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedExpansion
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! A product of signed waits in moving cut frames. Every prefix uses
the actual kick, including its Weyl phase. After the last letter the
default zero impulse and zero duration leave the physical prefix fixed. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Fields Boson
open private marked_field_zero from QG.Scalar.Fields.Operators.MarkedInstantaneous

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

private def cutImpulse (w : Field x) (L : ℝ) (y : Amp) (z : Label) : Unitary x.H x.H :=
  ((cutFrame w L y).trans (w.W (L • dilate L (amplitude c.hbar z)))).trans
    (cutFrame w L (y + energyData c z)).symm

private theorem impulse_transport (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    {L : ℕ → ℝ} (hp : ∀ n, 0 < L n) {y : ℕ → Amp}
    (hy : ∀ n, Amplitude (toAmp c (y n))) (z : ℕ → Label) :
    let K := fun n => cutImpulse w (L n) (y n) (z n)
    JointTransport (S.jointEnergy c.hbar 1) L K K ∧
      ∀ n (f : Amp) v, S.displacement f (K n v) = K n (S.displacement f v) := by
  intro K
  choose ω hω hK using fun n => cutFrame_kick w A S B hx (hp n) (hy n) (z n)
  have hOne (n : ℕ) (v : x.H.E) : K n v = ω n • v := by
    simp only [K, cutImpulse, LinearIsometryEquiv.trans_apply, hK, map_smul,
      LinearIsometryEquiv.symm_apply_apply]
  have hInv (n : ℕ) (v : x.H.E) : (K n).symm v = (ω n)⁻¹ • v := by
    have hne : ω n ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
    apply (K n).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hOne, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hForward : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      JointColumn (S.jointEnergy c.hbar 1) L (fun n => K n (v n)) := by
    intro v hv
    simp only [hOne]
    exact hv.smul zero_le_one (Eventually.of_forall fun n => (hω n).le)
  have hBack : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      JointColumn (S.jointEnergy c.hbar 1) L (fun n => (K n).symm (v n)) := by
    intro v hv
    simp only [hInv]
    exact hv.smul zero_le_one (Eventually.of_forall fun n => by rw [norm_inv, hω, inv_one])
  refine ⟨⟨hForward, hBack, hForward, hBack, ?_⟩, ?_⟩
  · intro v _
    simpa only [sub_self, norm_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  · intro n f v
    rw [hOne, hOne, map_smul]

private theorem run_take_step (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    (L : ℝ) (h : History) (i : ℕ) (v : x.H.E) :
    run w L (h.take (i+1)) v =
      x.wait (L * waitTime h i) (w.W (L • dilate L (amplitude c.hbar (h[i]?.getD (0,0)).1))
        (run w L (h.take i) v)) := by
  by_cases hi : i < h.length
  · rw [List.take_succ_eq_append_getElem hi]
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil,
      LinearIsometryEquiv.trans_apply, waitTime, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hd : dilate L (0 : Amp) = 0 := by funext k j; simp [dilate]
    simp only [List.take_of_length_le (show h.length ≤ i + 1 by omega),
      List.take_of_length_le (le_of_not_gt hi), waitTime,
      List.getElem?_eq_none (le_of_not_gt hi), Option.getD_none, amplitude_zero_label, hd,
      smul_zero, marked_field_zero w A S B hx, mul_zero, marked_wait_zero]

/-- The fitted inverse at the end of the prefix acts first on the label. -/
def signedPull (R : ℕ → ℕ → Tangent) : ℕ → ℕ → Amp → Amp
  | 0, _, f => f
  | i+1, n, f => signedPull R i n ((R i n).inverse f)

private theorem signedPull_valid (R : ℕ → ℕ → Tangent) (i n : ℕ)
    {f : Amp} (hf : Amplitude f) : Amplitude (signedPull R i n f) := by
  induction i generalizing f with
  | zero => exact hf
  | succ i ih =>
    exact ih (Geometry.DifferenceProof.mapValid (R i n).continuous.2 hf)

/-- Each waiting period starts immediately after adding the kick in the
physical coordinate. Its scalar phase can be chosen separately on each
segment. The displaced comparison uses the inverse of that segment. -/
def SignedSegments (w : Field x) (S : Sectors x.H) (L : ℕ → ℝ) (h : ℕ → History)
    (N : ℕ) (y : ℕ → ℕ → Amp) (R : ℕ → ℕ → Tangent) : Prop :=
  ∀ i < N,
    let t := fun n => waitTime (h n) i
    let a := fun n => y i n + energyData c ((h n)[i]?.getD (0,0)).1
    let b := y (i+1)
    ∃ V : ℕ → Unitary x.H x.H,
      JointTransport (S.jointEnergy c.hbar 1) L (fun n => cutWait w (L n) (t n) (a n) (b n)) V ∧
      ∀ n f, Amplitude f → ∀ (s : ℝ) v,
        S.displacement (s • f) (V n v) = V n (S.displacement (s • (R i n).inverse f) v)

variable {L : ℕ → ℝ} {h : ℕ → History} {N : ℕ} {y : ℕ → ℕ → Amp}
    {R : ℕ → ℕ → Tangent}

theorem SignedSegments.product (hx : x.θ.boundary = A.boundary S B)
    (hp : ∀ n, 0 < L n) (hZero : ∀ n, y 0 n = 0)
    (hy : ∀ i ≤ N, ∀ n, Amplitude (toAmp c (y i n)))
    (hs : SignedSegments w S L h N y R) (i : ℕ) (hi : i ≤ N) :
    ∃ V : ℕ → Unitary x.H x.H,
      JointTransport (S.jointEnergy c.hbar 1) L
        (fun n => cutRun w (L n) ((h n).take i) (y i n)) V ∧
      ∀ n f, Amplitude f → ∀ (s : ℝ) v,
        S.displacement (s • f) (V n v) = V n (S.displacement (s • signedPull R i n f) v) := by
  induction i with
  | zero =>
    let I := fun _ : ℕ => LinearIsometryEquiv.refl ℂ x.H.E
    have hI (n : ℕ) : cutRun w (L n) ((h n).take 0) (y 0 n) = I n := by
      ext v
      simp only [cutRun, LinearIsometryEquiv.trans_apply, List.take_zero, emptyRun,
        hZero, cutFrame_zero w A S B hx, LinearIsometryEquiv.symm_apply_apply]
      rfl
    simp only [hI]
    refine ⟨I, ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, ?_⟩,
      fun _ _ _ _ _ => rfl⟩
    intro v _
    simp only [sub_self, norm_zero]
    exact tendsto_const_nhds
  | succ i ih =>
    obtain ⟨U, hu, hMove⟩ := ih (Nat.le_of_succ_le hi)
    let z := fun n => ((h n)[i]?.getD (0,0)).1
    obtain ⟨hk, hComm⟩ := impulse_transport w hx hp (hy i (Nat.le_of_succ_le hi)) z
    obtain ⟨V, hv, hStep⟩ := hs i hi
    have ht := (hu.trans hk).trans hv
    let K := fun n => cutImpulse w (L n) (y i n) (z n)
    refine ⟨fun n => ((U n).trans (K n)).trans (V n), ?_, ?_⟩
    · have he (n : ℕ) : cutRun w (L n) ((h n).take (i+1)) (y (i+1) n) =
          ((cutRun w (L n) ((h n).take i) (y i n)).trans (K n)).trans
            (cutWait w (L n) (waitTime (h n) i) (y i n + energyData c (z n)) (y (i+1) n)) := by
        ext v
        simp only [cutRun, K, cutImpulse, cutWait, LinearIsometryEquiv.trans_apply,
          LinearIsometryEquiv.apply_symm_apply, run_take_step w hx, z]
      simp only [he]
      exact ht
    · intro n f hf s v
      simp only [LinearIsometryEquiv.trans_apply]
      rw [hStep n f hf, show K n = cutImpulse w (L n) (y i n) (z n) from rfl,
        hComm, hMove n _ (Geometry.DifferenceProof.mapValid (R i n).continuous.2 hf)]
      rfl

theorem SignedSegments.mark (hx : x.θ.boundary = A.boundary S B)
    (hp : ∀ n, 0 < L n) (hLen : ∀ n, (h n).length ≤ N) (hZero : ∀ n, y 0 n = 0)
    (hy : ∀ i ≤ N, ∀ n, Amplitude (toAmp c (y i n)))
    (hs : SignedSegments w S L h N y R) {e : Canonical.Background x} {T : History → Tangent}
    (hAmp : ∀ n, Amplitude (y N n))
    (hCentre : Tendsto (fun n => normAmp (y N n - Canonical.follow e (h n))) atTop (𝓝 0))
    (hInv : ∀ f, Probe c f →
      Tendsto (fun n => normAmp (signedPull R N n f - (T (h n)).inverse f)) atTop (𝓝 0)) :
    MarkTransport w e S T L h ∧
      ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
        JointColumn (S.jointEnergy c.hbar 1) L (fun n => cutRun w (L n) (h n) (y N n) (v n)) := by
  obtain ⟨V, ht, hMove⟩ := hs.product hx hp hZero hy N le_rfl
  simp only [fun n => List.take_of_length_le (hLen n)] at ht
  refine ⟨?_, ht.forward⟩
  exact ⟨y N, V, hAmp, hCentre, hy N le_rfl, ht, fun f hf =>
    ⟨fun n => signedPull R N n f, fun n => signedPull_valid R N n hf.1,
      hInv f hf, fun n => hMove n f hf.1⟩⟩

end QG.Scalar.Dynamics.Einstein
