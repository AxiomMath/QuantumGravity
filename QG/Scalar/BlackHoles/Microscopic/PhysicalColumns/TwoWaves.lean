import QG.Boson.Coherent
import QG.Recognition.Total
import QG.ScalarModel.Processes

/-! Volume V, bothwaves. Second quantization of the two complementary
travelling projections on the actual exponential vectors. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition Finsupp
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic

/-- A representative of an orthogonal projection on transverse amplitudes.
The idempotence is recorded in the integrated pairing, so the representative
need not be specified pointwise on null sets. -/
structure WaveProjection where
  keep : Amp → Amp
  valid : ∀ f, Amplitude f → Amplitude (keep f)
  symmetric : ∀ f g, Amplitude f → Amplitude g → pairAmp (keep f) g = pairAmp f (keep g)
  idempotent : ∀ f g, Amplitude f → Amplitude g →
    pairAmp f (keep (keep g)) = pairAmp f (keep g)

namespace WaveProjection

def reject (P : WaveProjection) (f : Amp) : Amp := f - P.keep f

def merge (P : WaveProjection) (f g : Amp) : Amp := P.keep f + P.reject g

theorem valid_reject (P : WaveProjection) {f : Amp} (hf : Amplitude f) :
    Amplitude (P.reject f) :=
  amplitude_add hf (amplitude_neg (P.valid f hf))

theorem valid_merge (P : WaveProjection) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Amplitude (P.merge f g) :=
  amplitude_add (P.valid f hf) (P.valid_reject hg)

private theorem pair_sub_left {f g u : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hu : Amplitude u) : pairAmp (f - g) u = pairAmp f u - pairAmp g u := by
  rw [sub_eq_add_neg, pair_add_left hf (amplitude_neg hg) hu, ← neg_one_smul ℂ g,
    pair_smul_left]
  simp [sub_eq_add_neg]

private theorem pair_sub_right {f g u : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hu : Amplitude u) : pairAmp u (f - g) = pairAmp u f - pairAmp u g := by
  rw [sub_eq_add_neg, pair_add_right hf (amplitude_neg hg) hu, ← neg_one_smul ℂ g,
    pair_smul_right]
  simp [sub_eq_add_neg]

theorem split_pair (P : WaveProjection) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (P.keep f) (P.keep g) + pairAmp (P.reject f) (P.reject g) = pairAmp f g := by
  have h := (P.symmetric f (P.keep g) hf (P.valid g hg)).trans (P.idempotent f g hf hg)
  rw [reject, reject, @pair_sub_right g (P.keep g) (f - P.keep f) hg (P.valid g hg) (P.valid_reject hf),
    pair_sub_left hf (P.valid f hf) hg, pair_sub_left hf (P.valid f hf) (P.valid g hg),
    P.symmetric f g hf hg, h]
  ring

theorem merge_pair (P : WaveProjection) {u f g : Amp}
    (hu : Amplitude u) (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp u (P.merge f g) = pairAmp (P.keep u) f + pairAmp (P.reject u) g := by
  rw [merge, pair_add_right (P.valid f hf) (P.valid_reject hg) hu, ← P.symmetric u f hu hf,
    reject, reject, pair_sub_left hu (P.valid u hu) hg, pair_sub_right hg (P.valid g hg) hu,
    P.symmetric u g hu hg]

end WaveProjection

variable {H K : Hilbert} {hbar : ℝ} (F : Fock H hbar) (J : Split H H K)

private theorem exponential_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f, F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  apply (F.inner _ _).unique
  exact (exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (F.exponential f hf n) (F.exponential g hg n)

private theorem exponential_total : Total (fun f : {f : Amp // Amplitude f} => F.expVec f) := by
  rw [totalSpan]
  apply F.total.mono
  apply Submodule.span_mono
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

private theorem isometry_of_gram {ι : Type*} {v : ι → H.E} {w : ι → K.E}
    (hv : Total v) (hg : Matrix.gram ℂ v = Matrix.gram ℂ w) :
    ∃ T : Iso H K, ∀ i, T (v i) = w i := by
  let V := linearCombination ℂ v
  let W := linearCombination ℂ w
  have he (a) : ‖W a‖ = ‖V a‖ := (Registration.combination_norm hg a).symm
  have hb : ∃ C : ℝ, ∀ a, ‖W a‖ ≤ C * ‖V a‖ :=
    ⟨1, fun a => by rw [one_mul, he a]⟩
  let T := W.extendOfNorm V
  have ht (a) : T (V a) = W a := LinearMap.extendOfNorm_eq hv hb a
  have hn : (fun u => ‖T u‖) = fun u => ‖u‖ := hv.equalizer T.continuous.norm continuous_norm
    (funext fun a => (congrArg norm (ht a)).trans (he a))
  refine ⟨⟨T.toLinearMap, congrFun hn⟩, fun i => ?_⟩
  change T (v i) = w i
  simpa only [V, W, linearCombination_single, one_smul] using ht (single i 1)

private theorem splitLift_exists (P : WaveProjection) : ∃ T : Iso H K,
    ∀ f, Amplitude f → T (F.expVec f) = J.pair (F.expVec (P.keep f)) (F.expVec (P.reject f)) := by
  let w (f : {f : Amp // Amplitude f}) := J.pair (F.expVec (P.keep f)) (F.expVec (P.reject f))
  have he : Matrix.gram ℂ (fun f : {f : Amp // Amplitude f} => F.expVec f) = Matrix.gram ℂ w := by
    ext f g
    simp only [Matrix.gram_apply, w, J.inner]
    rw [exponential_pair F f.property g.property,
      exponential_pair F (P.valid f f.property) (P.valid g g.property),
      exponential_pair F (P.valid_reject f.property) (P.valid_reject g.property),
      ← Complex.exp_add, P.split_pair f.property g.property]
  obtain ⟨T, hT⟩ := isometry_of_gram (exponential_total F) he
  exact ⟨T, fun f hf => hT ⟨f, hf⟩⟩

/-- The adjoint of the old/new merge sends one coherent vector into the
tensor product of its two orthogonal waves. -/
def splitLift (P : WaveProjection) : Iso H K := (splitLift_exists F J P).choose

theorem splitLift_expVec (P : WaveProjection) {f : Amp} (hf : Amplitude f) :
    splitLift F J P (F.expVec f) = J.pair (F.expVec (P.keep f)) (F.expVec (P.reject f)) :=
  (splitLift_exists F J P).choose_spec f hf

/-- The two-wave contraction with the same old and new partial waves on
each physical multipole. -/
def mergeLift (P : WaveProjection) : Between K H :=
  (splitLift F J P).toContinuousLinearMap.adjoint

theorem mergeLift_contraction (P : WaveProjection) : ‖mergeLift F J P‖ ≤ 1 := by
  rw [mergeLift, ContinuousLinearMap.adjoint.norm_map]
  exact (splitLift F J P).toContinuousLinearMap.opNorm_le_bound zero_le_one
    (fun u => by rw [one_mul]; exact ((splitLift F J P).norm_map u).le)

theorem mergeLift_splitLift (P : WaveProjection) (u : H.E) :
    mergeLift F J P (splitLift F J P u) = u := by
  let U := (splitLift F J P).toContinuousLinearMap
  have he := (U.norm_map_iff_adjoint_comp_self).mp ((splitLift F J P).norm_map)
  exact DFunLike.congr_fun he u

theorem mergeLift_adjoint_apply (P : WaveProjection) (u : H.E) :
    mergeLift F J P ((mergeLift F J P).adjoint u) = u := by
  have h : (mergeLift F J P).adjoint = (splitLift F J P).toContinuousLinearMap :=
    ContinuousLinearMap.adjoint_adjoint _
  rw [h]
  exact mergeLift_splitLift F J P u

theorem mergeLift_expVec (P : WaveProjection) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    mergeLift F J P (J.pair (F.expVec f) (F.expVec g)) = F.expVec (P.merge f g) := by
  apply eqByTotal (exponential_total F)
  intro u
  rw [mergeLift, ContinuousLinearMap.adjoint_inner_right]
  change ⟪splitLift F J P (F.expVec u), J.pair (F.expVec f) (F.expVec g)⟫_ℂ =
    ⟪F.expVec u, F.expVec (P.merge f g)⟫_ℂ
  rw [splitLift_expVec F J P u.property, J.inner, exponential_pair F (P.valid u u.property) hf,
    exponential_pair F (P.valid_reject u.property) hg, ← Complex.exp_add,
    exponential_pair F u.property (P.valid_merge hf hg), P.merge_pair u.property hf hg]

end QG.Scalar.Microscopic
