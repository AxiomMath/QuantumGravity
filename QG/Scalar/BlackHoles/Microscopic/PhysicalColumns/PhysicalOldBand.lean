import QG.Canonical.BlackHoles.Precut
import QG.Boson.LabelDensity
import QG.Boson.FreeFlight
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves

/-! The closed complex span of the original screened multipole tests. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.Precut
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalOldBand

open private screenSpace_closed from QG.Boson.LabelDensity

/-- The screened one-particle space in Cartesian laboratory coordinates. -/
def OneParticle : Submodule ℂ RealFrameAmbient where
  carrier := {v | ∀ᵐ k ∂volume, Screen k (frameRep v k)}
  zero_mem' := by
    filter_upwards [realFrame_rep_zero] with k hk
    rw [hk]
    exact screen_zero k
  add_mem' := by
    intro v w hv hw
    filter_upwards [hv, hw, frameRep_add v w] with k hv' hw' hk
    rw [hk]
    exact screen_add hv' hw'
  smul_mem' := by
    intro z v hv
    filter_upwards [hv, frameRep_smul z v] with k hv' hk
    rw [hk]
    exact screen_smul z hv'

instance : CompleteSpace OneParticle := screenSpace_closed.completeSpace_coe

/-- The L² class of a valid screened amplitude. -/
def point {f : Amp} (hf : Amplitude f) : OneParticle :=
  ⟨ampLp f, by
    filter_upwards [hf.2, frameRep_ampLp hf] with k hs hk
    exact hk ▸ hs⟩

private theorem point_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪point hf, point hg⟫_ℂ = pairAmp f g :=
  ampLp_inner hf hg

private theorem rep_valid (v : OneParticle) : Amplitude (frameRep v) :=
  ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp
    (v : RealFrameAmbient), v.property⟩

variable (c : Constants) (H : Null.Harmonics) (s : BH.IdleLaw.Setting) (L : Finset Multiplet)

def tests : Set OneParticle :=
  {u | ∃ j g, oldTest s L j g ∧ ∃ hg : Amplitude (oldMode c H j g), point hg = u}

/-- The original old one-particle range in the laboratory Lebesgue L² norm. -/
def space : Submodule ℂ OneParticle := (Submodule.span ℂ (tests c H s L)).topologicalClosure

instance : CompleteSpace (space c H s L) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem oldMode_smul (j : Null.ModeIndex) (g : Wave) (z : ℂ) :
    oldMode c H j (z • g) = z • oldMode c H j g := by
  funext k i
  simp only [oldMode, dilate, mode, Pi.smul_apply, smul_eq_mul]
  ring

private theorem oldTest_smul {j : Null.ModeIndex} {g : Wave} (hg : oldTest s L j g) (z : ℂ) :
    oldTest s L j (z • g) := by
  have hsub := tsupport_smul_subset_right (fun _ : ℝ => z) g
  exact ⟨hg.1, ⟨fun n => (hg.2.1.1 n).const_smul z, hg.2.1.2.1.smul_left,
    hsub.trans hg.2.1.2.2⟩, hsub.trans hg.2.2⟩

private theorem point_smul {f : Amp} (hf : Amplitude f) (z : ℂ) :
    point (amplitude_smul z hf) = z • point hf :=
  Subtype.ext (ampLp_smul z hf)

private theorem span_rep {u : OneParticle} (hu : u ∈ Submodule.span ℂ (tests c H s L)) :
    ∃ n : ℕ, ∃ j : Fin n → Null.ModeIndex, ∃ g : Fin n → Wave,
      ∃ h : ∀ k, oldTest s L (j k) (g k) ∧ Amplitude (oldMode c H (j k) (g k)),
      (∑ k, point (h k).2) = u := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨j, g, ht, ha, rfl⟩ := hv
      exact ⟨1, fun _ => j, fun _ => g, fun _ => ⟨ht, ha⟩, by simp⟩
  | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩
  | add u v _ _ ih₁ ih₂ =>
      obtain ⟨m, j, g, h, rfl⟩ := ih₁
      obtain ⟨n, j', g', h', rfl⟩ := ih₂
      refine ⟨m + n, Fin.addCases j j', Fin.addCases g g', ?_, ?_⟩
      · exact Fin.addCases (fun i => by simpa using h i) (fun i => by simpa using h' i)
      · rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right]
  | smul z u _ ih =>
      obtain ⟨n, j, g, h, rfl⟩ := ih
      refine ⟨n, j, fun k => z • g k, fun k => ⟨oldTest_smul s L (h k).1 z, ?_⟩, ?_⟩
      · rw [oldMode_smul]
        exact amplitude_smul z (h k).2
      · rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Subtype.ext
        change ampLp (oldMode c H (j k) (z • g k)) = z • ampLp (oldMode c H (j k) (g k))
        rw [oldMode_smul, ampLp_smul z (h k).2]

private theorem sum_amplitude {n : ℕ} (f : Fin n → Amp) (hf : ∀ k, Amplitude (f k)) :
    Amplitude (∑ k, f k) := by
  have hs (S : Finset (Fin n)) : Amplitude (∑ k ∈ S, f k) := by
    induction S using Finset.induction_on with
    | empty => simpa using zero_amplitude
    | insert j S hj hS => rw [Finset.sum_insert hj]; exact amplitude_add (hf j) hS
  exact hs Finset.univ

private theorem point_sum {n : ℕ} (f : Fin n → Amp) (hf : ∀ k, Amplitude (f k)) :
    point (sum_amplitude f hf) = ∑ k, point (hf k) := by
  have hs (S : Finset (Fin n)) : ampLp (∑ k ∈ S, f k) = ∑ k ∈ S, ampLp (f k) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj hS =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        have hv : Amplitude (∑ k ∈ S, f k) :=
          Finset.sum_induction _ Amplitude (fun _ _ => amplitude_add) zero_amplitude (fun k _ => hf k)
        rw [ampLp_add (hf j) hv, hS]
  apply Subtype.ext
  simpa only [point, Submodule.coe_sum] using hs Finset.univ

theorem point_rep (v : OneParticle) : point (rep_valid v) = v :=
  Subtype.ext (frameRep_ext (frameRep_ampLp (rep_valid v)))

/-- The canonical norm approximation is by finite sums of the literal tests,
with each complex coefficient absorbed into its smooth radial profile. -/
theorem oldAmplitude_iff {f : Amp} (hf : Amplitude f) :
    oldAmplitude c H s L f ↔ point hf ∈ space c H s L := by
  change _ ↔ point hf ∈ ((Submodule.span ℂ (tests c H s L)).topologicalClosure : Set OneParticle)
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨n, j, g, hg, herr⟩ := h (ε / 2) (by positivity)
    let a (k : Fin n) := oldMode c H (j k) (g k)
    have ha (k : Fin n) : Amplitude (a k) := (hg k).2
    let v := point (sum_amplitude a ha)
    refine ⟨v, ?_, ?_⟩
    · change v ∈ Submodule.span ℂ (tests c H s L)
      rw [show v = _ from point_sum a ha]
      exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨j k, g k, (hg k).1, (hg k).2, rfl⟩
    · rw [dist_eq_norm]
      change ‖ampLp f - ampLp (∑ k, a k)‖ < ε
      rw [← ampLp_sub hf (sum_amplitude a ha), ampLp_norm (amplitude_sub hf (sum_amplitude a ha))]
      exact herr.trans_lt (half_lt_self hε)
  · intro h ε hε
    obtain ⟨u, hu, hd⟩ := h ε hε
    obtain ⟨n, j, g, hg, rfl⟩ := span_rep c H s L hu
    refine ⟨n, j, g, hg, ?_⟩
    rw [← point_sum (fun k => oldMode c H (j k) (g k)) (fun k => (hg k).2)] at hd
    rw [dist_eq_norm] at hd
    change ‖ampLp f - ampLp (∑ k, oldMode c H (j k) (g k))‖ < ε at hd
    rw [← ampLp_sub hf (sum_amplitude _ (fun k => (hg k).2)),
      ampLp_norm (amplitude_sub hf (sum_amplitude _ (fun k => (hg k).2)))] at hd
    exact hd.le

/-- The concrete amplitude representative of the orthogonal L² projection. -/
def keep (f : Amp) : Amp :=
  if hf : Amplitude f then frameRep ((space c H s L).starProjection (point hf) : OneParticle) else 0

private theorem keep_eq {f : Amp} (hf : Amplitude f) :
    keep c H s L f = frameRep ((space c H s L).starProjection (point hf) : OneParticle) :=
  dite_eq_left hf

theorem keep_valid {f : Amp} (hf : Amplitude f) : Amplitude (keep c H s L f) := by
  rw [keep_eq c H s L hf]
  exact rep_valid _

theorem point_keep {f : Amp} (hf : Amplitude f) :
    point (keep_valid c H s L hf) = (space c H s L).starProjection (point hf) := by
  simp only [keep_eq c H s L hf]
  exact point_rep _

theorem keepRange {f : Amp} (hf : Amplitude f) :
    Amplitude (keep c H s L f) ∧ oldAmplitude c H s L (keep c H s L f) := by
  refine ⟨keep_valid c H s L hf, (oldAmplitude_iff c H s L (keep_valid c H s L hf)).2 ?_⟩
  rw [point_keep c H s L hf]
  exact (space c H s L).starProjection_apply_mem _

theorem keep_pair {g f : Amp} (hg : Amplitude g) (hf : Amplitude f)
    (h : point hg ∈ space c H s L) : pairAmp g (f - keep c H s L f) = 0 := by
  rw [← point_inner hg (amplitude_sub hf (keep_valid c H s L hf))]
  have hpt : point (amplitude_sub hf (keep_valid c H s L hf)) =
      point hf - point (keep_valid c H s L hf) :=
    Subtype.ext (ampLp_sub hf (keep_valid c H s L hf))
  rw [hpt, point_keep c H s L hf]
  exact (Submodule.mem_orthogonal _ _).1 ((space c H s L).sub_starProjection_mem_orthogonal _) _ h

theorem keepOrthogonal {f : Amp} (hf : Amplitude f) {j : Null.ModeIndex} {g : Wave}
    (ht : oldTest s L j g) (hg : Amplitude (oldMode c H j g)) :
    pairAmp (oldMode c H j g) (f - keep c H s L f) = 0 :=
  keep_pair c H s L hg hf
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, g, ht, hg, rfl⟩))


set_option maxHeartbeats 1000000 in
/-- The same old projection can be used in the canonical two-wave split. -/
def waveProjection : WaveProjection where
  keep := keep c H s L
  valid _ := keep_valid c H s L
  symmetric f g hf hg := by
    rw [← point_inner (keep_valid c H s L hf) hg, ← point_inner hf (keep_valid c H s L hg),
      point_keep c H s L hf, point_keep c H s L hg]
    exact (space c H s L).starProjection_isSymmetric _ _
  idempotent f g hf hg := by
    rw [← point_inner hf (keep_valid c H s L (keep_valid c H s L hg)),
      ← point_inner hf (keep_valid c H s L hg), point_keep c H s L (keep_valid c H s L hg),
      point_keep c H s L hg]
    have hi := DFunLike.congr_fun (space c H s L).isIdempotentElem_starProjection.eq (point hg)
    exact congrArg (fun u : OneParticle => ⟪point hf, u⟫_ℂ) hi

theorem oldAmplitude_smul {f : Amp} (hf : Amplitude f) (h : oldAmplitude c H s L f) (z : ℂ) :
    oldAmplitude c H s L (z • f) := by
  rw [oldAmplitude_iff c H s L (amplitude_smul z hf), point_smul hf z]
  exact (space c H s L).smul_mem z ((oldAmplitude_iff c H s L hf).1 h)

private def flightProfile (t : ℝ) (g : Wave) : Wave :=
  fun y => Complex.exp (-Complex.I * (t / c.length * y : ℝ)) * g y

private theorem oldTest_flight {j : Null.ModeIndex} {g : Wave} (h : oldTest s L j g) (t : ℝ) :
    oldTest s L j (flightProfile c t g) := by
  have hsub : tsupport (flightProfile c t g) ⊆ tsupport g := tsupport_mul_subset_right
  have hc : ∀ n : ℕ, ContDiff ℝ n (fun y : ℝ => Complex.exp (-Complex.I * (t / c.length * y : ℝ))) :=
    fun _ => Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
  exact ⟨h.1, ⟨fun n => (hc n).mul (h.2.1.1 n),
    h.2.1.2.1.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans h.2.1.2.2⟩,
    hsub.trans h.2.2⟩

private theorem oldMode_flight (t : ℝ) (j : Null.ModeIndex) (g : Wave) :
    oldMode c H j (flightProfile c t g) = freeFlight t (oldMode c H j g) := by
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  funext k i
  simp only [oldMode, freeFlight, dilate, mode, flightProfile]
  rw [show t / c.length * ‖c.length • k‖ = t * ‖k‖ by
    rw [norm_smul, Real.norm_of_nonneg hl.le, ← mul_assoc, div_mul_cancel₀ _ hl.ne']]
  ring

private theorem normAmp_freeFlight (t : ℝ) (f : Amp) : normAmp (freeFlight t f) = normAmp f := by
  suffices hp : pairAmp (freeFlight t f) (freeFlight t f) = pairAmp f f by rw [normAmp, hp]; rfl
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  let z := Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))
  have hz : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
    simp [z, Complex.norm_exp, Complex.mul_re]
  change starRingEnd ℂ (z * f k i) * (z * f k i) = _
  rw [map_mul, mul_assoc, mul_left_comm ((starRingEnd ℂ) (f k i)), ← mul_assoc, hz, one_mul]

/-- Free evolution preserves the old space in the physical norm. Its
action multiplies each smooth radial test by the exact free phase. -/
theorem oldAmplitude_freeFlight {f : Amp} (h : oldAmplitude c H s L f) (t : ℝ) :
    oldAmplitude c H s L (freeFlight t f) := by
  intro ε hε
  obtain ⟨n, j, g, hg, he⟩ := h ε hε
  refine ⟨n, j, fun k => flightProfile c t (g k), fun k => ⟨oldTest_flight c s L (hg k).1 t, ?_⟩, ?_⟩
  · rw [oldMode_flight]
    exact freeFlight_valid t (hg k).2
  · simp_rw [oldMode_flight]
    rw [show freeFlight t f - ∑ k, freeFlight t (oldMode c H (j k) (g k)) =
        freeFlight t (f - ∑ k, oldMode c H (j k) (g k)) by
      funext k i
      simp [freeFlight, Finset.mul_sum, mul_sub], normAmp_freeFlight]
    exact he

end QG.Scalar.Microscopic.PhysicalOldBand
