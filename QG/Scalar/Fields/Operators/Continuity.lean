import QG.ScalarModel.Amplitudes
import QG.Boson.Cut

/-! Continuity of physical and ordinary displacements in the amplitude norm. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Fields

open ScalarModel Boson

variable {c : Constants} {H : Hilbert}

private theorem amp_real_smul (t : ℝ) (f : Amp) : t • f = (t : ℂ) • f := by
  funext k i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

theorem line_valid {f : Amp} (hf : Amplitude f) (t : ℝ) : Amplitude (t • f) := by
  rw [amp_real_smul]
  exact amplitude_smul _ hf

theorem line_continuous {f : Amp} (hf : Amplitude f) :
    Continuous fun t : ℝ => ampLp (t • f) := by
  simp_rw [amp_real_smul, ampLp_smul _ hf]
  exact Complex.continuous_ofReal.smul continuous_const

theorem label_limit {h : ℝ} (hh : 0 < h) {f : Amp} (hf : Amplitude f) :
    ∃ z : ℕ → Label, L2Limit atTop (amplitude h ∘ z) f := by
  obtain ⟨z, hz⟩ := label_approx hh hf
  have hvalid (n : ℕ) : Amplitude ((amplitude h ∘ z) n) := amplitude_valid hh (z n)
  exact ⟨z, hf, Eventually.of_forall hvalid, (ampLp_tendsto hvalid hf).mp hz⟩

private theorem tendsto_of_l2Limit {E : Type*} [TopologicalSpace E] (F : Amp → E)
    {ι : Type} {l : Filter ι} {u : ι → Amp} {f : Amp} (h : L2Limit l u f)
    (hF : ∀ w : ι → Amp, (∀ i, Amplitude (w i)) → Amplitude f →
      Tendsto (fun i => ampLp (w i)) l (𝓝 (ampLp f)) →
      Tendsto (fun i => F (w i)) l (𝓝 (F f))) :
    Tendsto (fun i => F (u i)) l (𝓝 (F f)) := by
  classical
  obtain ⟨hf, hu, hnorm⟩ := h
  let w (i : ι) : Amp := if Amplitude (u i) then u i else f
  have hw (i : ι) : Amplitude (w i) := by
    by_cases hi : Amplitude (u i)
    · simp [w, hi]
    · simpa [w, hi] using hf
  have heq : w =ᶠ[l] u := hu.mono fun _ hi => by simp [w, hi]
  have hnorm' : Tendsto (fun i => normAmp (w i - f)) l (𝓝 0) :=
    hnorm.congr' (heq.symm.mono fun _ hi => congrArg (fun g => normAmp (g - f)) hi)
  exact (hF w hw hf ((ampLp_tendsto hw hf).mpr hnorm')).congr'
    (heq.mono fun _ hi => congrArg F hi)

theorem cut_strong (a : Shear c) (S : Sectors H) (b : WhiteBasis)
    {ι : Type} {l : Filter ι} {u : ι → Amp} {f : Amp} (h : L2Limit l u f) (v : H.E) :
    Tendsto (fun i => a.W S b (u i) v) l (𝓝 (a.W S b f v)) :=
  tendsto_of_l2Limit (fun g => a.W S b g v) h fun _ hw hf hl =>
    a.W_tendsto S b hw hf hl v

theorem ordinary_strong (S : Sectors H)
    {ι : Type} {l : Filter ι} {u : ι → Amp} {f : Amp} (h : L2Limit l u f) (v : H.E) :
    Tendsto (fun i => S.displacement (u i) v) l (𝓝 (S.displacement f v)) :=
  tendsto_of_l2Limit (fun g => S.displacement g v) h fun _ hw hf hl =>
    S.displacement_tendsto hw hf hl v

end QG.Scalar.Fields
