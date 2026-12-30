import QG.Scalar.Dynamics.Einstein.Fluctuations.KickBound
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticlePull
import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedPull

/-! `sp:II:dy:fit`. Compare the two forward variations in particle coordinates at the end
of a single signed wait. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (TangentBound tangentComp tangentInv tangentBound_comp)
open QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d k h : ℕ → History} {y : ℕ → Amp} {R T V : ℕ → Tangent}

def particleTangent (A : Shear c) (hl : ∀ n, 0 < L n) (y : ℕ → Amp)
    (R : ℕ → Tangent) (n : ℕ) : Tangent :=
  tangentComp (kickTangent A (hl n) (toAmp c (y n))) (R n)

theorem particle_tangent_bound (A : Shear c) (hl : ∀ n, 0 < L n)
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (k n))
    (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (k n))) atTop (𝓝 0))
    (hR : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (R n)) :
    ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (particleTangent A hl y R n) := by
  obtain ⟨B,hB⟩ := kick_tangent_mark A hl hU hd hm hy hClose
  obtain ⟨C,hC⟩ := hR
  refine ⟨B*C,?_⟩
  filter_upwards [hB,hC] with n hb hc
  exact tangentBound_comp hb hc

/-- Transport the incident variation forwards by the high clock after
the entrance change. The other variation uses only the exit change. -/
def ParticleDirections (c : Constants) (S : History → Tangent) (h : ℕ → History)
    (i : ℕ) (R T V : ℕ → Tangent) : Prop :=
  ∀ f, Probe c f → Tendsto (fun n => normAmp
    ((T n).direct ((R n).direct (suffixLabel S h i n f)) -
      (V n).direct (suffixLabel S h (i+1) n f))) atTop (𝓝 0)

/-- The uniform inverse estimate and the inverse test required at a mark.
Only the forward test is used in the fitted equation. -/
theorem ParticleDirections.pull {S : History → Tangent} {i : ℕ}
    (hDir : ParticleDirections c S h i R T V)
    (hR : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (R n))
    (hT : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (T n))
    (hV : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (V n)) :
    let P := fun n => tangentComp (tangentComp (R n) (T n)) (tangentInv (V n))
    ∃ K ≥ (0 : ℝ),
      (∀ᶠ n in atTop, ∀ a, Amplitude a → normAmp ((P n).inverse a) ≤ K * normAmp a) ∧
      ∀ f, Probe c f →
        Tendsto (fun n => normAmp ((P n).inverse (suffixLabel S h (i+1) n f) -
          suffixLabel S h i n f)) atTop (𝓝 0) := by
  intro P
  obtain ⟨A,hA⟩ := hR
  obtain ⟨B,hB⟩ := hT
  obtain ⟨C,hC⟩ := hV
  have hRT : ∀ᶠ n in atTop, TangentBound (A*B) (tangentComp (R n) (T n)) := by
    filter_upwards [hA,hB] with n ha hb
    exact tangentBound_comp ha hb
  have hP : ∀ᶠ n in atTop, TangentBound (A*B*C) (P n) := by
    filter_upwards [hRT,hC] with n hn hc
    have hInv : TangentBound C (tangentInv (V n)) :=
      ⟨hc.1,fun a ha => (hc.2 a ha).symm⟩
    exact tangentBound_comp hn hInv
  obtain ⟨_,h₀⟩ := hP.exists
  refine ⟨A*B*C,zero_le_one.trans h₀.1,hP.mono (fun _ hn a ha => (hn.2 a ha).2),?_⟩
  intro f hf
  have hs (j n : ℕ) : Amplitude (suffixLabel S h j n f) :=
    mapValid (S ((h n).take j)).continuous.1 (mapValid (S (h n)).continuous.2 hf.1)
  exact particle_pull_limit (U := V) (hs i) (hs (i+1)) hRT (hDir f hf)

end QG.Scalar.Dynamics.Einstein
