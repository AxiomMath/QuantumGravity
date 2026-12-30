import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitFit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitZeroExit

/-! `sp:II:dy:fit-theorem`. The data to retain across one kick and wait. Only the last exit
needs the particle reading. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (TangentBound xNorm_nonneg xNorm_zero xNorm_add_le xNorm_eq_of_ae x_zero)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp amplitude_norm_of_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d h : ℕ → History} {y z : ℕ → Amp}

variable {T : History → Tangent} {f : Factors x} {A : Shear c} {S : Sectors x.H}
    {hl : ∀ n, 0 < L n} {i : ℕ} {a p : ℕ → Amp} {V : ℕ → Tangent}

def OrbitSegment (T : History → Tangent) (f : Factors x) (A : Shear c)
    (S : Sectors x.H) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (h : ℕ → History)
    (i : ℕ) (a y p : ℕ → Amp) (V : ℕ → Tangent) : Prop :=
  ∃ (q : ℕ → Amp) (R W : ℕ → Tangent),
    RegularCut f A S hl a q R ∧
    CutExpansion S c.hbar L
      (fun n => particleFlight f S (L n) (waitTime (h n) i) (q n) (p n)) W ∧
    (∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n)) ∧
    ParticleDirections c T h i (particleTangent A hl a R) W (particleTangent A hl y V)

theorem OrbitSegment.subseq (H : OrbitSegment T f A S hl h i a y p V)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OrbitSegment T f A S (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ) i
      (a ∘ φ) (y ∘ φ) (p ∘ φ) (V ∘ φ) := by
  obtain ⟨q,R,W,hStart,hFlight,⟨K,hK⟩,hDir⟩ := H
  exact ⟨q ∘ φ,R ∘ φ,W ∘ φ,hStart.subseq hφ,
    hFlight.subseq hφ (.of_forall fun n => (hl n).le),⟨K,hφ.tendsto_atTop.eventually hK⟩,
    hDir.subseq hφ⟩

/-- One exit with its two readings available if the word ends here. -/
def OrbitSuccessor (e : Canonical.Background x) (T : History → Tangent) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    (h : ℕ → History) (i : ℕ) (a y : ℕ → Amp) : Prop :=
  let k := fun n => (h n).take (i+1)
  OrbitFit c L y (fun n => Canonical.follow e (k n)) ∧
    ∃ (p : ℕ → Amp) (V : ℕ → Tangent),
      RegularCut f A S hl y p V ∧ OrbitSegment T f A S hl h i a y p V ∧
      TerminalOrbit e f S L k p

def FreeSuffix (c : Constants) (T : History → Tangent) (h : ℕ → History) (i : ℕ) : Prop :=
  ∀ f, Probe c f →
    TotallyBounded (Set.range fun n => ampLp (suffixLabel T h i n f)) ∧
    TotallyBounded (Set.range fun n => ampLp (suffixLabel T h (i+1) n f)) ∧
    Tendsto (fun n => normAmp (freeFlight (waitTime (h n) i) (suffixLabel T h i n f) -
      suffixLabel T h (i+1) n f)) atTop (𝓝 0)

theorem FreeSuffix.subseq (hs : FreeSuffix c T h i) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    FreeSuffix c T (h ∘ φ) i := by
  intro f hf
  obtain ⟨hu,hv,he⟩ := hs f hf
  refine ⟨hu.subset ?_,hv.subset ?_,he.comp hφ.tendsto_atTop⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨φ n,rfl⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨φ n,rfl⟩

theorem OrbitFit.of_vanishing (hy : FittedCentre c L y)
    (hz : ∀ n, SmoothEnergy (z n))
    (hy0 : ∀ m, Tendsto (fun n => xNorm m (y n)) atTop (𝓝 0))
    (hz0 : ∀ m, Tendsto (fun n => xNorm m (z n)) atTop (𝓝 0)) :
    OrbitFit c L y z := by
  refine ⟨hy,fun m => ?_⟩
  have h := (hy0 m).add (hz0 m)
  rw [add_zero] at h
  exact squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => xNorm_sub_le_add (hy.smooth n m) (hz n m)) h

end QG.Scalar.Dynamics.Einstein
