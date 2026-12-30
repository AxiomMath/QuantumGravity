import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialGradient
import QG.Scalar.Fields.Newton.Activation.NewtonSignedGradient
import QG.Scalar.Geometry.Flow.TangentLaws

/-! The physical gradient of a finite phase Hamiltonian on the actual
directions of the signed radiation trial. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Geometry (x_add x_zero xNorm_eq_of_ae xNorm_zero xNorm_add_le coordinates_add coordinates_zero)
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private physical_label_derivative from QG.Scalar.Fields.Newton.Activation.NewtonSignedGradient
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

private abbrev E := ↥freeSpace

variable {y : Amp} {m : ℕ} {K D : ℝ} {V U : E → ℝ}

/-- A bound at one centre, in the physical weighted norm of order m. -/
def BroadTrialPrice (hy : X 2 y) (m : ℕ) (V : E → ℝ) (K : ℝ) : Prop :=
  NewtonKernelPair V ∧ ∃ g : Amp, ∃ hg : SmoothEnergy g,
    trialStrongPoint (hg 2) = newtonGradient V (trialStrongPoint hy) ∧ xNorm m g ≤ K

theorem BroadTrialPrice.zero (hy : X 2 y) (m : ℕ) :
    BroadTrialPrice hy m (fun _ => 0) 0 := by
  have h (x : E) : HasFDerivAt (fun _ : E => (0:ℝ)) (trialWeakPhasePair 0) x := by
    rw [map_zero]
    exact hasFDerivAt_const _ _
  refine ⟨NewtonKernelPair.of_exists (fun x => ⟨0,h x⟩),0,x_zero,?_,(xNorm_zero m).le⟩
  rw [newton_gradient_eq (h _)]
  exact Subtype.ext (coordinates_zero 2)

theorem BroadTrialPrice.add {hy : X 2 y}
    (h : BroadTrialPrice hy m V K) (h' : BroadTrialPrice hy m U D) :
    BroadTrialPrice hy m (fun z => V z + U z) (K + D) := by
  obtain ⟨hp,g,hg,he,hgK⟩ := h
  obtain ⟨hp',u,hu,he',huD⟩ := h'
  have hsum : SmoothEnergy (g + u) := fun j => x_add (hg j) (hu j)
  refine ⟨hp.add hp',g + u,hsum,?_,(xNorm_add_le (hg m) (hu m)).trans (add_le_add hgK huD)⟩
  have hpt : trialStrongPoint (hsum 2) = trialStrongPoint (hg 2) + trialStrongPoint (hu 2) :=
    Subtype.ext (coordinates_add (hg 2) (hu 2))
  rw [hpt,he,he']
  symm
  apply newton_gradient_eq
  rw [map_add]
  exact (hp _).fun_add (hp' _)

theorem BroadTrialPrice.mono {hy : X 2 y}
    (h : BroadTrialPrice hy m V K) (hle : K ≤ D) : BroadTrialPrice hy m V D := by
  obtain ⟨hp,g,hg,he,hgK⟩ := h
  exact ⟨hp,g,hg,he,hgK.trans hle⟩

/-- On a ball containing the centre the strong guard is on its plateau
whenever the mass factor is live. Only that ball is needed for the tests. -/
def BroadTrialSymbol (c : Constants) (hy : X 2 y) (m : ℕ) (F : Amp → ℝ) (K : ℝ) : Prop :=
  ∃ V : E → ℝ, BroadTrialPrice hy m V K ∧
    ∃ r > xNorm 2 y, ∀ {f : Amp}, Amplitude f → ∀ h : X 2 (toEnergy c f),
      xNorm 2 (toEnergy c f) ≤ r → V (trialStrongPoint h) = F f

theorem broad_trial_symbol_sum {c : Constants} {hy : X 2 y} {F : ℕ → Amp → ℝ}
    (B : Finset ℕ) (h : ∀ i ∈ B, BroadTrialSymbol c hy m (F i) K) :
    BroadTrialSymbol c hy m (fun f => ∑ i ∈ B, F i f) (B.card * K) := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact ⟨_,BroadTrialPrice.zero hy m,_,lt_add_one _,fun _ _ _ => rfl⟩
  | @insert i B hi ih =>
    obtain ⟨V,hV,r,hr,eq⟩ := h i (Finset.mem_insert_self i B)
    obtain ⟨U,hU,r',hr',eq'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine ⟨_,hV.add hU,min r r',lt_min hr hr',?_⟩
    intro f hf hX hSize
    obtain ⟨ht,ht'⟩ := le_min_iff.mp hSize
    simp only [Finset.sum_insert hi,eq hf hX ht,eq' hf hX ht']

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- A live finite bank gives the restricted gradient of the full
signed energy through the existing Stone derivative identification. -/
theorem broad_trial_gradient_finite {l : ℝ} (hl : 0 < l) {B : Finset ℕ}
    (hy : SmoothEnergy y) (ha : Amplitude (toAmp c y)) (hd : 0 < l*xNorm 0 y^2)
    (hB : HighLive (c.mass*S.blocks.a) (l*xNorm 0 y^2) B)
    (price : BroadTrialSymbol c (hy 2) m
      (fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f l i) K) :
    ∃ g : Amp, BroadTrialGradient c (broadTrialEnergy S trial l) y (y + g) ∧ xNorm m g ≤ K := by
  obtain ⟨V,⟨hp,g,hg,rep,hK⟩,r,hr,hV⟩ := price
  refine ⟨g,broad_trial_gradient_live S trial hl.le hy hg hd hB
    ⟨by linarith only [hd],by linarith only [hd]⟩ ?_,hK⟩
  have hX := X_ae (hy 2) (toEnergy_toAmp c y).symm
  have hpt : trialStrongPoint hX = trialStrongPoint (hy 2) :=
    Subtype.ext (tangent_coordinates_congr 2 (toEnergy_toAmp c y))
  rw [← hpt] at rep
  intro v hv hw
  rw [← newton_signed_label_pair]
  exact physical_label_derivative (ρ := 1) hp hX (fun hf hz h _ => (hV hf hz h).symm) ha hX
    ((xNorm_eq_of_ae 2 (toEnergy_toAmp c y)).trans_lt hr) (by rw [sub_self,xNorm_zero]; exact zero_lt_one) (hg 2) rep v hv hw

end QG.Scalar.Dynamics.Radiation
