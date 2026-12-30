import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjointRiesz

/-! Moving the free frequency between the two white-space contractions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.WhiteSymbol Scattering
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialRawEinsteinCubic trialEinsteinStrongForm trialEinsteinStrongSymbol
  trialStrongRieszBilinear_inner from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialEinsteinPermutedForm trialEinsteinPermutedSymbol
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjointRiesz
open private spinTriple_slots from QG.Boson.WhiteSymbol.Symmetry

set_option autoImplicit false

private abbrev H := ↥realFrameSpace

private theorem exchange_symbol (c : Constants) (σ : Equiv.Perm (Fin 3))
    (k : Shell 3) (a : Spins 3) :
    trialEinsteinPermutedSymbol c σ k a * ((-‖k 2‖ : ℝ) : ℂ) =
      trialEinsteinStrongSymbol c k a * ((-‖k (σ 2)‖ : ℝ) : ℂ) := by
  have hsym : rotate (trialEinsteinCubicCoefficient c) σ k a =
      trialEinsteinCubicCoefficient c k a :=
    average_invariant (trialRawEinsteinCubic c) k a σ
  unfold trialEinsteinPermutedSymbol trialEinsteinStrongSymbol
    trialStrongAdjointSymbol trialStrongShearSymbol
  by_cases hk : k ∈ shearShell
  · simp only [indicator_of_mem hk, hsym]
    push_cast
    ring
  · simp [indicator_of_notMem hk]

private theorem frequency_spinTriple (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3)
    (v : Fin 3 → H) (s : Fin 3) (u : H)
    (hu : frameRep u =ᵐ[volume] weightedAmp (frameRep (v s)) (fun k => -‖k‖)) :
    spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
      (frameRep (Function.update v s u 0)) (frameRep (Function.update v s u 1))
      (frameRep (Function.update v s u 2)) =ᵐ[volume]
    spinTriple (a 0) (a 1) (a 2) (fun k => K k a * ((-‖k s‖ : ℝ) : ℂ))
      (frameRep (v 0)) (frameRep (v 1)) (frameRep (v 2)) := by
  filter_upwards [plane_leg_congr hu s] with p hp
  have he (j : Fin 3) : frameRep (Function.update v s u j) (planeTriple p j) (a j) =
      Function.update (fun i => frameRep (v i) (planeTriple p i) (a i)) s
        (((-‖planeTriple p s‖ : ℝ) : ℂ) * frameRep (v s) (planeTriple p s) (a s)) j := by
    by_cases hj : j = s
    · subst j
      simp only [Function.update_self]
      exact congrFun hp (a s)
    · simp only [Function.update_of_ne hj]
  rw [spinTriple_slots K (fun j => frameRep (Function.update v s u j)),
    spinTriple_slots (fun k a => K k a * ((-‖k s‖ : ℝ) : ℂ)) (fun j => frameRep (v j))]
  simp_rw [he]
  fin_cases s <;> simp [Fin.prod_univ_three] <;> ring

private theorem exchange_form (c : Constants) (σ : Equiv.Perm (Fin 3))
    (v : Fin 3 → H) (v' g' : H)
    (hv : frameRep v' =ᵐ[volume] weightedAmp (frameRep (v 2)) (fun k => -‖k‖))
    (hg : frameRep g' =ᵐ[volume] weightedAmp (frameRep (v (σ 2))) (fun k => -‖k‖)) :
    trialEinsteinPermutedForm c σ (Function.update v 2 v') =
      trialEinsteinStrongForm c (Function.update v (σ 2) g') := by
  unfold trialEinsteinPermutedForm trialEinsteinStrongForm
  rw [trialShearAdjointForm_apply, trialShearStrongForm_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [frequency_spinTriple (trialEinsteinPermutedSymbol c σ) a v 2 v' hv,
    frequency_spinTriple (trialEinsteinStrongSymbol c) a v (σ 2) g' hg] with p h₁ h₂
  unfold trialEinsteinStrongSymbol at h₂
  rw [h₁, h₂]
  simp only [spinTriple, exchange_symbol, trialEinsteinStrongSymbol]

private theorem strong_riesz_form (c : Constants) (u v w : H) :
    ⟪trialEinsteinStrongRiesz c u v, w⟫_ℝ =
      (3 / (2 * Real.sqrt 2)) * trialEinsteinStrongForm c ![u, v, w] := by
  rw [trialEinsteinStrongRiesz]
  exact (real_inner_smul_left _ _ _).trans
    (congrArg (_ * ·) (trialStrongRieszBilinear_inner (trialEinsteinStrongForm c) u v w))

/-- The swap of slots one and two transfers the negative frequency
from the adjoint test to the second strong input. -/
theorem newton_shear_exchange_left (c : Constants) (z g v g' v' : H)
    (hg : frameRep g' =ᵐ[volume] weightedAmp (frameRep g) (fun k => -‖k‖))
    (hv : frameRep v' =ᵐ[volume] weightedAmp (frameRep v) (fun k => -‖k‖)) :
    ⟪trialEinsteinAdjointRiesz c (Equiv.swap 1 2) z g, v'⟫_ℝ =
      ⟪trialEinsteinStrongRiesz c z g', v⟫_ℝ := by
  rw [trialEinsteinAdjointRiesz_inner, strong_riesz_form]
  congr 1
  let w : Fin 3 → H := ![z, g, v]
  have h := exchange_form c (Equiv.swap 1 2) w v' g' hv hg
  have hv' : Function.update w 2 v' = ![z, g, v'] := by
    funext i
    fin_cases i <;> rfl
  have hg' : Function.update w ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) g' = ![z, g', v] := by
    funext i
    fin_cases i <;> rfl
  rwa [hv', hg'] at h

/-- The swap of slots zero and two transfers the negative frequency
from the adjoint test to the first strong input. -/
theorem newton_shear_exchange_right (c : Constants) (z g v g' v' : H)
    (hg : frameRep g' =ᵐ[volume] weightedAmp (frameRep g) (fun k => -‖k‖))
    (hv : frameRep v' =ᵐ[volume] weightedAmp (frameRep v) (fun k => -‖k‖)) :
    ⟪trialEinsteinAdjointRiesz c (Equiv.swap 0 2) g z, v'⟫_ℝ =
      ⟪trialEinsteinStrongRiesz c g' z, v⟫_ℝ := by
  rw [trialEinsteinAdjointRiesz_inner, strong_riesz_form]
  congr 1
  let w : Fin 3 → H := ![g, z, v]
  have h := exchange_form c (Equiv.swap 0 2) w v' g' hv hg
  have hv' : Function.update w 2 v' = ![g, z, v'] := by
    funext i
    fin_cases i <;> rfl
  have hg' : Function.update w ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2) g' = ![g', z, v] := by
    funext i
    fin_cases i <;> rfl
  rwa [hv', hg'] at h

end QG.Scalar.Laboratory
