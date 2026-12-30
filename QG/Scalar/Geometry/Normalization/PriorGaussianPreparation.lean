import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
import QG.Scalar.Geometry.Normalization.PriorGaussianOscillatorState

/-! Normal realization of the signed finite prior in the physical representation. -/

noncomputable section

open Filter Matrix
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Oscillator Approximation Canonical.BH.Calibration

variable {c : Constants} {p : Prior} {n : ℕ} {S : Tangent}

private theorem oscillatorPhaseLabel_oscillatorLabel {m : ℕ} (z : PhaseLabel m) :
    (fun i => oscillatorPhaseLabel (oscillatorLabel z).1 (oscillatorLabel z).2 i) = z := by
  funext i
  cases i <;> rfl

set_option maxHeartbeats 1000000 in
/-- The signed covariance is the exact characteristic of a normal state
supported on its finite Fock carrier. The same density works for every
carrier amplitude. -/
theorem exists_finiteCarrierGaussian {H : Hilbert} {ħ : ℝ} (F : Fock H ħ)
    (D : Difference p n S) :
    ∃ ρ : Density (fockCarrier F (carrier D)), ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ) := by
  let b := stdOrthonormalBasis ℂ (carrier D)
  obtain ⟨σ,hσ⟩ := exists_oscillatorGaussianState (finiteCovariance D b)
    (finiteCovariance_uncertainty D b ⟨F.wave,F.valid,F.inner,F.full⟩)
  obtain ⟨U,_,hU⟩ := finiteCarrier_weylTransfer F D b
  let columns (j : ℕ) : Osc (Module.finrank ℂ (carrier D)) := σ.vec j
  have htrace : HasSum (fun j => ‖columns j‖ ^ 2) 1 := σ.trace_one
  let ρ : Density (fockCarrier F (carrier D)) :=
    { vec := fun j => U (columns j)
      trace_one := by simpa only [U.norm_map] using htrace }
  refine ⟨ρ, fun f hf hfC => ?_⟩
  let z := realLabel (b.repr ⟨ampLp f,hfC⟩)
  have hRead : ρ.read (carrierWeyl F (carrier D) f) =
      σ.read (unitaryOp (oscillatorWeyl (oscillatorLabel z))) := by
    apply tsum_congr
    intro j
    change ⟪U (columns j), carrierWeyl F (carrier D) f (U (columns j))⟫_ℂ =
      ⟪columns j, oscillatorWeyl (oscillatorLabel z) (columns j)⟫_ℂ
    have intertwine :
        carrierWeyl F (carrier D) f (U (columns j)) =
          U (oscillatorWeyl (oscillatorLabel z) (columns j)) :=
      hU f hf hfC (columns j)
    exact (congrArg (fun v => ⟪U (columns j),v⟫_ℂ) intertwine).trans
      (U.inner_map_map (columns j) (oscillatorWeyl (oscillatorLabel z) (columns j)))
  have hCov := finiteCovariance_value D b hf z (by
    dsimp only [z]
    rw [ampLp_ampLabel, complexLabel_realLabel, b.repr.symm_apply_apply])
  rw [hRead, oscillatorWeyl, hσ]
  change Complex.exp (-( (fun i => oscillatorPhaseLabel (oscillatorLabel z).1 (oscillatorLabel z).2 i)
      ⬝ᵥ finiteCovariance D b *ᵥ
      (fun i => oscillatorPhaseLabel (oscillatorLabel z).1 (oscillatorLabel z).2 i) : ℝ) / 2) = _
  rw [oscillatorPhaseLabel_oscillatorLabel, ← hCov]
  push_cast
  rw [neg_div]

/-- The concrete finite prior supplies the certified centered preparation
on the original Fock space at all sufficiently large physical scales. -/
theorem exists_loaded_prepared_gaussian {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp) :
    ∃ ρ : Density (fockCarrier x.F (carrier D)), ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, prepared T D M v R ∧
        ∃ s, recentered D x R s ∧ ∀ i, (T.ρ R).vec i =
          loadOrder w R (A.y a) s (multiplier D M • v)
            ((installCarrierDensity x.F (carrier D) ρ (length c R)).vec i) := by
  obtain ⟨ρ,hρ⟩ := exists_finiteCarrierGaussian x.F D
  exact ⟨ρ, loaded_prepared_of_finiteCarrierGaussian D M v ρ hρ⟩

/-- The concrete finite prior supplies the certified centered preparation
on the original Fock space at all sufficiently large physical scales. -/
theorem exists_prepared_gaussian {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, prepared T D M v R := by
  obtain ⟨ρ,hρ⟩ := exists_finiteCarrierGaussian x.F D
  exact prepared_of_finiteCarrierGaussian D M v ρ hρ

end QG.Scalar.Geometry.PriorGaussian
