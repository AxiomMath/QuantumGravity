import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationEvents
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage

/-! Exact intertwining of the original radial spectral phases with the physical actions. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Binding
open BindingSourceRotation (wave_boost_rest spinMix)
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

theorem wickVertexDyadic_radialPhase_intertwines {H : Hilbert} (S : Sectors H)
    (A : Spectrum H) (F : ∀ n, Shell n → ℝ)
    (hF : ∀ t n v, ∀ᵐ k ∂volume, S.wave n (A.bounded (wave t) v) k =
      wave t (F n k) • S.wave n v k)
    (hRadial : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) → F n k = F n l) :
    (∀ t g v, A.bounded (wave t) (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (A.bounded (wave t) v)) ∧
    (∀ t v, A.bounded (wave t) (S.sign v) = S.sign (A.bounded (wave t) v)) ∧
    (∀ t v, A.bounded (wave t) (S.mate v) = S.mate (A.bounded (wave (-t)) v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t g v
    apply S.ext
    intro n
    let G := wickVertexDyadic_restFrame g
    have hG : G.L (1,0) = (1,0) := wickVertexDyadic_restFrame_fixes_time g 1
    let R := (vacancyLorentzRotation G hG).val
    let J := vacancyShellIsometry R.symm n
    have hV (u : H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
        S.wave n (wickVertexDyadic_physicalRotation S g u) k σ =
          spinMix R (S.wave n u (J k)) σ :=
      wave_boost_rest (S.fock 1) G hG n u
    have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
    filter_upwards [hF t n (wickVertexDyadic_physicalRotation S g v), hV v,
      hV (A.bounded (wave t) v), hJ.ae (hF t n v)] with k hL hv hR hJv
    have hJv' : S.wave n (A.bounded (wave t) v) (J k) =
        wave t (F n (J k)) • S.wave n v (J k) := hJv
    funext σ
    rw [hL, hR, hJv', ← hRadial n k (J k) (fun i => (R.symm.norm_map (k i)).symm)]
    simp only [Pi.smul_apply, smul_eq_mul, hv, spinMix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  · intro t v
    apply S.ext
    intro n
    have hSign (u : H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
        S.wave n (S.sign u) k σ = RowSign.weight σ * S.wave n u k σ :=
      RowSign.wave_sign (S.symmetries 1) n u
    filter_upwards [hF t n (S.sign v), hF t n v, hSign v, hSign (A.bounded (wave t) v)]
      with k hL hPhase hv hR
    funext σ
    rw [hL, hR, hPhase]
    simp only [Pi.smul_apply, smul_eq_mul, hv]
    ring
  · intro t v
    apply S.ext
    intro n
    have hNeg : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
      volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
        (fun _ => Measure.measurePreserving_neg _)
    filter_upwards [hF t n (S.mate v), S.wave_mate v n, S.wave_mate (A.bounded (wave (-t)) v) n,
      hNeg.quasiMeasurePreserving.ae (hF (-t) n v)] with k hL hv hR hNegv
    have hNegv' : S.wave n (A.bounded (wave (-t)) v) (-k) =
        wave (-t) (F n (-k)) • S.wave n v (-k) := hNegv
    funext σ
    rw [hL, hv, hR]
    simp only [mateSector]
    rw [hNegv', ← hRadial n k (-k) (fun i => (norm_neg (k i)).symm)]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    have hWave := congrFun (waveNeg t) (F n k)
    change wave (-t) (F n k) = conj (wave t (F n k)) at hWave
    rw [hWave, Complex.conj_conj]
    rfl

/-- The two spectra in the ordered shell averages intertwine with the
physical actions. The antiunitary mate reverses the phase parameter. -/
theorem wickVertexDyadic_physicalPhase_intertwines {H : Hilbert} (S : Sectors H)
    (ħ : ℝ) (A : Spectrum H)
    (hA : A = (S.fock ħ).energy ∨ A = (relativeEntry_countSquareEnergy ħ).spectral S) :
    (∀ t g v, A.bounded (wave t) (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (A.bounded (wave t) v)) ∧
    (∀ t v, A.bounded (wave t) (S.sign v) = S.sign (A.bounded (wave t) v)) ∧
    (∀ t v, A.bounded (wave t) (S.mate v) = S.mate (A.bounded (wave (-t)) v)) := by
  rcases hA with rfl | rfl
  · apply wickVertexDyadic_radialPhase_intertwines S _ (fun _ k => (freeTotal ħ k).1)
    · intro t n v
      change ∀ᵐ k ∂volume, S.wave n
        ((marginal (S.fock ħ).charge measurable_fst).spectral.bounded (wave t) v) k = _
      rw [marginalBounded (S.fock ħ).charge measurable_fst (waveBB t)]
      exact S.charge_bounded (hbar := ħ)
        ⟨(waveBB t).1.comp measurable_fst, 1, fun p => (waveNorm t p.1).le⟩ n v
    · intro n k l h
      simp only [freeTotal_time, h]
  · apply wickVertexDyadic_radialPhase_intertwines S _ (relativeEntry_countSquareEnergy ħ).value
    · exact fun t n v => (relativeEntry_countSquareEnergy ħ).spectral_bounded S (waveBB t) n v
    · intro n k l h
      simp only [relativeEntry_countSquareEnergy, h]

end QG.Scalar.Fields
