import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularForm
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationEvents

/-! The active half-count is a bounded spectral multiplier on the original energy clip. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Removal Oscillator QG.Scalar.Binding
open BindingSourceRotation (wave_boost_rest spinMix)

open private regularSector_mass_sum from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

/-- A bounded representative of the half-count on the capped subspace. -/
def wickVertexDyadic_annularWeightSymbol (limit a : ℝ) : ℂ :=
  (Real.sqrt (min limit (max 0 a)) : ℝ)

theorem wickVertexDyadic_annularWeightSymbol_borel (limit : ℝ) :
    IsBoundedBorel (wickVertexDyadic_annularWeightSymbol limit) := by
  refine ⟨?_, Real.sqrt limit, ?_⟩
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.min (continuous_const.max continuous_id)))).measurable
  · intro a
    rw [wickVertexDyadic_annularWeightSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (min_le_left _ _)

/-- On the exact sharp energy window the norm of the bounded half-count
multiplier is precisely the full sector mass used in the translated form. -/
theorem wickVertexDyadic_annularWeight_norm {H : Hilbert} (S : Sectors H)
    {hbar e D : ℝ} (hh : 0 ≤ hbar) (he : 0 < e)
    {ann : Set Space3} (ha : MeasurableSet ann) (hAnn : ∀ k ∈ ann, e ≤ hbar * ‖k‖)
    (u : H.E) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let Q := (S.fock hbar).energy.P (Iic D)
    ‖N.bounded (wickVertexDyadic_annularWeightSymbol (D/e)) (Q u)‖ =
      Real.sqrt (wickVertexDyadic_annularMass S ha (Q u)) := by
  intro N Q
  let active := relativeEntry_countBandNumber ann ha
  let f := wickVertexDyadic_annularWeightSymbol (D/e)
  let w := Q u
  let z := N.bounded f w
  have h (n : ℕ) : (sectorInner (S.wave n z) (S.wave n z)).re =
      wickVertexDyadic_annularSectorMass S ha n w := by
    rw [← sector_integral_sq (S.valid n z)]
    apply integral_congr_ae
    have hN := active.spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel (D/e)) n w
    have hQ := (ShellObservable.charge hbar).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurable_fst measurableSet_Iic) n u
    have hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
      (ν := (Measure.count : Measure (Spins n)))
    filter_upwards [hp.ae hN, hp.ae hQ] with x hNz hQw
    change S.wave n z x.1 = f (active.value n x.1) • S.wave n w x.1 at hNz
    change S.wave n w x.1 = if (freeTotal hbar x.1).1 ≤ D then S.wave n u x.1 else 0 at hQw
    change ‖S.wave n z x.1 x.2‖^2 = active.value n x.1 * ‖S.wave n w x.1 x.2‖^2
    rw [congrFun hNz x.2]
    by_cases hE : (freeTotal hbar x.1).1 ≤ D
    · have hUpper : active.value n x.1 ≤ D/e := (le_div_iff₀ he).mpr (by
        rw [mul_comm]
        exact (relativeEntry_countBand_energy hh ha hAnn x.1).trans hE)
      have hLower : 0 ≤ active.value n x.1 := by
        change 0 ≤ ∑ i : Fin n, (if x.1 i ∈ ann then (1 : ℝ) else 0)
        exact Finset.sum_nonneg fun i _ => by split <;> norm_num
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, f, wickVertexDyadic_annularWeightSymbol,
        min_eq_right hUpper, max_eq_right hLower, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hLower]
    · rw [hQw, ite_eq_right hE]
      simp
  have heq : wickVertexDyadic_annularMass S ha w = ‖z‖^2 :=
    (tsum_congr h).symm.trans (regularSector_mass_sum S z).tsum_eq
  change ‖z‖ = Real.sqrt (wickVertexDyadic_annularMass S ha w)
  rw [heq, Real.sqrt_sq (norm_nonneg _)]

/-- Bounded multipliers of two diagonal observables commute on the same
physical Fock carrier. -/
theorem wickVertexDyadic_shellMultipliers_commute {H : Hilbert} (S : Sectors H)
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : ShellObservable X) (B : ShellObservable Y)
    {f : X → ℂ} {g : Y → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    Commute ((A.spectral S).bounded f) ((B.spectral S).bounded g) := by
  ext u
  apply S.ext
  intro n
  filter_upwards [A.spectral_bounded S hf n ((B.spectral S).bounded g u),
    B.spectral_bounded S hg n u, B.spectral_bounded S hg n ((A.spectral S).bounded f u),
    A.spectral_bounded S hf n u] with k h₁ h₂ h₃ h₄
  change S.wave n ((A.spectral S).bounded f ((B.spectral S).bounded g u)) k =
    S.wave n ((B.spectral S).bounded g ((A.spectral S).bounded f u)) k
  rw [h₁, h₂, h₃, h₄, smul_comm]

/-- Real radial multipliers commute with the same three operations as
their sharp spectral events. -/
theorem wickVertexDyadic_realRadialMultiplier_commutes {H : Hilbert} (S : Sectors H)
    {X : Type} [MeasurableSpace X] (A : ShellObservable X)
    {f : X → ℝ} (hf : IsBoundedBorel (fun x => (f x : ℂ)))
    (hRadial : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) → f (A.value n k) = f (A.value n l)) :
    let P := (A.spectral S).bounded (fun x => (f x : ℂ))
    (∀ g v, P (wickVertexDyadic_physicalRotation S g v) = wickVertexDyadic_physicalRotation S g (P v)) ∧
    (∀ v, P (S.sign v) = S.sign (P v)) ∧ (∀ v, P (S.mate v) = S.mate (P v)) := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · intro g v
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
    filter_upwards [A.spectral_bounded S hf n (wickVertexDyadic_physicalRotation S g v),
      hV v, hV (P v), hJ.ae (A.spectral_bounded S hf n v)] with k hL hv hP hJv
    have hJv' : S.wave n (P v) (J k) = (f (A.value n (J k)) : ℂ) • S.wave n v (J k) := hJv
    have hSame := hRadial n k (J k) fun i => (R.symm.norm_map (k i)).symm
    funext σ
    rw [hL, hP, hJv', ← hSame]
    simp only [Pi.smul_apply, smul_eq_mul, hv, spinMix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · intro v
    apply S.ext
    intro n
    have hSign (u : H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
        S.wave n (S.sign u) k σ = RowSign.weight σ * S.wave n u k σ :=
      RowSign.wave_sign (S.symmetries 1) n u
    filter_upwards [A.spectral_bounded S hf n (S.sign v), A.spectral_bounded S hf n v,
      hSign v, hSign (P v)] with k hL hR hv hP
    funext σ
    rw [hL, hP, hR]
    simp only [Pi.smul_apply, smul_eq_mul, hv]
    ring
  · intro v
    apply S.ext
    intro n
    have hNeg : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
      volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
        (fun _ => Measure.measurePreserving_neg _)
    filter_upwards [A.spectral_bounded S hf n (S.mate v), S.wave_mate v n, S.wave_mate (P v) n,
      hNeg.quasiMeasurePreserving.ae (A.spectral_bounded S hf n v)] with k hL hv hP hN
    have hN' : S.wave n (P v) (-k) = (f (A.value n (-k)) : ℂ) • S.wave n v (-k) := hN
    have hSame := hRadial n k (-k) fun i => (norm_neg (k i)).symm
    funext σ
    rw [hL, hv, hP]
    simp only [mateSector, hN', Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, ← hSame]

end QG.Scalar.Fields
