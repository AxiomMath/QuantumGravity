import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHardRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourOutside

/-! Exterior species and frequency events through the physical shell symmetries. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Scattering QG.Scalar.Binding QG.Canonical.BodyPlacement
open BindingSourceRotation (wave_boost_rest spinMix spinWeight spinEntry)
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private boundedAdd from QG.Spectral.Continuous
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

variable {H : Hilbert} {X : Type} [MeasurableSpace X]

def colourRadialSpecies (A : SpinShellObservable X) : Prop :=
  ∀ {n : ℕ} (k l : Shell n) (σ τ : Spins n),
    (∀ i, ‖k i‖ = ‖l i‖) → (∀ i, σ i = sc ↔ τ i = sc) → A.value k σ = A.value l τ

/-- A common orthogonal change of coordinates preserves the observable
when each leg retains its scalar or tensor species. -/
def colourOrthogonalSpecies (A : SpinShellObservable X) : Prop :=
  ∀ {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) (σ τ : Spins n),
    (∀ i, σ i = sc ↔ τ i = sc) → A.value k σ = A.value (fun i => R (k i)) τ

theorem colourRadialSpecies.orthogonal {A : SpinShellObservable X}
    (hA : colourRadialSpecies A) : colourOrthogonalSpecies A := by
  intro n R k σ τ hSpecies
  exact hA k (fun i => R (k i)) σ τ (fun i => (R.norm_map (k i)).symm) hSpecies

private theorem colour_spinWeight_species {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (σ τ : Spins n) (h : spinWeight R σ τ ≠ 0) (i : Fin n) :
    σ i = sc ↔ τ i = sc := by
  cases hs : σ i <;> cases ht : τ i
  all_goals try simp [sc]
  all_goals
    exfalso
    apply h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hs,ht]; rfl)

private theorem colour_spin_rotation (S : Sectors H) (A : SpinShellObservable X)
    (hA : colourOrthogonalSpecies A) {D : Set X} (hD : MeasurableSet D)
    (g : Rotation) (v : H.E) :
    let P := (A.spectral S).P D
    P (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (P v) := by
  intro P
  apply S.ext
  intro n
  let G := wickVertexDyadic_restFrame g
  have hG : G.L (1,0) = (1,0) := wickVertexDyadic_restFrame_fixes_time g 1
  let R := (vacancyLorentzRotation G hG).val
  let J := vacancyShellIsometry R.symm n
  have hV (u : H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
      S.wave n (wickVertexDyadic_physicalRotation S g u) k σ =
        spinMix R (S.wave n u (J k)) σ := wave_boost_rest (S.fock 1) G hG n u
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  filter_upwards [A.event S D hD (wickVertexDyadic_physicalRotation S g v) n, hV v, hV (P v),
    hJ.ae (A.event S D hD v n)] with k hp hv hP hJv
  funext σ
  rw [hp σ, hP σ, hv σ]
  simp only [spinMix]
  split_ifs with hσ
  · apply Finset.sum_congr rfl
    intro τ _
    by_cases h : spinWeight R σ τ = 0
    · simp [h]
    · have he : A.value k σ = A.value (J k) τ :=
        hA R.symm k σ τ (colour_spinWeight_species R σ τ h)
      rw [hJv τ, ite_eq_left (he ▸ hσ)]
  · symm
    apply Finset.sum_eq_zero
    intro τ _
    by_cases h : spinWeight R σ τ = 0
    · simp [h]
    · have he : A.value k σ = A.value (J k) τ :=
        hA R.symm k σ τ (colour_spinWeight_species R σ τ h)
      rw [hJv τ, ite_eq_right (he ▸ hσ), mul_zero]

private theorem colour_spin_sign (S : Sectors H) (A : SpinShellObservable X)
    {D : Set X} (hD : MeasurableSet D) (v : H.E) :
    let P := (A.spectral S).P D
    P (S.sign v) = S.sign (P v) := by
  intro P
  apply S.ext
  intro n
  have hSign (u : H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
      S.wave n (S.sign u) k σ = RowSign.weight σ * S.wave n u k σ :=
    RowSign.wave_sign (S.symmetries 1) n u
  filter_upwards [A.event S D hD (S.sign v) n, A.event S D hD v n,
    hSign v, hSign (P v)] with k hp hv hs hP
  funext σ
  rw [hp σ, hP σ, hv σ, hs σ]
  split <;> simp

private theorem colour_spin_mate (S : Sectors H) (A : SpinShellObservable X)
    (hA : colourOrthogonalSpecies A) {D : Set X} (hD : MeasurableSet D) (v : H.E) :
    let P := (A.spectral S).P D
    P (S.mate v) = S.mate (P v) := by
  intro P
  apply S.ext
  intro n
  have hNeg : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [A.event S D hD (S.mate v) n, S.wave_mate v n, S.wave_mate (P v) n,
    hNeg.quasiMeasurePreserving.ae (A.event S D hD v n)] with k hp hv hP hN
  funext σ
  rw [hp σ, hP, hv]
  have he : A.value k σ = A.value (-k) σ :=
    hA (LinearIsometryEquiv.neg ℝ) k σ σ (fun _ => Iff.rfl)
  change (if A.value k σ ∈ D then conj (S.wave n v (-k) σ) else 0) =
    conj (S.wave n (P v) (-k) σ)
  rw [hN σ, ← he]
  split <;> simp

private theorem colour_spin_energy_phase (S : Sectors H) (A : SpinShellObservable X)
    (ħ : ℝ) {D : Set X} (hD : MeasurableSet D) (p : Spectrum H)
    (hp : p = (S.fock ħ).energy ∨ p = (relativeEntry_countSquareEnergy ħ).spectral S)
    (t : ℝ) (v : H.E) :
    let P := (A.spectral S).P D
    P (p.bounded (wave t) v) = p.bounded (wave t) (P v) := by
  intro P
  rcases hp with rfl | rfl
  · apply colour_spin_diagonal S A hD _ (f := fun _ k => wave t (freeTotal ħ k).1)
    intro n u
    change ∀ᵐ k ∂volume,
      S.wave n ((marginal (S.fock ħ).charge measurable_fst).spectral.bounded (wave t) u) k = _
    rw [marginalBounded (S.fock ħ).charge measurable_fst (waveBB t)]
    exact S.charge_bounded (hbar := ħ)
      ⟨(waveBB t).1.comp measurable_fst, 1, fun p => (waveNorm t p.1).le⟩ n u
  · exact colour_spin_diagonal S A hD _ (fun n u =>
      (relativeEntry_countSquareEnergy ħ).spectral_bounded S (waveBB t) n u) v

private theorem colour_spin_projection_block (S : Sectors H) (A : SpinShellObservable X)
    (hA : colourOrthogonalSpecies A) (ħ wE wSq : ℝ) {D F : Set X}
    (hD : MeasurableSet D) (hF : MeasurableSet F) (T : Op H) :
    let P := (A.spectral S).P D
    let Q := (A.spectral S).P F
    P.comp (T.comp Q) = 0 →
      P.comp ((wickVertexDyadic_projectedShell S ħ wE wSq T).comp Q) = 0 := by
  intro P Q hZero
  refine relativeEntry_countOrderedAverages_zero_block _ _ _ _ _ _ _
    wickVertexPlateauWindow_integrable
    (colour_spin_energy_phase S A ħ hD) (colour_spin_energy_phase S A ħ hF) ?_
  exact wickVertexDyadic_symmetryProjection_zeroBlock S _ _ _ T P Q
    (colour_spin_rotation S A hA hD)
    (fun g v => by
      simp only [wickVertexDyadic_physicalRotation_symm]
      exact (colour_spin_rotation S A hA hF g⁻¹ v).symm)
    (colour_spin_sign S A hD) (fun v => (colour_spin_sign S A hF v).symm)
    (colour_spin_mate S A hA hD) (fun v => (colour_spin_mate S A hA hF v).symm) hZero

/-- The Haar projection and both energy averages preserve the actual exterior species event. -/
theorem colour_projectedShell_spin_event (S : Sectors H) (A : SpinShellObservable X)
    (hA : colourOrthogonalSpecies A) (ħ wE wSq : ℝ) {D : Set X}
    (hD : MeasurableSet D) (T : Op H)
    (hT : T.comp ((A.spectral S).P D) = ((A.spectral S).P D).comp T) :
    let P := (A.spectral S).P D
    let M := wickVertexDyadic_projectedShell S ħ wE wSq T
    M.comp P = P.comp M := by
  intro P M
  let E := A.spectral S
  let Q := E.P Dᶜ
  have hEmpty : E.P ∅ = 0 := by
    ext v
    exact (lawZero E MeasurableSet.empty v).mp measure_empty
  have hPQ : P.comp Q = 0 := by
    change E.P D * E.P Dᶜ = 0
    rw [← E.inter _ _ hD hD.compl, inter_compl_self, hEmpty]
  have hQP : Q.comp P = 0 := by
    change E.P Dᶜ * E.P D = 0
    rw [← E.inter _ _ hD.compl hD, compl_inter_self, hEmpty]
  have hInd : ind D + ind Dᶜ = (1 : X → ℂ) := by
    ext x
    by_cases hx : x ∈ D <;> simp [ind, hx]
  have hSum : P + Q = ContinuousLinearMap.id ℂ H.E := by
    ext v
    change E.P D v + E.P Dᶜ v = v
    rw [← boundedInd E hD, ← boundedInd E hD.compl, ← boundedAdd E (indBB hD) (indBB hD.compl),
      hInd, boundedOne]
  have hLeft : P.comp (M.comp Q) = 0 :=
    colour_spin_projection_block S A hA ħ wE wSq hD hD.compl T (by
      change P.comp (T.comp Q) = 0
      rw [← ContinuousLinearMap.comp_assoc, ← hT, ContinuousLinearMap.comp_assoc, hPQ,
        ContinuousLinearMap.comp_zero])
  have hRight : Q.comp (M.comp P) = 0 :=
    colour_spin_projection_block S A hA ħ wE wSq hD.compl hD T (by
      change Q.comp (T.comp P) = 0
      rw [hT, ← ContinuousLinearMap.comp_assoc, hQP, ContinuousLinearMap.zero_comp])
  calc
    M.comp P = (P+Q).comp (M.comp P) := by rw [hSum, ContinuousLinearMap.id_comp]
    _ = P.comp (M.comp P) := by rw [ContinuousLinearMap.add_comp, hRight, add_zero]
    _ = P.comp (M.comp (P+Q)) := by
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, hLeft, add_zero]
    _ = P.comp M := by rw [hSum, ContinuousLinearMap.comp_id]

end QG.Scalar.Dynamics.Radiation
