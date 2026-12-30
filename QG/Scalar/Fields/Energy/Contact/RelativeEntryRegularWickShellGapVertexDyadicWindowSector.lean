import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-! Adjacent number blocks of the full energy-window operator. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral
open private boundedSmul from QG.Spectral.Continuous
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countDiagonal_commute from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage
open private countMiddleTranslate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

variable {H : Hilbert}

private theorem wickVertexDyadic_observable_event_comp (S : Sectors H)
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : ShellObservable X) (B : ShellObservable Y) {p : Set X} {q : Set Y}
    (hp : MeasurableSet p) (hq : MeasurableSet q) :
    ((A.spectral S).P p).comp ((B.spectral S).P q) =
      ((B.spectral S).P q).comp ((A.spectral S).P p) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  apply S.ext
  intro n
  filter_upwards [A.spectral_event S p hp n ((B.spectral S).P q v),
    B.spectral_event S q hq n v, B.spectral_event S q hq n ((A.spectral S).P p v),
    A.spectral_event S p hp n v] with k h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄]
  split <;> split <;> rfl

private theorem wickVertexDyadic_numberWindow_commutes (S : Sectors H)
    (ħ : ℝ) (d : ℝ) (n : ℕ) (v : H.E) :
    (S.fock ħ).energy.P (Iic d) (countNumberSector S n v) =
      countNumberSector S n ((S.fock ħ).energy.P (Iic d) v) :=
  DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S (ShellObservable.charge ħ)
    ShellObservable.number (measurable_fst measurableSet_Iic) (measurableSet_singleton (n : ℝ))) v

private theorem wickVertexDyadic_number_phase (S : Sectors H) (ħ : ℝ) (n : ℕ) :
    let E := (S.fock ħ).energy
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    ∀ A : Spectrum H, A = E ∨ A = Sq →
      ∀ t v, countNumberSector S n (A.bounded (wave t) v) =
        A.bounded (wave t) (countNumberSector S n v) := by
  intro E Sq A h
  have hE (t : ℝ) (m : ℕ) (v : H.E) :
      ∀ᵐ k ∂volume, S.wave m (E.bounded (wave t) v) k =
        wave t (freeTotal ħ k).1 • S.wave m v k := by
    change ∀ᵐ k ∂volume,
      S.wave m ((marginal (S.fock ħ).charge measurable_fst).spectral.bounded (wave t) v) k = _
    rw [marginalBounded (S.fock ħ).charge measurable_fst (waveBB t)]
    exact S.charge_bounded (hbar := ħ)
      ⟨(waveBB t).1.comp measurable_fst, 1, fun p => (waveNorm t p.1).le⟩ m v
  rcases h with rfl | rfl
  · exact countDiagonal_commute S ShellObservable.number (measurableSet_singleton (n : ℝ)) hE
  · exact countDiagonal_commute S ShellObservable.number (measurableSet_singleton (n : ℝ))
      (fun t m v => (relativeEntry_countSquareEnergy ħ).spectral_bounded S (waveBB t) m v)

/-- Both ordered averages preserve the matrix block between any two
specified Fock sectors. -/
theorem wickVertexDyadic_numberAverage_compression (S : Sectors H)
    (ħ wE wSq : ℝ) (T : Op H) (a b : ℕ) :
    let E := (S.fock ħ).energy
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    let avg (A : Op H) := relativeEntry_countOrderedAverages E Sq wE wSq A
      wickVertexPlateauWindow_integrable
    (countNumberSector S a).comp ((avg T).comp (countNumberSector S b)) =
      avg ((countNumberSector S a).comp (T.comp (countNumberSector S b))) := by
  intro E Sq avg
  unfold avg relativeEntry_countOrderedAverages
  rw [relativeEntry_countAverage_compression _ _ _ _ _ wickVertexPlateauWindow_integrable
    (wickVertexDyadic_number_phase S ħ a Sq (Or.inr rfl))
    (wickVertexDyadic_number_phase S ħ b Sq (Or.inr rfl)),
    relativeEntry_countAverage_compression _ _ _ _ _ wickVertexPlateauWindow_integrable
      (wickVertexDyadic_number_phase S ħ a E (Or.inl rfl))
      (wickVertexDyadic_number_phase S ħ b E (Or.inl rfl))]

private theorem wickVertexDyadic_annihilation_number (S : Sectors H) (m n : ℕ)
    {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1)) (v : H.E) :
    relativeEntry_countAnnihilation S m hK (countNumberSector S n v) =
      if n = 1+m then relativeEntry_countAnnihilation S m hK v else 0 := by
  by_cases hn : n = 1+m
  · rw [ite_eq_left hn, hn]
    exact relativeEntry_countAnnihilation_input S m hK v
  · rw [ite_eq_right hn, ← relativeEntry_countAnnihilation_input S m hK]
    have h : (countNumberSector S (1+m)).comp (countNumberSector S n) = 0 := by
      let A := ShellObservable.number.spectral S
      let p : Set ℝ := {((1+m : ℕ) : ℝ)}
      let q : Set ℝ := {(n : ℝ)}
      have hd : p ∩ q = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have e := (mem_singleton_iff.mp hx.2).symm.trans (mem_singleton_iff.mp hx.1)
        exact hn (by exact_mod_cast e)
      change A.P p * A.P q = 0
      rw [← A.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), hd]
      have h0 : ind (∅ : Set ℝ) = (0 : ℝ → ℂ) := by funext x; simp [ind]
      rw [← boundedInd A MeasurableSet.empty, h0]
      ext u
      simpa only [zero_smul, zero_apply] using (boundedSmul A 0 bbOne u)
    have h' : countNumberSector S (1+m) (countNumberSector S n v) = 0 :=
      DFunLike.congr_fun h v
    rw [h', map_zero]

/-- A translated upward contact of spectator number `m` has a single
number block, from `1+m` to `2+m`, on the original Fock space. -/
theorem wickVertexDyadic_shellContact_number {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    {I : Finset (WickVertexShellCell N)} (t : WickVertexShellIndex I) (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (n : Fin 9 → ℕ) (m a b : ℕ) (u v : H.E) :
    wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m
      (countNumberSector S a u) (countNumberSector S b v) =
      if a = 2+m ∧ b = 1+m then wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n m u v else 0 := by
  unfold wickVertexDyadic_shellContact wickVertexCubeTranslatedForm
  have hm : 1+(m+1) = 2+m := by omega
  simp only [wickVertexDyadic_annihilation_number, hm]
  by_cases ha : a = 2+m <;> by_cases hb : b = 1+m <;> simp [ha, hb]

/-- Testing the full upward window operator on a pair of number sectors
reduces the all-sector sum to its unique translated contact. -/
theorem wickVertexDyadic_windowForm_number {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (a b : ℕ) (u v : H.E) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D
      (countNumberSector S a u) (countNumberSector S b v) =
      if h : ∃ m : ℕ, a = 2+m ∧ b = 1+m then
        ∑ t : WickVertexShellIndex I, ∑' n,
          wickVertexDyadic_shellContact C c R ρ s ℓ t S cap F n h.choose (Q u) (Q v)
      else 0 := by
  intro Q
  unfold wickVertexDyadic_windowForm
  simp_rw [wickVertexDyadic_numberWindow_commutes, wickVertexDyadic_shellContact_number]
  split
  · rename_i h
    apply Finset.sum_congr rfl
    intro t _
    apply tsum_congr
    intro n
    rw [tsum_eq_single h.choose]
    · rw [ite_eq_left h.choose_spec]
    · intro m hm
      apply ite_eq_right
      intro hm'
      have he := h.choose_spec.1
      have he' := hm'.1
      exact hm (by omega)
  · rename_i h
    have hNot (m : ℕ) : ¬(a = 2+m ∧ b = 1+m) := fun hm => h ⟨m, hm⟩
    simp only [ite_eq_right (hNot _), tsum_zero, Finset.sum_const_zero]

end QG.Scalar.Fields
