import QG.Canonical.BlackHoles.MassClock

/-! Install the mass-clock fraction from the selected native stages on the
actual path. The energy fit and trajectory are inherited from the input. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Geometry.NativeFractionFit
open ScalarModel ScalarModel.BH
open QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
  {s : Schedule} {a : QG.Canonical.BH.Pair J}

/-- Assign the native integral as the fraction symbol at every stage. -/
def Fits.withNativeFraction (b : Fits) (S : ∀ j, Stage s j) : Fits :=
  { b with fraction := fun j z => (S j).fitted z }

def withNativeFraction (p : FittedPath s a) (S : ∀ j, Stage s j) : FittedPath s a :=
  { p with
    symbols := Fits.withNativeFraction p.symbols S
    follows := p.follows }

def launchCentres (p : FittedPath s a) (R : ℝ) : Set Amp :=
  {y | ∃ i t, t ∈ Set.Icc 0 (2 * activation s R / R) ∧
    (y = p.z i R t ∨ y = QG.Canonical.ClockMargins.referencePath a i t)}

def nativePlane (R : ℝ) (j : ℕ) (y : Amp) {n : ℕ} (v : Fin n → Amp)
    (p : Fin n → ℝ) : Amp :=
  native R j (y + ∑ i, p i • toEnergy units (v i))

variable (d : Canonical.BH.HighClock x f J)

/-- The geometric premise and count headroom for the chosen stages on the
same finite-dimensional germs used by the coherent raw fit. -/
def StagesOnGerms (S : ∀ j, Stage d.s j) (centres : ℝ → Set Amp) : Prop :=
  ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
    ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      ∃ η > (0 : ℝ), ∀ᶠ p : Fin n → ℝ in 𝓝 0,
        let z := nativePlane R j y v p
        let u := nativeVector (x := x) j z
        (S j).onTube z ∧ u ∈ x.F.number.root.domain ∧
          rawMean x.F.number u ≤ (r j)^2 * (d.data.windows.counts.edge j - η)

theorem calibrates_withNativeFraction (b : Fits) (S : ∀ j, Stage d.s j)
    (centres : ℝ → Set Amp) (hValid : ∀ j ≥ d.s.floor, (S j).valid)
    (hMesh : ∀ z, Amplitude z → Tendsto
      (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    (hTube : StagesOnGerms d S centres) :
    Calibrates d (Fits.withNativeFraction b S) centres := by
  refine ⟨S, hValid, hMesh, ?_⟩
  intro n v hv
  filter_upwards [hTube n v hv] with R hR y hy j hj ha
  obtain ⟨η, hη, hGerm⟩ := hR y hy j hj ha
  exact ⟨η, hη, hGerm.mono fun _ h => ⟨h.1, rfl, h.2⟩⟩

/-- The remaining operator estimate, expressed against the literal chosen
native integral on each active perturbation plane. -/
def NativeCoherentJets (S : ∀ j, Stage d.s j) (centres : ℝ → Set Amp) : Prop :=
  ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) → ∀ k : ℕ, ∀ ε > (0 : ℝ),
    ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      let F := fun p => (S j).fitted (nativePlane R j y v p)
      let Q := fun p => nativeRead d j true (nativePlane R j y v p)
      ContDiffAt ℝ k F 0 ∧ ‖iteratedFDeriv ℝ k (Q - F) 0‖ ≤ R^(-2+ε)

/-- Old coherent energy jets and new native integral jets use the same
clock and the same centres. -/
theorem calibratedJets_withNativeFraction (b : Fits) (S : ∀ j, Stage d.s j)
    {centres : ℝ → Set Amp} (hOld : calibratedJets d b centres)
    (hNative : NativeCoherentJets d S centres) :
    calibratedJets d (Fits.withNativeFraction b S) centres := by
  intro n v hv k ε hε
  filter_upwards [hOld n v hv k ε hε, hNative n v hv k ε hε] with R hR hF y hy j hj
  refine ⟨(hR y hy j hj).1, fun ha => ?_⟩
  obtain ⟨hSmooth, hError⟩ := hF y hy j hj ha
  exact ⟨hSmooth, ((hR y hy j hj).2 ha).2.1, hError⟩

/-- A previously calibrated raw coherent fit can be reused after its fraction
symbol is identified with the chosen integral on the same germs. -/
theorem nativeCoherentJets_of_eventuallyEq (b : Fits) (S : ∀ j, Stage d.s j)
    {centres : ℝ → Set Amp} (hOld : calibratedJets d b centres)
    (hEq : ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
        (fun p : Fin n → ℝ => (S j).fitted (nativePlane R j y v p)) =ᶠ[𝓝 0]
          fun p => b.fraction j (nativePlane R j y v p)) :
    NativeCoherentJets d S centres := by
  intro n v hv k ε hε
  filter_upwards [hOld n v hv k ε hε, hEq n v hv] with R hR hGerm y hy j hj ha
  let F := fun p => (S j).fitted (nativePlane R j y v p)
  let G := fun p => b.fraction j (nativePlane R j y v p)
  let Q := fun p => nativeRead d j true (nativePlane R j y v p)
  have eq : F =ᶠ[𝓝 0] G := hGerm y hy j hj ha
  have hOldJet : ContDiffAt ℝ k G 0 ∧ ContDiffAt ℝ k Q 0 ∧
      ‖iteratedFDeriv ℝ k (Q-G) 0‖ ≤ R^(-2+ε) := (hR y hy j hj).2 ha
  have eqD := ((Filter.EventuallyEq.rfl.sub eq : Q-F =ᶠ[𝓝 0] Q-G).iteratedFDeriv
    (𝕜 := ℝ) k).eq_of_nhds
  exact ⟨hOldJet.1.congr_of_eventuallyEq eq, eqD.symm ▸ hOldJet.2.2⟩

theorem placed_withNativeFraction (p : FittedPath d.s a) (S : ∀ j, Stage d.s j)
    (hOld : placed d p) (hNative : NativeCoherentJets d S (launchCentres p)) :
    placed d (withNativeFraction p S) := by
  refine ⟨?_, hOld.2⟩
  intro i ε hε
  have hAnn : ∀ j : Fin 0, Annular (Fin.elim0 j) := fun j => Fin.elim0 j
  have hZero := hNative 0 Fin.elim0 hAnn 0 1 zero_lt_one
  filter_upwards [hOld.1 i ε hε, hZero, eventually_ge_atTop ε⁻¹] with R hPlace hJet hR t ht j hj
  refine ⟨(hPlace t ht j hj).1, ?_⟩
  intro ha
  have hy : p.z i R t ∈ launchCentres p R := ⟨i, t, ht, Or.inl rfl⟩
  have hb := (hJet _ hy j hj ha).2
  rw [norm_iteratedFDeriv_zero] at hb
  simp only [Pi.sub_apply, nativePlane, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    nativeRead, ↓reduceIte, Real.norm_eq_abs] at hb
  change |(ev (nativeVector (x := x) j (native R j (p.z i R t))) (d.data.windows.Z j)).re -
    (S j).fitted (native R j (p.z i R t))| ≤ ε
  apply hb.trans
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  exact (inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hε) hR) hε).2 hR

/-- The three mass-clock fit fields are produced for the same modified path. -/
theorem withNativeFraction_fields (p : FittedPath d.s a) (S : ∀ j, Stage d.s j)
    (hValid : ∀ j ≥ d.s.floor, (S j).valid)
    (hMesh : ∀ z, Amplitude z → Tendsto
      (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0))
    (hTube : StagesOnGerms d S (launchCentres p))
    (hJets : calibratedJets d p.symbols (launchCentres p))
    (hPlace : placed d p) (hNative : NativeCoherentJets d S (launchCentres p)) :
    let q := withNativeFraction p S
    calibratedJets d q.symbols (launchCentres q) ∧
      Calibrates d q.symbols (launchCentres q) ∧ placed d q :=
  ⟨calibratedJets_withNativeFraction d p.symbols S hJets hNative,
    calibrates_withNativeFraction d p.symbols S _ hValid hMesh hTube,
    placed_withNativeFraction d p S hPlace hNative⟩

/-- The trapping comparison can use the same stage family on its broader
centres, provided the raw fraction jets are available on those centres. -/
def fitModelWithNativeFraction (M : FitModel x J) (S : ∀ j, Stage M.clock.s j) :
    FitModel x J :=
  { M with symbols := Fits.withNativeFraction M.symbols S }

theorem fitModelWithNativeFraction_solves {ι : Type*} (M : FitModel x J)
    (S : ∀ j, Stage M.clock.s j) (y : ι → ℝ → Amp) (start : ι → ℝ → ℝ)
    (marks : LinearTrapping.Marks ι) (hSolves : M.solves y start marks)
    (hNative : NativeCoherentJets M.clock S (M.centres y start marks)) :
    (fitModelWithNativeFraction M S).solves y start marks :=
  ⟨hSolves.1,
    calibratedJets_withNativeFraction M.clock M.symbols S hSolves.2 hNative⟩

end QG.Scalar.Geometry.NativeFractionFit
