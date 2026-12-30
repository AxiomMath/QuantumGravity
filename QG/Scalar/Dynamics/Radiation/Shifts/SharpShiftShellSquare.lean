import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSquareInstalled

/-! Exact fixation by both orientations of the literal outer word. -/

noncomputable section
open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness QG.Canonical
open QG.Canonical.RadialDelay (Windows)
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSpeciesCompression (PairDyads)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start : ℝ}
variable {s : Schedule} {visible first : ℕ}
variable {K A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert}
variable {near L : ℕ → Op completedHilbert} {T₀ Tg : Bool → ℕ → Op completedHilbert}
variable {F H G : ℕ → Op completedHilbert} {C B a : ℝ} {D : PairDyads} {ha : 0 < a}
variable {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)}

local notation "stage" => (fun j => W.stage (r j))

private theorem outerWord_fixed_of_guards
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hSa : Anchor c W start F Sa.map) (hSs : Slow c W start B H G Ss.map)
    (hR : RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map)
    (hB : 0 < B) {P : ∀ n, Shell n → Prop} {v : completedHilbert.E}
    (hv : OuterShellSupport c P v)
    (hCommon : ∀ j ≥ visible, ∀ n (k : Shell n), P n k → ¬outerVisibleCarrier c visible j stage k)
    (hSub : ∀ j ≥ first, ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬outerSubtractionEligible c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k)
    (hConv : ∀ j ≥ first, ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬RegisteredConversionGate.eligible c (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k)
    (hCarrier : ∀ n (k : Shell n), P n k → ¬CellRegion.carrier c W start k) :
    (outerWord U₀ Ug Sa Ss R).map v = v ∧ (outerWord U₀ Ug Sa Ss R).map.symm v = v := by
  obtain ⟨h₀f, h₀i⟩ := outerSquare_ordered_fixed h₀.ordered hB hv hCommon hSub
  obtain ⟨hgf, hgi⟩ := outerSquare_ordered_fixed hg.ordered hB hv hCommon hSub
  obtain ⟨hSaf, hSai⟩ := outerSquare_occupied_fixed W start hv hCarrier _ hSa.sandwich
  obtain ⟨hSsf, hSsi⟩ := outerSquare_occupied_fixed W start hv hCarrier _ hSs.sandwich
  obtain ⟨hRf, hRi⟩ := outerSquare_species_fixed hR hB hv hConv
  let U : Unitary completedHilbert completedHilbert := U₀.map
  let V : Unitary completedHilbert completedHilbert := Ug.map
  let A : Unitary completedHilbert completedHilbert := Sa.map
  let S : Unitary completedHilbert completedHilbert := Ss.map
  let Q : Unitary completedHilbert completedHilbert := R.map
  refine ⟨?_, ?_⟩
  · change Q.symm (A.symm (S.symm (V (U.symm v)))) = v
    rw [show U.symm v = v from h₀i, show V v = v from hgf, show S.symm v = v from hSsi,
      show A.symm v = v from hSai, show Q.symm v = v from hRi]
  · change U (V.symm (S (A (Q v)))) = v
    rw [show Q v = v from hRf, show A v = v from hSaf, show S v = v from hSsf,
      show V.symm v = v from hgi, show U v = v from h₀f]

/-- The strict physical square cap with numerator one and the laboratory
energy cap imply exact fixation in both orientations, uniformly in the column. -/
theorem sharp_outer_square_fixed_signed
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hSa : Anchor c W start F Sa.map) (hSs : Slow c W start B H G Ss.map)
    (hR : RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map)
    (hB : 0 < B) (hFirst : 1 ≤ W.stage (r first)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ v, boundedEnergy (base c) (c.mass*ℓ^3) v →
      SquareCap (base c) (Real.sqrt (1/(1+(W.stage (ℓ^5) : ℝ)))) v →
      (outerWord U₀ Ug Sa Ss R).map v = v ∧ (outerWord U₀ Ug Sa Ss R).map.symm v = v := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with ℓ hℓ v hv hSquare
  have hSmall j (hj : first ≤ j) n (k : Shell n) (hk : OuterSquareShell c W ℓ n k)
      (hWindow : r j/4 ≤ Body.energy c k) :=
    outerSquare_small_miss W hℓ (hFirst.trans (W.increasing
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj))) hk hWindow
  refine outerWord_fixed_of_guards h₀ hg hSa hSs hR hB (outerSquare_supported W hv hSquare) ?_ ?_ ?_ ?_
  · exact fun j _ _ k hk => outerSquare_common_miss W hℓ visible j hk
  · exact fun j hj n k hk hWindow h => (hSmall j hj n k hk hWindow).not_gt h.2.1
  · exact fun j hj n k hk hWindow h => (hSmall j hj n k hk hWindow).not_gt h.2.2.2.1
  · exact fun _ k hk => outerSquare_carrier_miss W start hℓ hk

/-- Forward fixation for the joint physical-energy and strict square cut. -/
theorem sharp_outer_square_fixed
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hSa : Anchor c W start F Sa.map) (hSs : Slow c W start B H G Ss.map)
    (hR : RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map)
    (hB : 0 < B) (hFirst : 1 ≤ W.stage (r first)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ v, boundedEnergy (base c) (c.mass*ℓ^3) v →
      SquareCap (base c) (Real.sqrt (1/(1+(W.stage (ℓ^5) : ℝ)))) v →
      (outerWord U₀ Ug Sa Ss R).map v = v :=
  (sharp_outer_square_fixed_signed h₀ hg hSa hSs hR hB hFirst).mono
    fun _ h v hE hSquare => (h v hE hSquare).1

/-- The low-frequency column is fixed at every radius a ≥ 1, once the first
conversion dyad lies on the slow-stage tail. -/
theorem sharp_outer_ultrasoft_fixed
    (h₀ : FromRows c s visible first stage K A₀ near T₀ C B U₀.map)
    (hg : FromRows c s visible first stage K Ag near Tg C B Ug.map)
    (hSa : Anchor c W start F Sa.map) (hSs : Slow c W start B H G Ss.map)
    (hR : RegisteredSpeciesBlocks.Installed D c s stage ha L B first R.map)
    (hB : 0 < B)
    (hStage : ∀ j ≥ first, 1 ≤ W.stage (r j) ∧ (W.stage (r j) : ℝ) ≤ (r j/4)^4) :
    ∀ a ≥ (1 : ℝ), ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      (outerWord U₀ Ug Sa Ss R).map v = v ∧ (outerWord U₀ Ug Sa Ss R).map.symm v = v := by
  intro a' ha' v hv
  refine outerWord_fixed_of_guards h₀ hg hSa hSs hR hB (outerSoft_supported hv) ?_ ?_ ?_ ?_
  · exact fun j _ _ k hk h => outerSoft_visible_miss visible j hk h.1.1
  · intro j _ n k hk _ h
    obtain ⟨i, hi, _, _⟩ := h.2.2
    exact outerSoft_visible_miss visible i hk hi.1
  · intro j hj n k hk hWindow h
    obtain ⟨hOne, hSlow⟩ := hStage j hj
    exact (outerSoft_small_miss W ha' hOne hSlow hk hWindow).not_gt h.2.2.2.1
  · exact fun _ k hk => outerSoft_carrier_miss W start ha' hk

/-- A first-dyad threshold can be chosen from the registered window schedule
before choosing any of the five installed factors or either class of columns. -/
theorem sharp_outer_fixation
    (c : Constants) (W : Windows) :
    ∀ᶠ first : ℕ in atTop, ∀ {visible : ℕ} {start : ℝ} {s : Schedule}
      {K A₀ Ag : Bool → ℕ → ℕ → Op completedHilbert} {near L : ℕ → Op completedHilbert}
      {T₀ Tg : Bool → ℕ → Op completedHilbert} {F H G : ℕ → Op completedHilbert}
      {C B a : ℝ} {D : PairDyads} {ha : 0 < a} {U₀ Ug Sa Ss R : FactorMap (elementaryBoundary c)},
      FromRows c s visible first (fun j => W.stage (r j)) K A₀ near T₀ C B U₀.map →
      FromRows c s visible first (fun j => W.stage (r j)) K Ag near Tg C B Ug.map →
      Anchor c W start F Sa.map → Slow c W start B H G Ss.map →
      RegisteredSpeciesBlocks.Installed D c s (fun j => W.stage (r j)) ha L B first R.map →
      0 < B →
      (∀ᶠ ℓ : ℝ in atTop, ∀ v, boundedEnergy (base c) (c.mass*ℓ^3) v →
        SquareCap (base c) (Real.sqrt (1/(1+(W.stage (ℓ^5) : ℝ)))) v →
        (outerWord U₀ Ug Sa Ss R).map v = v ∧ (outerWord U₀ Ug Sa Ss R).map.symm v = v) ∧
      (∀ a ≥ (1 : ℝ), ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
        (outerWord U₀ Ug Sa Ss R).map v = v ∧ (outerWord U₀ Ug Sa Ss R).map.symm v = v) := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (outerSquare_late_stage W)
  refine eventually_atTop.mpr ⟨j₀, ?_⟩
  intro first hf visible start s K A₀ Ag near L T₀ Tg F H G C B a D ha U₀ Ug Sa Ss R h₀ hg hSa hSs hR hB
  have hStage j (hj : first ≤ j) := hj₀ j (hf.trans hj)
  exact ⟨sharp_outer_square_fixed_signed h₀ hg hSa hSs hR hB (hStage first le_rfl).1,
    sharp_outer_ultrasoft_fixed h₀ hg hSa hSs hR hB hStage⟩

end QG.Scalar.Dynamics.Radiation
