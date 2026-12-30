import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionPatch

/-! Commutation on the finite count compressions, and the two dyadic
partitions of the actual installed colour. -/

noncomputable section

open Filter Set
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private conversion_patch_commute conversion_commute_inverse
  conversionBoundaryCells_laws from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionPatch

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

theorem shell_subtraction_count_evolution_commutes {c : Constants} {x : Realized c}
    {F : ℕ → Op x.H} {U : ℝ → Unitary x.H x.H} (h : CountEvolution x F U) (P : Op x.H)
    (hCount : ∀ n : ℕ, Commute P (x.F.number.P (Iic (n : ℝ))))
    (hRows : ∀ (n : ℕ) (v : x.H.E), finiteCount x n v → P (F n v) = F n (P v))
    (t : ℝ) : Function.Commute P (U t) := by
  obtain ⟨A, _, hComp, hU⟩ := h
  rw [hU]
  intro v
  apply tendsto_nhds_unique ((P.continuous.tendsto _).comp (A.unitaryGroup_tendsto t v))
  apply (A.unitaryGroup_tendsto t (P v)).congr
  intro n
  let Q := x.F.number.P (Iic (n : ℝ))
  have hQ : Commute P Q := hCount n
  have hC : Commute P (A.compression n) := by
    rw [hComp]
    apply ContinuousLinearMap.ext
    intro w
    have hFinite' : finiteCount x n (Q w) := by
      change (Q * Q) w = Q w
      exact DFunLike.congr_fun
        (show Q * Q = Q by
          change _ = x.F.number.P (Iic (n : ℝ))
          rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]) w
    have hq (u : x.H.E) : P (Q u) = Q (P u) := DFunLike.congr_fun hQ.eq u
    change P (Q (F n (Q w))) = Q (F n (Q (P w)))
    rw [hq, hRows n _ hFinite', hq]
  exact DFunLike.congr_fun (((hC.smul_right Complex.I).smul_right t).exp_right).eq v |>.symm

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- An event commuting with the closed slab, full-window and two
intersection actions commutes with the actual two installed colours. -/
theorem shell_subtraction_installed_commutes
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    (P : Op completedHilbert)
    (hE : ∀ I, MeasurableSet I → Function.Commute ((base c).F.energy.P I) P)
    (hInterval : ∀ i {I : Set ℝ}, MeasurableSet I →
      ∀ g : Interval c s visible first stage (K i) near (T i) (2*C) I,
        ∀ t, Function.Commute P (g.flow t)) :
    Function.Commute P V ∧ Function.Commute P V.symm := by
  let E := (base c).F.energy
  let t := -1 / c.hbar
  obtain ⟨hI, hApartI, hCoverI, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hCells, hApartJ, hCoverJ⟩ := conversionBoundaryCells_laws hB
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hColour (i : Bool) (W : Unitary completedHilbert completedHilbert)
      (hW : Installed c s visible first stage (K i) near (T i) (2*C) B W) :
      Function.Commute P W := by
    obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := hW
    let J : ℕ → Unitary completedHilbert completedHilbert
      | 0 => LinearIsometryEquiv.refl ℂ completedHilbert.E
      | j+1 => D.boundary j t
    have hU' : Function.Commute P (U t) :=
      conversion_patch_commute E _ hI hApartI hCoverI (U t) P (fun j => hE _ (hI j))
        (fun j => (D.slab j).flow t) (fun j => hInterval i (hI j) (D.slab j) t)
        (D.slab_apply hB hU hGraph t)
    have hX : Function.Commute P X := by
      refine conversion_patch_commute E _ hCells hApartJ hCoverJ X P
        (fun j => hE _ (hCells j)) J ?_ ?_
      · intro j
        cases j with
        | zero => exact fun _ => rfl
        | succ j =>
          have hF := hInterval i (hJ j) (D.full j) t
          have hL := hInterval i ((hJ j).inter (hI j)) (D.left j) (-t)
          have hR := hInterval i ((hJ j).inter (hI (j+1))) (D.right j) (-t)
          exact (hR.comp_right hL).comp_right hF
      · intro j
        cases j with
        | zero => exact hOff
        | succ j => exact hOn j
    exact hU'.comp_right hX
  obtain ⟨U₀, U₁, rfl, h₀, h₁⟩ := h.ordered
  have hP := (hColour true U₁ h₁).comp_right (hColour false U₀ h₀)
  exact ⟨hP, conversion_commute_inverse _ P hP⟩

end QG.Scalar.Dynamics.Radiation
