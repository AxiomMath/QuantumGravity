import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenCoherent
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenContact
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenPair
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator

/-! Spectator factorization for the upward energy-clipped shell window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (bandLift)
open Scattering.RadialRegistration (base)
open private exact_count_inner_zero from QG.Scalar.Fields.Newton.Profiles.NewtonHiddenContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The upward window factors on exact spectator counts whenever its
physical cubes lie in the active band and both pairs pass the energy cut. -/
theorem newton_hidden_window {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (U : Op completedHilbert)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I
      completedSectors cap F D u v)
    {V : Set Space3} (hV : MeasurableSet V)
    (hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s)} ⊆ V) :
    NewtonHiddenPair c hV D U := by
  unfold NewtonHiddenPair
  dsimp only
  intro u v w z hu hv hw hz k l hk hl hEv hEz hEuv hEwz
  let x := join hV hu hv
  let y := join hV hw hz
  let a : ℂ := ⟪u, w⟫_ℂ
  let Q : Op completedHilbert := (completedSectors.fock c.hbar).energy.P (Iic D)
  have hQv : Q v = v := hEv
  have hQz : Q z = z := hEz
  have hQx : Q x = x := hEuv
  have hQy : Q y = y := hEwz
  let raw (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m : ℕ) (p q : completedHilbert.E) :=
    wickVertexDyadic_shellContact C c R ρ s ℓ t completedSectors cap F n m p q
  have hContact (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) (m : ℕ) :
      raw t n m x y = if k = l ∧ l ≤ m then a * raw t n (m-l) v z else 0 := by
    let d (j : Fin 3) := (t.1 j).val.1
    let i (j : Fin 3) := (t.1 j).val.2
    let labels := wickVertexCubeCoefficientLabels d i t.2.1 n
    have hCube (j : Fin 3) :
        wickVertexHalfOpenCube ((2 : ℝ)^(labels j).ring * (1 / (N : ℝ)))
          (labels j).cell.val ⊆ V := by
      obtain ⟨p, hp, hp'⟩ := hI (t.1 j).val (t.1 j).property
      exact (wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ)
        hs (d j) (i j) hp hp').trans hAnn
    have hModes (j : Fin 3) : ∀ᵐ p ∂volume, p ∉ V → C.mode (labels j) p = 0 :=
      ae_of_all _ fun p hp => wickVertexCubeMode_zero_off C (labels j) (fun hm => hp (hCube j hm))
    let e := wickVertexCubeModes C labels
    have he (j : Fin (wickVertexCubeDimension labels)) : Amplitude (e j) := C.amplitude _
    have hSupport (j : Fin (wickVertexCubeDimension labels)) : ∀ᵐ p ∂volume, p ∉ V → e j p = 0 := by
      obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective labels j
      simpa only [e, wickVertexCubeModes_slot] using hModes j
    obtain ⟨K, hK⟩ := newton_hidden_middle_bandLift c e he (wickVertexCubeModes_pair C labels)
      hV hSupport cap (wickVertexCubeSlot labels 1) F
    have hMiddle :
        relativeEntry_countMiddle (wickVertexCubeColumns C labels completedSectors)
          cap (wickVertexCubeSlot labels 1) F = bandLift c hV K := hK
    have h := newton_hidden_contact hV K C labels cap F hMiddle (hModes 0) (hModes 2)
      hu hv hw hz hk hl c.quantum.ne' m
    let p := (Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ t n
    change p * wickVertexCubeTranslatedForm C labels completedSectors c.hbar m cap F x y =
      if k = l ∧ l ≤ m then
        a * (p * wickVertexCubeTranslatedForm C labels completedSectors c.hbar (m-l) cap F v z)
      else 0
    rw [show wickVertexCubeTranslatedForm C labels completedSectors c.hbar m cap F x y =
      _ from h]
    split_ifs
    · exact mul_left_comm _ _ _
    · exact mul_zero _
  have hRow (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) :
      (∑' m, raw t n m x y) = a * ∑' m, raw t n m v z := by
    by_cases he : k = l
    · have hinj : Function.Injective (fun m : ℕ => m + l) := by
        intro i j h
        exact Nat.add_right_cancel h
      have hShift : (∑' m, raw t n (m+l) x y) = ∑' m, raw t n m x y :=
        hinj.tsum_eq (f := fun m => raw t n m x y) (by
          intro m hm
          have hm' : l ≤ m := by
            by_contra h
            exact hm ((hContact t n m).trans (ite_eq_right (fun h' => h h'.2)))
          exact ⟨m-l, Nat.sub_add_cancel hm'⟩)
      rw [← hShift, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [hContact, ite_eq_left ⟨he, Nat.le_add_left _ _⟩, Nat.add_sub_cancel]
    · have ha : a = 0 := exact_count_inner_zero hk hl he
      rw [ha, zero_mul]
      exact (tsum_congr fun m => by rw [hContact, ite_eq_right (fun h => he h.1)]).trans tsum_zero
  have hWindow :
      wickVertexDyadic_windowForm C c R ρ s ℓ I completedSectors cap F D x y =
        a * wickVertexDyadic_windowForm C c R ρ s ℓ I completedSectors cap F D v z := by
    change (∑ t : WickVertexShellIndex I, ∑' n, ∑' m, raw t n m (Q x) (Q y)) =
      a * ∑ t : WickVertexShellIndex I, ∑' n, ∑' m, raw t n m (Q v) (Q z)
    rw [hQx, hQy, hQv, hQz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr (hRow t)
  exact (hU x y).trans (hWindow.trans (congrArg (a * ·) (hU v z).symm))

end QG.Scalar.Fields
