import QG.Scalar.Laboratory.Communication.Offers.HeadZero
import QG.Scalar.Laboratory.Communication.Apertures.CompactStockCap
import QG.Scalar.Laboratory.Communication.Offers.BankProfiles

/-! A single sharp stock selected after the clock modes and the profile family. -/

noncomputable section

open AddCircle MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary)
open SignedBank

set_option autoImplicit false

local instance headStockPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m r : ℕ} {F : Canonical.Spares.Frame O m}

omit [Fintype ι] in
/-- After the clock modes and their ladders are fixed, choose one sharp
energy cap and one bank for both the full reset lists and the compact
family of actual position-independent circle profiles. -/
theorem exists_sharp_stock_for_profiles
    (M : InstalledDialModes F r) (T : Columns x.H (Clock r → ℕ))
    (a : Shear c) (X : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary X b)
    (hL : ∀ i : Clock r, let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i)
    {R δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hRadius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R)
    {J : Type*} [Finite J] (u : J → ℕ → x.H.E) (hu : ∀ i, HasSum (fun j => ‖u i j‖ ^ 2) 1)
    (hZero : ∀ i j, u i j ∈ range (T.V 0))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (profiles : Z → C(AddCircle (16 : ℝ), x.H.E)) (hProfiles : Continuous profiles)
    (hDated : ∀ z p, profiles z p ∈ range (T.V 0)) :
    ∃ (B : DialBank x r) (D : ℝ), 0 ≤ D ∧ SharpStock M T D R B ∧
      (∀ i, (∑' j, ENNReal.ofReal (‖u i j - B.Q (u i j)‖ ^ 2)) ≤ ENNReal.ofReal (δ ^ 2)) ∧
      (∀ z p, ‖profiles z p - B.Q (profiles z p)‖ ≤ η) ∧
      ∀ z, let f := ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ (profiles z)
        ‖f - B.Q.compLp f‖ ≤ η := by
  obtain ⟨P⟩ := M.packetCore_of_ladders a X b hx T hL
  let E (z : Z × AddCircle (16 : ℝ)) := profiles z.1 z.2
  have hE : Continuous E := (hProfiles.comp continuous_fst).eval continuous_snd
  have hKZero : range E ⊆ range (T.V 0) := by
    rintro v ⟨⟨z, p⟩, rfl⟩
    exact hDated z p
  have hδ' : 0 < δ / 2 := half_pos hδ
  have hη' : 0 < η / 2 := half_pos hη
  obtain ⟨d, hd, hBudgets⟩ := CompactStockCap.exists_cutoff_for_budgets P u hu hZero
    (isCompact_range hE) hKZero hδ' (half_lt_self hδ) hη' (half_lt_self hη)
  obtain ⟨hPrep, hCut⟩ := hBudgets d le_rfl
  have hCut' (z : Z) (p : AddCircle (16 : ℝ)) :
      ‖profiles z p - zeroClockCapProjection T d (profiles z p)‖ ^ 2 +
        (η / 2) ^ 2 ≤ η ^ 2 :=
    hCut (E (z, p)) (mem_range_self (z, p))
  obtain ⟨B, hStock, hProj, hDated', hHaar⟩ := exists_stock_with_projection_budget M a X b hx hL
    hd (show d < d + 1 by linarith) hδ' hη' hη.le hRadius u hu hPrep profiles hProfiles hCut'
  exact ⟨B, d + 1, by linarith, hStock, hProj, hDated', hHaar⟩

end QG.Scalar.Measurements.Laboratory
