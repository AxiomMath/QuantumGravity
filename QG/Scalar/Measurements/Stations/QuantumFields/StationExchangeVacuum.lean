import QG.Boson.Vacuum
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeOrbit
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeWeyl
import QG.Scalar.Measurements.Stations.QuantumFields.StationGaussianOrbit
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneCoordinates
import QG.Scalar.Measurements.Stations.QuantumFields.StationSymplecticProjection

/-! Vacuum error of the relative exchange on an almost complex real plane. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Approximation QG.Witness QG.Scalar.Fields
open QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private doubledLetter doubledLetter_vacuum from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeWeyl

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {H R : Hilbert} {hbar : ℝ} (F : Fock H hbar) (J : Split H H R)

private theorem stationFockUnit : ‖F.o‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), vacuum_unit, one_pow]
  rfl

private theorem stationVacWeight {n : ℕ} (a : PhaseSpace n) (x y : ℝ)
    (h : 2 * (x^2 + y^2) = ‖a‖^2) :
    (Real.exp (-(x^2 + y^2) / 2) : ℂ) = (weightG 1 a : ℂ) := by
  rw [weightG, ← h, temp]
  congr 2
  ring

private theorem stationLetterPair (x y : dialScreen) :
    doubledLetter F J x y (J.pair F.o F.o) =
      J.pair (screenWeyl F x F.o) (screenWeyl F y F.o) := by
  rw [doubledLetter, mul_apply_eq_comp, J.second, J.first]
  rfl

/-- Restrict to the two copies of the complex span. The exchanged vacuum
lies in the cyclic orbit there and its paired Gaussian defect is quadratic
in the commutator of the symplectic projection with multiplication by i. -/
theorem stationExchangeVacuum (B : Submodule ℝ dialScreen)
    (P : Submodule ℂ dialScreen) [Module.Finite ℂ P] (hP : ∀ x ∈ B, x ∈ P)
    (W : Unitary R R)
    (hX : ∀ x ∈ B, StationExchanges J W (unitaryOp (screenWeyl F x)))
    (hFix : ∀ T : Op H, (∀ x ∈ B, Commute T (unitaryOp (screenWeyl F x))) →
      StationFixes J W T)
    (p : dialScreen → dialScreen) (hB : ∀ x, p x ∈ B)
    (hp : ∀ x, ∀ y ∈ B, (⟪x - p x,y⟫_ℂ).im = 0) {D : ℝ}
    (hD : ∀ x, ‖p (Complex.I • x) - Complex.I • p x‖ ≤ D * ‖x‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖W (J.pair F.o F.o) - z • J.pair F.o F.o‖ ^ 2 ≤
      4 * ((2 * Module.finrank ℂ P : ℕ) : ℝ) * D ^ 2 := by
  obtain ⟨f,g,-,hOnto,hI,hNorm,hSkew⟩ := stationPlaneCoordinates P
  obtain ⟨A,hA⟩ := stationDoubledPlane F J f g hSkew
  let o := J.pair F.o F.o
  have hv : ‖F.o‖ = 1 := stationFockUnit F
  have ho : ‖o‖ = 1 := by
    rw [show o = J.pair F.o F.o from rfl, pairNorm, hv, one_mul]
  have hChar (a) (v : R.E) : ⟪v,A.W a v⟫_ℂ =
      ⟪v,doubledLetter F J (f a) (g a) v⟫_ℂ :=
    congrArg (fun T : Op R => ⟪v,T v⟫_ℂ) (hA a)
  refine stationGaussianOrbit A o (W o) ho ((W.norm_map _).trans ho) ?_ ?_ (sq_nonneg D) ?_
  · intro a
    exact (hChar a o).trans ((doubledLetter_vacuum F J (f a) (g a)).trans
      (stationVacWeight a ‖f a‖ ‖g a‖ (hNorm a)))
  · have hOrbit := stationExchangeOrbit F J P W
      (fun T hT => hFix T fun x hx => hT x (hP x hx))
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) hOrbit
    rintro _ ⟨⟨u,v⟩, rfl⟩
    obtain ⟨a,ha,hb⟩ := hOnto _ u.property _ v.property
    refine ⟨a, ?_⟩
    refine (DFunLike.congr_fun (hA a) (J.pair F.o F.o)).trans ?_
    exact (stationLetterPair F J (f a) (g a)).trans (congrArg₂
      (fun x y => J.pair (screenWeyl F x F.o) (screenWeyl F y F.o)) ha hb)
  · intro a
    have hPair (b) := stationExchangeCharacteristic F J B W hX hFix p hB hp (f b) (g b)
    change _ ≤ (⟪W o,A.W a (W o)⟫_ℂ).re + (⟪W o,A.W (quarter a) (W o)⟫_ℂ).re
    have h (b) : ⟪W o, A.W b (W o)⟫_ℂ =
        (Real.exp (-(‖stationExchangeEntry p (f b) (g b)‖ ^ 2 +
          ‖stationExchangeEntry p (g b) (f b)‖ ^ 2) / 2) : ℂ) :=
      (hChar b _).trans (hPair b)
    have hb := stationExchangeBound p (fun x y => hp x _ (hB y)) hD (f a) (g a)
    simp only [h a, h (quarter a), (hI a).1, (hI a).2, Complex.ofReal_re]
    simpa only [hNorm a] using hb

/-- The plane budget controls the vacuum tolerance before choosing the
accessible channel. The two local implementers keep their own commutants. -/
theorem stationApproximateExchange (L G : Submodule ℝ dialScreen)
    [Module.Finite ℝ L] [Module.Finite ℝ G]
    (hLG : ∀ u ∈ L, ∀ v ∈ G, (⟪u,v⟫_ℂ).im = 0)
    {d δ : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) (hδ : 0 < δ)
    (hNear : ∀ x ∈ L ⊔ G, ∃ y ∈ L ⊔ G, ‖Complex.I • x - y‖ ≤ d * ‖x‖)
    (hBudget : 1152 * (Module.finrank ℝ ↥(L ⊔ G) : ℝ) * d^2 ≤ δ^2) :
    ∃ (U V : Unitary R R) (z : ℂ), ‖z‖ = 1 ∧
      (∀ T : Op H, (∀ u ∈ L, Commute T (unitaryOp (screenWeyl F u))) → StationFixes J U T) ∧
      (∀ T : Op H, (∀ u ∈ G, Commute T (unitaryOp (screenWeyl F u))) → StationFixes J V T) ∧
      (∀ x ∈ L ⊔ G, StationExchanges J (U.trans V.symm) (unitaryOp (screenWeyl F x))) ∧
      (∀ T : Op H, (∀ x ∈ L ⊔ G, Commute T (unitaryOp (screenWeyl F x))) →
        StationFixes J (U.trans V.symm) T) ∧
      ‖(U.trans V.symm) (J.pair F.o F.o) - z • J.pair F.o F.o‖ ≤ δ := by
  let _ : CompleteSpace dialScreen := areaEnclosureScreenHilbert.complete
  let B := L ⊔ G
  let P := Submodule.span ℂ (B : Set dialScreen)
  let hFin : Module.Finite ℝ B := Submodule.finiteDimensional_sup L G
  have hfg : B.FG := Module.Finite.iff_fg.mp hFin
  have : Module.Finite ℂ P := by
    obtain ⟨s,hs⟩ := hfg
    change Module.Finite ℂ (Submodule.span ℂ (B : Set dialScreen))
    rw [← hs, Submodule.span_span_of_tower]
    exact Module.Finite.span_of_finite ℂ s.finite_toSet
  have hDim : Module.finrank ℂ P ≤ Module.finrank ℝ B :=
    Submodule.finrank_span_le_finrank B hfg
  obtain ⟨hnd,p,hB,-,hp,hD⟩ := @stationSymplecticProjection dialScreen _ _ _ B hFin d hd hd' hNear
  obtain ⟨U,V,hU,hV,hX,hFix⟩ := stationScreenExchange F J L G hLG hnd
  obtain ⟨z,hz,he⟩ := stationExchangeVacuum F J B P (fun _ hx => Submodule.subset_span hx)
    _ hX hFix p hB hp hD
  refine ⟨U,V,z,hz,hU,hV,hX,hFix,(sq_le_sq₀ (norm_nonneg _) hδ.le).mp (he.trans ?_)⟩
  push_cast
  calc
    _ = 1152 * (Module.finrank ℂ P : ℝ) * d ^ 2 := by ring
    _ ≤ 1152 * (Module.finrank ℝ B : ℝ) * d ^ 2 := by gcongr
    _ ≤ _ := hBudget

end QG.Scalar.Measurements.Stations
