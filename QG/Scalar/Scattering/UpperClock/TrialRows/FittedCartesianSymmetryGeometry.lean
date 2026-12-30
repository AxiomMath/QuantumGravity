import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetrySign

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding
open Canonical.CellFrame (atSpatial)
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

abbrev ShellMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (j : ℕ) : Shell j ≃ᵐ Shell j :=
  (vacancyShellIsometry R j).toHomeomorph.toMeasurableEquiv

abbrev spectatorMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (s d : ℕ) : Spectator s d ≃ᵐ Spectator s d :=
  (((ShellMotion R d).prodCongr (MeasurableEquiv.refl (Spins d))).prodCongr
    (ShellMotion R s)).prodCongr (MeasurableEquiv.refl (Spins s))

abbrev carrierMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (s d j : ℕ) :
    Spectator s d × Shell j ≃ᵐ Spectator s d × Shell j :=
  (spectatorMotion R s d).prodCongr (ShellMotion R j)

abbrev outputMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (s d m : ℕ) :
    RowOutput s d m ≃ᵐ RowOutput s d m :=
  ((spectatorMotion R s d).prodCongr R.toMeasurableEquiv).prodCongr (ShellMotion R (m+1))

abbrev incomingMotion (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) : Shell n × Space3 ≃ᵐ Shell n × Space3 :=
  (ShellMotion R n).prodCongr R.toMeasurableEquiv

def PreservesAnnulus (V : Set Space3) (R : Space3 ≃ₗᵢ[ℝ] Space3) : Prop :=
  ∀ k, R k ∈ V ↔ k ∈ V

theorem spectatorMotion_preserving {V : Set Space3} (hV : MeasurableSet V)
    {R : Space3 ≃ₗᵢ[ℝ] Space3} (hInv : PreservesAnnulus V R) (s d : ℕ) :
    MeasurePreserving (spectatorMotion R s d) (spectatorMeasure V s d) (spectatorMeasure V s d) := by
  have h := (vacancyShellIsometry_measurePreserving R d).restrict_preimage
    (trialLegSet_measurable hV.compl d)
  have he : (vacancyShellIsometry R d) ⁻¹' trialLegSet Vᶜ d = trialLegSet Vᶜ d := by
    ext k
    simp only [mem_preimage, trialLegSet, mem_ofPred_eq, vacancyShellIsometry_apply, mem_compl_iff, (show ∀ k, R k ∈ V ↔ k ∈ V from hInv)]
  rw [he] at h
  have h₁ : MeasurePreserving ((ShellMotion R d).prodCongr (MeasurableEquiv.refl (Spins d)))
      (trialAnnularSpectators V d) (trialAnnularSpectators V d) :=
    h.prod (MeasurePreserving.id (count : Measure (Spins d)))
  let μ := (trialAnnularSpectators V d).prod (volume : Measure (Shell s))
  let hμ : SFinite μ := inferInstanceAs
    (SFinite ((trialAnnularSpectators V d).prod (volume : Measure (Shell s))))
  have h₂ : MeasurePreserving
      (((ShellMotion R d).prodCongr (MeasurableEquiv.refl (Spins d))).prodCongr (ShellMotion R s))
      μ μ := h₁.prod (vacancyShellIsometry_measurePreserving R s)
  exact h₂.prod (MeasurePreserving.id (count : Measure (Spins s)))

theorem carrierMotion_preserving {V : Set Space3} (hV : MeasurableSet V)
    {R : Space3 ≃ₗᵢ[ℝ] Space3} (hInv : PreservesAnnulus V R) (s d j : ℕ) :
    MeasurePreserving (carrierMotion R s d j) ((spectatorMeasure V s d).prod volume)
      ((spectatorMeasure V s d).prod volume) :=
  (spectatorMotion_preserving hV hInv s d).prod (vacancyShellIsometry_measurePreserving R j)

theorem outputMotion_preserving (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    {R : Space3 ≃ₗᵢ[ℝ] Space3} (hInv : PreservesAnnulus V R) (s d m : ℕ) :
    MeasurePreserving (outputMotion R s d m) (rowMeasure c V s d m) (rowMeasure c V s d m) :=
  ((spectatorMotion_preserving hV hInv s d).prod (R.measurePreserving.smul_measure _)).prod
    (vacancyShellIsometry_measurePreserving R (m+1))

theorem incomingMotion_preserving (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    MeasurePreserving (incomingMotion R n) (incomingMeasure n) (incomingMeasure n) :=
  (vacancyShellIsometry_measurePreserving R n).prod R.measurePreserving

theorem append_motion {p q : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Shell p) (v : Shell q) :
    Fin.append (ShellMotion R p u) (ShellMotion R q v) = ShellMotion R (p+q) (Fin.append u v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · change Fin.append (ShellMotion R p u) (ShellMotion R q v) (Fin.castAdd q i) =
      R (Fin.append u v (Fin.castAdd q i))
    simp only [Fin.append_left]
    rfl
  · change Fin.append (ShellMotion R p u) (ShellMotion R q v) (Fin.natAdd p i) =
      R (Fin.append u v (Fin.natAdd p i))
    simp only [Fin.append_right]
    rfl

theorem snoc_motion {j : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (q : Shell j) (p : Space3) :
    Fin.snoc (ShellMotion R j q) (R p) = ShellMotion R (j+1) (Fin.snoc q p) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change _ = R ((Fin.snoc q p : Shell (j+1)) (Fin.last j))
    rw [Fin.snoc_last, Fin.snoc_last]
  · change _ = R ((Fin.snoc q p : Shell (j+1)) i.castSucc)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

theorem atSpatial_motion (c : Constants) {j : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Space3) (q : Shell j) :
    atSpatial c (R P) (ShellMotion R j q) = ShellMotion R (j+1) (atSpatial c P q) := by
  simp only [atSpatial_eq_snoc, ← snoc_motion]
  congr 1
  simp only [map_sub, map_smul, _root_.map_sum]
  rfl

theorem rowOut_motion (c : Constants) {s d m : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : RowOutput s d m) :
    rowOut c (outputMotion R s d m y) = carrierMotion R s d (m+2) (rowOut c y) := by
  change (_, atSpatial c (R y.1.2) (ShellMotion R (m+1) y.2)) = (_, ShellMotion R (m+2) _)
  rw [atSpatial_motion]
  rfl

theorem rowIn_motion (c : Constants) {s d m n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (y : RowOutput s d m) (z : Shell n × Space3) :
    rowIn c (outputMotion R s d m y) (incomingMotion R n z) = carrierMotion R s d (n+2) (rowIn c y z) := by
  change (_, atSpatial c (R y.1.2) (Fin.snoc (ShellMotion R n z.1) (R z.2))) =
    (_, ShellMotion R (n+2) _)
  rw [snoc_motion, atSpatial_motion]
  rfl

theorem shellTuple_motion {s d j : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Spectator s d × Shell j) :
    shellTuple (carrierMotion R s d j z) = ShellMotion R (s+j+d) (shellTuple z) := by
  change Fin.append (Fin.append (ShellMotion R s z.1.1.2) (ShellMotion R j z.2))
    (ShellMotion R d z.1.1.1.1) = ShellMotion R (s+j+d) (shellTuple z)
  rw [append_motion, append_motion]
  rfl

theorem carrierMotion_active {V : Set Space3} {R : Space3 ≃ₗᵢ[ℝ] Space3}
    (hInv : PreservesAnnulus V R) {s d j : ℕ} (z : Spectator s d × Shell j) :
    Fin.append (carrierMotion R s d j z).1.1.2 (carrierMotion R s d j z).2 ∈ trialLegSet V (s+j) ↔
      Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+j) := by
  change Fin.append (ShellMotion R s z.1.1.2) (ShellMotion R j z.2) ∈ trialLegSet V (s+j) ↔ _
  rw [append_motion]
  change (∀ i, R (Fin.append z.1.1.2 z.2 i) ∈ V) ↔ _
  simp only [(show ∀ k, R k ∈ V ↔ k ∈ V from hInv), trialLegSet, mem_ofPred_eq]

end FittedCartesianSymmetry
end QG.Scalar.Scattering
