import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareFlow

/-! Signed comparison and square leakage on a single column. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants}

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

/-- The first unitary is the unmasked one. Only its output needs to be
cut before passing to the next pair. -/
def BroadSquarePrice (c : Constants) (R ε : ℝ) (U V : Auto) (v : completedHilbert.E) : Prop :=
  ‖U v - V v‖ ≤ ε*‖v‖ ∧
    ‖U v - ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P
      (Iic R) (U v)‖ ≤ ε*‖v‖

variable {U V U' V' : Auto} {v : completedHilbert.E} {R S ε δ : ℝ}

theorem BroadSquarePrice.mono (h : BroadSquarePrice c R ε U V v) (he : ε ≤ δ) :
    BroadSquarePrice c R δ U V v :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem BroadSquarePrice.trans (h : BroadSquarePrice c R ε U V v) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (h' : BroadSquarePrice c S δ U' V' ((Sq).P (Iic R) (U v))) :
    BroadSquarePrice c S (3*ε+δ) (U.trans U') (V.trans V') v := by
  let w := (Sq).P (Iic R) (U v)
  have hw : ‖w‖ ≤ ‖v‖ :=
    ((fromSpectral (Sq)).contract measurableSet_Iic (U v)).trans_eq (U.norm_map v)
  have hFirst : ‖U' (U v) - U' w‖ ≤ ε*‖v‖ := by
    rw [← map_sub, U'.norm_map]
    exact h.2
  have hLast : ‖V' w - V' (V v)‖ ≤ ε*‖v‖ + ε*‖v‖ := by
    rw [← map_sub, V'.norm_map]
    exact (norm_sub_le_norm_sub_add_norm_sub w (U v) _).trans
      (add_le_add ((norm_sub_rev _ _).trans_le h.2) h.1)
  have hCost := mul_le_mul_of_nonneg_left hw hd
  have hε := mul_nonneg he (norm_nonneg v)
  constructor
  · change ‖U' (U v) - V' (V v)‖ ≤ _
    exact (norm_sub_le_norm_sub_add_norm_sub _ (U' w) _).trans
      ((add_le_add hFirst ((norm_sub_le_norm_sub_add_norm_sub _ (V' w) _).trans
        (add_le_add (h'.1.trans hCost) hLast))).trans_eq (by ring))
  · let P := (Sq).P (Iic S)ᶜ
    have hP : ‖P (U' (U v)) - P (U' w)‖ ≤ ε*‖v‖ := by
      rw [← map_sub]
      exact ((fromSpectral (Sq)).contract measurableSet_Iic.compl _).trans hFirst
    have hW : ‖P (U' w)‖ ≤ δ*‖v‖ := by
      rw [← shell_impulse_projection_error (Sq) measurableSet_Iic]
      exact h'.2.trans hCost
    change ‖U' (U v) - (Sq).P (Iic S) (U' (U v))‖ ≤ _
    rw [shell_impulse_projection_error (Sq) measurableSet_Iic]
    exact (norm_le_norm_sub_add _ (P (U' w))).trans
      ((add_le_add hP hW).trans (by linarith only [hε]))

theorem broad_square_energy_commute {A : Set ℝ} (hA : MeasurableSet A) (R : ℝ) :
    Commute ((Sq).P (Iic R)) ((base c).F.energy.P A) := by
  rw [(base c).F.totalEnergy A hA]
  exact shell_commute completedSectors (relativeEntry_countSquareEnergy c.hbar)
    (ShellObservable.charge c.hbar) measurableSet_Iic (measurable_fst hA)

/-- Only the physical energy interval enlarges at a partition. -/
def BroadSquareBand (c : Constants) (a b r R ε : ℝ) (U V : Auto) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  ∀ v : completedHilbert.E, E.P (Icc a b) v = v →
    ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Iic r) v = v →
    E.P (Icc (a/2) (2*b)) (U v) = U v ∧ BroadSquarePrice c R ε U V v

theorem BroadSquareBand.next {a b r : ℝ}
    (h : BroadSquareBand c a b r R ε U V)
    (h' : BroadSquareBand c (a/2) (2*b) R S δ U' V')
    (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hv : (base c).F.energy.P (Icc a b) v = v)
    (hs : (Sq).P (Iic r) v = v) :
    BroadSquarePrice c S (3*ε+δ) (U.trans U') (V.trans V') v := by
  obtain ⟨hU,hPrice⟩ := h v hv hs
  apply hPrice.trans he hd
  let w := (Sq).P (Iic R) (U v)
  have hw : (base c).F.energy.P (Icc (a/2) (2*b)) w = w :=
    (DFunLike.congr_fun (broad_square_energy_commute measurableSet_Icc R).eq.symm (U v)).trans
      (congrArg ((Sq).P (Iic R)) hU)
  exact (h' w hw (outer_projection_of_subset (Sq) measurableSet_Iic
    measurableSet_Iic Subset.rfl (U v))).2

/-- A single pair of physical rows on every measurable subinterval
at a given energy d. The next square cutoff is twice the incident one. -/
def BroadIntervalPrice (c : Constants) (s : Schedule) (visible first : ℕ)
    (stage : ℕ → ℕ) (K : ℕ → ℕ → Op completedHilbert) (near T T' : ℕ → Op completedHilbert)
    (C d q ε : ℝ) : Prop :=
  ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Icc (d/4) (4*d) →
  ∀ (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T' C A),
  ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ → ∀ v : completedHilbert.E,
    ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Iic q) v = v →
    BroadSquarePrice c (2*q) ε (D.flow t) (F.flow t) v

end QG.Scalar.Dynamics.Radiation
