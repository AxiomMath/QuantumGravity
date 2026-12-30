import QG.Scalar.Laboratory.Paths.PathExportMeter
import QG.Scalar.Laboratory.Paths.PathExportCharge
import QG.Scalar.Laboratory.Paths.PathExportReached

/-! The two physical extractions and the unnormalized charge of every flag. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Witness
open ScalarModel.Paths hiding reading readingCost
open QG.Canonical.Paths (reading readingCost)
open private splitLeft_mul from QG.Scalar.Laboratory.Resets.PathResetReads

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  {w : Field x} {R : Reset l r c}

/-- Both meters act on the same cut column. The contraction bound of the
first extraction keeps the second inverse shift proportional to the
incoming Hilbert norm, even for an erasure of small probability. -/
theorem pathExport_two_legs_half (w : Field x) (R : Reset l r c) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hs : x.F = S.fock c.hbar) :
    ∃ D ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ a b, fractions a → fractions b →
      ∀ (j : Outcome) {v y : x.H.E},
      Graph (x.F.energy.power (1/2)) (x.J.symm v) y →
      x.F.energy.graphBound (1/2) (x.J.symm (exportOp w R L a b j v))
        (D * (‖y‖ + Real.sqrt L * ‖v‖)) := by
  obtain ⟨K, hK, hleg⟩ := pathExport_extract_half w R S A e hc hs
  refine ⟨K * (K + 1), by positivity, ?_⟩
  intro L hL a b ha hb j v y hy
  obtain ⟨hn, z, hz, hzn⟩ := hleg hL _ (ha true) _ (hb true) true j.2 hy
  obtain ⟨_, p, hp, hpn⟩ := hleg hL _ (ha false) _ (hb false) false j.1 hz
  refine ⟨p, hp, hpn.trans ?_⟩
  rw [mul_assoc K, add_mul K, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hzn
    ((mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_left (norm_nonneg _)))) hK

private theorem export_reached_read (s : Canonical.Paths.Stored w R L)
    {stock : State x.H} (reduced : Reduced s.J.left.pull s.blank stock)
    (h : Path → Test) (t : ℝ) (a b : Bool → ℝ) (i : Path) (j : Outcome) (Q : Op x.H) :
    let T := reading s h t a b i j
    let M := exportOp w R L a b j
    let U := (load w l r L h i).trans (x.wait t)
    s.blank.read (T.adjoint * s.J.left.pull Q * T) =
      (inFrame U stock).read (M.adjoint * Q * M) := by
  intro T M U
  have he : T = s.J.left.pull (M * unitaryOp U) := by
    change s.J.left.pull (M * unitaryOp (x.wait t) * unitaryOp (load w l r L h i)) = _
    rw [mul_assoc]
    rfl
  rw [he, ← Witness.pullAdjoint s.J.left.toOperation, ← splitLeft_mul, ← splitLeft_mul,
    ← reduced, pushed U stock, pullOp, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  simp only [mul_assoc]

/-- On the genuine reached state, the ordinary cut mean before export
pays the capped true energy of each unnormalized outcome on the joint
blank. This includes both local refusals and their intersection. -/
theorem pathExport_flag_charge (w : Field x) (R : Reset l r c) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hs : x.F = S.fock c.hbar) {C₀ B : ℝ} (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v)) :
    ∃ P ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (s : Canonical.Paths.Stored w R L)
      (stock : State x.H), Reduced s.J.left.pull s.blank stock →
      ∀ (h : Path → Test) (t : ℝ) (i : Path),
      (inFrame x.J.symm (inFrame ((load w l r L h i).trans (x.wait t)) stock)).mean
        x.F.energy ≤ ENNReal.ofReal (B * L) →
      ∀ a b, fractions a → fractions b → ∀ (j : Outcome) (k : ℝ), 0 < k →
        let T := reading s h t a b i j
        (s.blank.read (T.adjoint * s.J.left.pull (PathPeak.energyCap x k) * T)).re ≤ P * L := by
  obtain ⟨D, hD, hgraph⟩ := pathExport_two_legs_half w R S A e hc hs
  obtain ⟨P, hP, hcharge⟩ := pathExport_charge_of_half S hs hC₀ hB hD form
  refine ⟨P, hP, ?_⟩
  intro L hL s stock reduced h t i hcut a b ha hb j k hk
  dsimp only
  rw [export_reached_read s reduced h t a b i j]
  exact hcharge hL _ _ hcut (hgraph hL a b ha hb j) k hk

/-- A common cut-energy budget after the actual signed wait suffices
for the complete reading price, with all nine flags and coherent inputs. -/
theorem pathExport_readingCost (w : Field x) (R : Reset l r c) (S : Sectors x.H)
    (A : Shear c) (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e)
    (hs : x.F = S.fock c.hbar) {C₀ B : ℝ} (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v)) :
    ∃ P ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (s : Canonical.Paths.Stored w R L)
      (stock : State x.H), Reduced s.J.left.pull s.blank stock →
      ∀ (h : Path → Test) (t : ℝ), (∀ i : Path,
      (inFrame x.J.symm (inFrame ((load w l r L h i).trans (x.wait t)) stock)).mean
        x.F.energy ≤ ENNReal.ofReal (B * L)) →
      readingCost s h t P := by
  obtain ⟨P, hP, charge⟩ := pathExport_flag_charge w R S A e hc hs hC₀ hB form
  refine ⟨4 * (9 * P), by positivity, ?_⟩
  intro L hL s stock reduced h t hcut
  apply PathPeak.readingCost_of_path_charges (by positivity) (zero_le_one.trans hL)
  intro a b ha hb i k hk
  calc
    _ ≤ ∑ _j : Outcome, P * L :=
      Finset.sum_le_sum fun j _ => charge hL s stock reduced h t i (hcut i) a b ha hb j k hk
    _ = 9 * P * L := by
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card Outcome = 9 by decide,
        nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

end QG.Scalar.Laboratory
