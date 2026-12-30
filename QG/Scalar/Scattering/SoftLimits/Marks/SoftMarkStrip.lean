import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkStep
import QG.Scalar.Scattering.Trees.Expansion.FastTreeClock

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

variable {m : ℕ}

private theorem softMarkStrip_cis_mul (x y : ℝ) : cis x * cis y = cis (x + y) := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem softMarkStrip_total_tail (k : Shell (m+1)) :
    (total k).1 = ‖k 0‖ + (total (Fin.tail k)).1 := by
  simpa only [fastTreeClock_total, Fin.tail] using (Fin.sum_univ_succ fun i : Fin (m+1) => ‖k i‖)

private theorem softMarkStrip_total_cons (p : Space3) (k : Shell m) :
    (total (Fin.cons p k)).1 = ‖p‖ + (total k).1 := by
  simpa only [Fin.cons_zero, Fin.tail_cons] using softMarkStrip_total_tail (Fin.cons p k)

private theorem softMarkStrip_incident_energy (k : Shell (m+2)) :
    (total k).1 = ‖k 0‖ + ‖k 1‖ - ‖k 0 + k 1‖ + (total (fastTreeIncident k)).1 := by
  rw [softMarkStrip_total_tail k, softMarkStrip_total_tail (Fin.tail k),
    fastTreeIncident, softMarkStrip_total_cons]
  change ‖k 0‖ + (‖k 1‖ + (total (Fin.tail (Fin.tail k))).1) =
    ‖k 0‖ + ‖k 1‖ - ‖k 0 + k 1‖ + (‖k 0 + k 1‖ + (total (Fin.tail (Fin.tail k))).1)
  ring

private theorem softMarkStrip_daughter_energy (k : Shell (m+1)) (p : Space3) :
    (total k).1 = ‖k 0‖ - (‖p‖ + ‖k 0 - p‖) + (total (fastTreeDaughters k p)).1 := by
  rw [softMarkStrip_total_tail k, fastTreeDaughters, softMarkStrip_total_cons, softMarkStrip_total_cons]
  ring

/-- Remove the free phase of the current live momenta at the given date. -/
def softMarkStrip (t : ℕ → ℝ) (v : ℕ → Shell m → ℂ) : ℕ → Shell m → ℂ :=
  fun j k => cis (t j * (total k).1) * v j k

theorem softMarkStrip_start (t : ℕ → ℝ) (U : ℕ → Sector m) (i : Spins m) :
    softMarkStrip t (fun j k => labTimedSector (t j) (U j) k i) = (fun j k => U j k i) := by
  funext j k
  rw [softMarkStrip, labTimedSector, ← mul_assoc, softMarkStrip_cis_mul, add_neg_cancel]
  simp [cis]

theorem softMarkStrip_clock (r s : ℕ → ℝ) (v : ℕ → Shell m → ℂ) :
    softMarkStrip s (fun j k => cis (-((s j - r j) * (total k).1)) * v j k) =
      softMarkStrip r v := by
  funext j k
  simp only [softMarkStrip, ← mul_assoc, softMarkStrip_cis_mul]
  congr 2
  ring

theorem softMarkStrip_perm (t : ℕ → ℝ) (σ : Equiv.Perm (Fin m)) (v : ℕ → Shell m → ℂ) :
    softMarkStrip t (softMarkPerm σ v) = softMarkPerm σ (softMarkStrip t v) := by
  funext j k
  simp only [softMarkStrip, softMarkPerm, total_perm]

theorem softMarkStrip_split (c : Constants) (D : RareGapCut) (X : FastTreeVertex) (x y d : Component)
    (t : ℕ → ℝ) (v : ℕ → Shell (m+1) → ℂ) :
    softMarkStrip t (fun j k =>
      X.kernel c (lateShear c).cut D j x y d (k 0, k 1) * v j (fastTreeIncident k)) =
      softMarkSplit c D ⟨X, x, y, d, false, false⟩ t (softMarkStrip t v) := by
  funext j k
  have hPhase : cis (t j * (total k).1) =
      cis (t j * (‖k 0‖ + ‖k 1‖ - ‖k 0 + k 1‖)) *
        cis (t j * (total (fastTreeIncident k)).1) := by
    rw [softMarkStrip_cis_mul, softMarkStrip_incident_energy k, mul_add]
  simp [softMarkStrip, softMarkSplit, SoftMarkArrow.value, FastTreeVertex.kernel, hPhase]
  ring

theorem softMarkStrip_join (c : Constants) (D : RareGapCut) (X : FastTreeVertex) (x y d : Component)
    (t : ℕ → ℝ) (v : ℕ → Shell (m+2) → ℂ) :
    softMarkStrip t (fun j k => ∫ p : Space3,
      conj (X.kernel c (lateShear c).cut D j x y d (p, k 0 - p)) * v j (fastTreeDaughters k p)) =
      softMarkJoin c D ⟨X, x, y, d, true, false⟩ t (softMarkStrip t v) := by
  funext j k
  simp [softMarkStrip, softMarkJoin, SoftMarkArrow.value, FastTreeVertex.kernel]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hPhase : cis (t j * (total k).1) =
      cis (t j * (‖k 0‖ - (‖p‖ + ‖k 0 - p‖))) *
        cis (t j * (total (fastTreeDaughters k p)).1) := by
    rw [softMarkStrip_cis_mul, softMarkStrip_daughter_energy k p, mul_add]
  rw [hPhase]
  ring

theorem softMarkStrip_test (s : ℕ → ℝ) (V : ℕ → Sector m) (v : ℕ → Shell m → ℂ)
    (j : ℕ) (k : Shell m) (i : Spins m) :
    conj (labTimedSector (s j) (V j) k i) * v j k =
      conj (V j k i) * softMarkStrip s v j k := by
  have hCis : conj (cis (-(s j * (total k).1))) = cis (s j * (total k).1) := by
    simp [cis, ← Complex.exp_conj, map_mul]
  simp only [labTimedSector, softMarkStrip, map_mul, hCis]
  ring

end QG.Scalar.Scattering
