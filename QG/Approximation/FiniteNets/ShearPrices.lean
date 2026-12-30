import QG.Approximation.FiniteNets.ActionPrices
import QG.Approximation.FiniteNets.AmplitudeGauge

/-! Derive the weighted prices from the same inverse graph estimates as the common smooth
domain. The constants are fixed before choosing a label. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open QG.Boson.Removal

variable {c : Constants} {H : Hilbert} {S : Sectors H} {A : Spectrum H}

theorem shear_prices (a : Shear c) (b : WhiteBasis) (ha : PowerScale S c.hbar A) (p : ℕ) :
    let G := graphInverse A
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ∃ T U Q : Op H,
      ‖U‖ ≤ K * ‖gauge (p+1) z‖ ∧ ‖Q‖ ≤ K * ‖gauge (p+1) z‖ ∧
      (∀ v, Graph (a.field S b z).operator (G 1 v) (T v)) ∧
      (∀ v, T (G p v) = G p (U v)) ∧
      (∀ v, T (G p v) - G p (T v) = G p (Q (G 1 v))) := by
  obtain ⟨s,hs,hw⟩ := ha.inverse
  obtain ⟨C,hC,D,hD,h⟩ := a.realizes_symbol S hs _ (graphInverse_self ha.nonnegative) hw p
  let M := 8 * ‖Labels.fieldScale c.hbar‖
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨(C+D)*M, by positivity, fun z => ?_⟩
  obtain ⟨T,U,Q,_,hu,hq,hg,ht,hc⟩ := extend_realization c.quantum ha.nonnegative
    (ha.core zero_le_one) (h _ (amplitude_valid c.quantum z) (weighted_amplitude_valid _ c.quantum z)
      (weighted_amplitude_valid _ c.quantum z)) (a.field_graph S b z)
  have he := add_le_add (mul_le_mul_of_nonneg_left (amplitude_gauge c.quantum (p+1) z) hC.le)
    (mul_le_mul_of_nonneg_left ((amplitude_gauge c.quantum 0 z).trans
      (mul_le_mul_of_nonneg_left (gauge_mono (Nat.zero_le (p+1)) z) hm)) hD.le)
  rw [← add_mul, ← mul_assoc] at he
  exact ⟨T,U,Q,hu.trans he,hq.trans he,hg,ht,hc⟩

theorem shear_priced (a : Shear c) (S : Sectors H) (b : WhiteBasis) :
    Priced (a.continuum S b).D := by
  let A := (S.fock c.hbar).energy
  have ha := S.energyScale c.quantum
  have hs := smooth_preserved (D := (a.continuum S b).D) (a.actions S b)
  refine ⟨hs,fun p => ⟨p+1,p+1,fun R _ => ?_⟩⟩
  obtain ⟨K,hK,hz⟩ := shear_prices a b ha p
  let C := max 1 (max K (Real.exp (K*R)))
  have hC : 1 ≤ C := le_max_left ..
  have hc : K ≤ C := (le_max_left ..).trans (le_max_right ..)
  refine ⟨C,hC,fun z hr x hx => ?_,fun z x hx => ?_⟩
  · change H.E at x
    change x ∈ regularSet A at hx
    change grade A p ((a.cutField S b).W z x) ≤ C * grade A (p+1) x
    by_cases hp : p = 0
    · subst p
      rw [grade_zero,LinearIsometryEquiv.norm_map]
      exact (le_grade ha.nonnegative hx 1).trans (le_mul_of_one_le_left (grade_nonneg ..) hC)
    obtain ⟨T,_,Q,_,hq,hg,_,ht⟩ := hz z
    obtain ⟨w,hw,hn⟩ := propagate_inverse ha.nonnegative (a.stone S b z) (a.W_line S b z)
      p (Nat.pos_of_ne_zero hp) T Q hg ht 1 (applied (A.power p) x)
    rw [one_smul,← (graphInverse_iff ha.nonnegative p x _).mp (reg_graph hx _)] at hw
    rw [abs_one,mul_one] at hn
    refine grade_le ⟨w,(graphInverse_iff ha.nonnegative p _ _).mpr hw,hn.trans ?_⟩
    have he := Real.exp_le_exp.mpr (hq.trans (mul_le_mul_of_nonneg_left hr hK))
    exact mul_le_mul (he.trans ((le_max_right ..).trans (le_max_right ..)))
      (grade_mono ha.nonnegative hx (Nat.le_succ p)) (norm_nonneg _) (zero_le_one.trans hC)
  obtain ⟨T,U,_,hu,_,hg,ht,_⟩ := hz z
  have hy := read_graph hs hx z
  change H.E at x
  change x ∈ regularSet A at hx
  let y := readLabel (a.continuum S b).D z x
  change Graph (a.field S b z).operator x y at hy
  change grade A p y ≤ C * ‖gauge (p+1) z‖ * grade A (p+1) x
  let u := applied (A.power (p+1 : ℕ)) x
  have hv : x = graphInverse A (p+1) u := (graphInverse_iff ha.nonnegative (p+1) x _).mp (reg_graph hx _)
  rw [Nat.add_comm,graphInverse_add ha.nonnegative] at hv
  have he := hg (graphInverse A p u)
  erw [← hv,ht] at he
  rw [graphUnique hy he]
  refine grade_le ⟨_,(graphInverse_iff ha.nonnegative p _ _).mpr rfl,(U.le_opNorm _).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    (norm_nonneg _)

theorem free_priced (c : Constants) : Priced (Boson.continuum c).D :=
  shear_priced (lateShear c) completedSectors whiteBasis

end QG.Approximation
