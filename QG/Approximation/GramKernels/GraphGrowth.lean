import QG.Approximation.FiniteNets.MappedPrices

/-! On a fixed finite plane the moving vector in each energy graph has at most exponential growth in the radius. This estimate precedes Gaussian integration. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open QG.Boson.Removal QG.Witness

variable {c : Constants} {H : Hilbert}

def ExpGrowth {h : ℝ} (D : Dynamics H h) : Prop :=
  ∀ p, ∀ x ∈ regularSet D.energy, ∃ (l : ℕ) (K R : ℝ), 0 ≤ K ∧ 0 ≤ R ∧
    ∀ z, grade D.energy p (pushLabel D z x) ≤ Real.exp (K * ‖gauge l z‖) * R

theorem shear_growth (a : Shear c) (S : Sectors H) (b : WhiteBasis) :
    ExpGrowth (a.continuum S b).D := by
  intro p x hx
  let A := (S.fock c.hbar).energy
  change H.E at x
  change x ∈ regularSet A at hx
  have ha := S.energyScale c.quantum
  obtain ⟨K,hK,hz⟩ := shear_prices a b ha p
  refine ⟨p+1,K,grade A p x,hK,grade_nonneg ..,fun z => ?_⟩
  change grade A p ((a.cutField S b).W z x) ≤ _
  by_cases hp : p = 0
  · subst p
    rw [grade_zero,grade_zero,LinearIsometryEquiv.norm_map]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  obtain ⟨T,_,Q,_,hq,hg,_,ht⟩ := hz z
  obtain ⟨w,hw,hn⟩ := propagate_inverse ha.nonnegative (a.stone S b z) (a.W_line S b z)
    p (Nat.pos_of_ne_zero hp) T Q hg ht 1 (applied (A.power p) x)
  rw [one_smul,← (graphInverse_iff ha.nonnegative p x _).mp (reg_graph hx _)] at hw
  rw [abs_one,mul_one] at hn
  exact grade_le ⟨w,(graphInverse_iff ha.nonnegative p _ _).mpr hw,
    hn.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hq) (norm_nonneg _))⟩

theorem free_growth (c : Constants) : ExpGrowth (Boson.continuum c).D :=
  shear_growth (lateShear c) completedSectors whiteBasis

theorem growth_trans {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m) (hg : ExpGrowth b.continuum.D)
    (hs : Preserved (current b.continuum.D) (regularSet b.continuum.D.energy)) :
    ExpGrowth h.dynamics := by
  intro p x hx
  obtain ⟨q,M,hM,hm⟩ := grade_forward h p
  have hy := regular_inverse h hx
  obtain ⟨l,K,R,hK,hR,hb⟩ := hg q _ hy
  refine ⟨l,K,M*R,hK,mul_nonneg hM.le hR,fun z => ?_⟩
  rw [push_trans]
  have hu : now (current b.continuum.D) (.move z) (m.field.symm x) ∈
      regularSet b.boundary.fock.energy := hs.act hy [.move z]
  erw [now_move] at hu
  rw [mul_left_comm]
  exact (hm _ hu).trans (mul_le_mul_of_nonneg_left (hb z) hM.le)

theorem prescribed_growth {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m) : ExpGrowth h.dynamics :=
  growth_trans h (free_growth c) (free_priced c).stable

end QG.Approximation
