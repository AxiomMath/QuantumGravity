import QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRelativeDomination
import QG.Witness.Apparatus
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! The menu uses entry readings and one mixture restriction on the same physical corners. -/

noncomputable section

open Filter QG.ScalarModel QG.Recognition QG.Canonical.AreaSource
open scoped BigOperators ENNReal Topology

namespace QG.Scalar.Laboratory

private theorem menuWeight_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hpSum : (∑ i, p i) ≤ 1) : ∀ i, 0 ≤ menuWeight p i
  | none => sub_nonneg.mpr hpSum
  | some i => hp i

private theorem menuWeight_sum {m : ℕ} (p : Fin m → ℝ) : ∑ i, menuWeight p i = 1 := by
  rw [Fintype.sum_option]
  simp only [menuWeight, sub_add_cancel]

private theorem state_read_re_nonneg {K : Hilbert} (ρ : State K) {A : Op K} (hA : 0 ≤ A) :
    0 ≤ (ρ.read A).re := by
  refine HasSum.nonneg (fun i => ?_) (Complex.hasSum_re (readSum ρ A))
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right _

variable {K : Hilbert} {M : Algebra K} {m : ℕ} {p : Fin m → ℝ}

/-- A positive-weight letter is dominated by the same restricted mixture on every
corner. The information bound uses the entire split carrier, which can be infinite-dimensional. -/
theorem sameFrame_menuRelative_le (F : Corners K M)
    (entry : Option (Fin m) → State K) (ρ : State K)
    (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A)
    (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hz : ∀ i, Restriction F (entry i) (z i))
    (i : Option (Fin m)) (hi : 0 < menuWeight p i) (n : ℕ) :
    relative (z i n) (r n) ≤ ENNReal.ofReal (Real.log (menuWeight p i)⁻¹) := by
  have hweight := menuWeight_nonneg hp hpSum
  have hi₁ : menuWeight p i ≤ 1 := by
    rw [← menuWeight_sum p]
    exact Finset.single_le_sum (fun j _ => hweight j) (Finset.mem_univ i)
  apply relative_le_log_of_domination _ _ ((one_le_inv₀ hi).2 hi₁)
  intro A hA
  have hread : (r n).read A = ∑ j, (menuWeight p j : ℂ) * (z j n).read A := by
    rw [hr n A, hρ]
    simp only [hz _ n A]
  have hsum : ((r n).read A).re = ∑ j, menuWeight p j * ((z j n).read A).re := by
    rw [hread, Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hle : menuWeight p i * ((z i n).read A).re ≤ ((r n).read A).re := by
    rw [hsum]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (hweight j) (state_read_re_nonneg (z j n) hA))
      (Finset.mem_univ i)
  simpa only [← mul_assoc, inv_mul_cancel₀ hi.ne', one_mul] using
    mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hi.le)

/-- Restrictions of the entire menu can be chosen on one literal frame sequence, with
the uniform domination bound against its one mixture restriction. -/
theorem sameFrame_menuRestrictions (F : Corners K M)
    (entry : Option (Fin m) → State K) (ρ : State K)
    (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A) :
    ∃ (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n)),
      Restriction F ρ r ∧ (∀ i, Restriction F (entry i) (z i)) ∧
      ∀ i, 0 < menuWeight p i → ∀ n,
        relative (z i n) (r n) ≤ ENNReal.ofReal (Real.log (menuWeight p i)⁻¹) := by
  classical
  choose r hr using fun n => QG.Witness.channelState (F.view n).left ρ
  choose z hz using fun (i : Option (Fin m)) n =>
    QG.Witness.channelState (F.view n).left (entry i)
  have hR : Restriction F ρ r := fun n A => (hr n A).symm
  have hZ (i : Option (Fin m)) : Restriction F (entry i) (z i) := fun n A => (hz i n A).symm
  exact ⟨r, z, hR, hZ, sameFrame_menuRelative_le F entry ρ hp hpSum hρ r z hR hZ⟩

private theorem frameEntropy_congr {H : Hilbert} {ρ σ : State H} (h : SameState ρ σ) :
    entropy ρ = entropy σ := by
  have move {a b : State H} (hab : SameState a b) : vonNeumann a ≤ vonNeumann b := by
    unfold vonNeumann
    refine iSup_le fun d => ?_
    exact le_iSup (fun z : {z // Diagonalizes b z} => ∑' i, ENNReal.ofReal (entropyWeight (wt z.val i)))
      ⟨d.val, ⟨fun A => (hab A).symm.trans (d.property.1 A), d.property.2⟩⟩
  exact congrArg ENNReal.toReal (le_antisymm (move h) (move fun A => (h A).symm))

/-- Pass the finite menu identity to the entropy limit on the supplied corners. The
positive-weight relative limits are automatically finite by the same-frame domination bound. -/
theorem sameFrame_menu_of_cost_limits (F : Corners K M)
    (entry : Option (Fin m) → State K) (ρ : State K)
    (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1)
    (hρ : ∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A)
    (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n))
    (hr : Restriction F ρ r) (hz : ∀ i, Restriction F (entry i) (z i))
    (s k : ℝ) (D : ℝ≥0∞) (d a : Option (Fin m) → ℝ≥0∞)
    (hBlank : d none = 0)
    (hEntry : ∀ i, FrameSubtraction F (entry i) (entry none) 0 (d i).toReal (d i))
    (hMix : FrameSubtraction F ρ (entry none) s k D)
    (hK : k = ∑ i, menuWeight p i * (d i).toReal)
    (hLocal : ∀ n, entropy (r n) - entropy (z none n) =
      ∑ i, if 0 < menuWeight p i then menuWeight p i * (relative (z i n) (r n)).toReal else 0)
    (hLim : ∀ i, 0 < menuWeight p i →
      Tendsto (fun n => relative (z i n) (r n)) atTop (𝓝 (a i))) :
    MenuFrames F entry ρ p s k := by
  classical
  have hFin (i : Option (Fin m)) (hi : 0 < menuWeight p i) : a i ≠ ⊤ := by
    have hLe := le_of_tendsto (hLim i hi) (Eventually.of_forall
      (sameFrame_menuRelative_le F entry ρ hp hpSum hρ r z hr hz i hi))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLe
  have hSorig : Tendsto (fun n => entropy (r n) - entropy (z none n)) atTop (𝓝 s) := by
    obtain ⟨r', o', hr', ho', _, hS, _, _, _, _⟩ := hMix
    refine hS.congr fun n => ?_
    have hR := frameEntropy_congr fun A => (hr' n A).trans (hr n A).symm
    have hO := frameEntropy_congr fun A => (ho' n A).trans (hz none n A).symm
    rw [hR, hO]
  have hSsum : Tendsto (fun n => entropy (r n) - entropy (z none n)) atTop
      (𝓝 (∑ i, if 0 < menuWeight p i then menuWeight p i * (a i).toReal else 0)) := by
    simp_rw [hLocal]
    apply tendsto_finsetSum
    intro i _
    by_cases hi : 0 < menuWeight p i
    · simp only [ite_eq_left hi]
      exact (((ENNReal.continuousAt_toReal (hFin i hi)).tendsto).comp
        (hLim i hi)).const_mul _
    · simp only [ite_eq_right hi, tendsto_const_nhds]
  exact ⟨d, hBlank, hEntry, ⟨D, hMix⟩, hK, r, hr, a,
    fun i hi => ⟨lt_top_iff_ne_top.mpr (hFin i hi), z i, hz i, hLim i hi⟩,
    tendsto_nhds_unique hSorig hSsum⟩

end QG.Scalar.Laboratory
