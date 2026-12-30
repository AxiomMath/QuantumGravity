import QG.Scalar.Scattering.LateTime.Angles.LatePairRestJet
import QG.Scalar.Scattering.LateTime.Angles.LatePairPrices
import QG.Scalar.Scattering.LateTime.Angles.LateNonpairPrices
import QG.Scalar.Scattering.LateTime.Groups.LateTableJets

/-! The first radial jets on the actual bands of the signed, adjusted
solution. A single majorant pays for all spin entries of a pair row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering.SmoothMixedCollision
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

private theorem late_pair_slot_price :
    ∃ C ≥ (0 : ℝ), ∀ q : Shell 2, total q = (1,0) → ∀ (i j : Spins 2),
      ∃ g : Shell 2 → ℝ, Integrable g (occupationRestMeasure 0) ∧
        (∫ p, g p ∂occupationRestMeasure 0) ≤ C ∧
        ∀ᵐ p ∂occupationRestMeasure 0, 0 ≤ g p ∧
          LateRestJet 0 (Real.exp (logMassOfLogCollision c (Real.log (fixedTotalTimedQuarticCap A))))
            (g p) (lateRestCurve (m:=0) (l:=0) (pairKernel (adjusted A D.adjustment) c true)
              p q i j) := by
  obtain ⟨C,hC,h⟩ := D.late_pair_majorant 0
  obtain ⟨J,hJ,h'⟩ := D.late_pair_majorant 1
  refine ⟨C+2*J,by positivity,?_⟩
  intro q hq i j
  obtain ⟨f,hf,hfC,hf'⟩ := h i j q hq
  obtain ⟨g,hg,hgJ,hg'⟩ := h' i j q hq
  refine ⟨fun p => f p + 2*g p,hf.add (hg.const_mul _),?_,?_⟩
  · rw [integral_add hf (hg.const_mul _),integral_const_mul]
    exact add_le_add hfC (mul_le_mul_of_nonneg_left hgJ (by norm_num))
  filter_upwards [ae_occupationRestMeasure_total 0,hf',hg'] with p hp hp₀ hp₁
  refine ⟨by positivity [hp₀.1,hp₁.1],D.late_pair_rest_jet hp hq i j ?_⟩
  intro x hx
  exact ⟨(hp₀.2 x hx).trans (le_add_of_nonneg_right (by positivity [hp₁.1])),
    (mul_le_mul_of_nonneg_left (hp₁.2 x hx) (by norm_num)).trans (le_add_of_nonneg_left hp₀.1)⟩

private theorem late_rest_spin_le {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)

set_option maxHeartbeats 650000 in
theorem late_pair_row :
    ∃ e > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      LateRestRow (m:=0) (l:=0) (pairKernel (adjusted A D.adjustment) c true) 0 e C := by
  obtain ⟨C,hC,h⟩ := D.late_pair_slot_price
  let e := Real.exp (logMassOfLogCollision c (Real.log (fixedTotalTimedQuarticCap A)))
  let I := Spins 2 × Spins 2
  let K := ∑ _a : I, C
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => hC
  refine ⟨e,Real.exp_pos _,K,hK,hK,?_⟩
  intro q hq _
  choose g hi hb hj using fun a : I => h q hq a.1 a.2
  refine ⟨fun p => ∑ a, g a p,integrable_finsetSum _ (fun a _ => hi a),?_,?_⟩
  · rw [integral_finsetSum _ (fun a _ => hi a)]
    exact Finset.sum_le_sum fun a _ => hb a
  filter_upwards [late_pair_poles hq,ae_all_iff.mpr hj] with p hp hjet
  have hpos (a : I) (_ : a ∈ Finset.univ) : 0 ≤ g a p := (hjet a).1
  have hle := late_rest_spin_le (fun z : I => g z p) fun a => (hjet a).1
  refine ⟨Finset.sum_nonneg hpos,hp,?_⟩
  intro i j
  exact (hjet (i,j)).2.mono le_rfl le_rfl (hle (i,j))

theorem late_rest_prices (d : Data) (m l : ℕ) :
    LateRestPrices (adjusted A D.adjustment) c d m l := by
  by_cases h : 5 ≤ 2+m+(2+l)
  · exact late_nonpair_prices (adjusted A D.adjustment) c d D.ratio_eq D.mark m l h
  obtain rfl : m = 0 := by omega
  obtain rfl : l = 0 := by omega
  exact late_pair_prices (adjusted A D.adjustment) c d D.late_pair_row

/-- On the actual solution the conserving columns need only a
Cartesian approximation to propagate the dated comparison. -/
theorem late_wave_steps {x : Realized c} {p : Packets x} {ϑ : Cutoff} {d : Data} {L : ℕ}
    (h : LateImageSteps p (adjusted A D.adjustment) ϑ d L) :
    LateWaveSteps p (adjusted A D.adjustment) ϑ d L :=
  h.wave D.mark (D.late_rest_prices d)

end QG.Scalar.Scattering.SmoothMixedCollision
