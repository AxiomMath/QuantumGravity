import QG.Scalar.Scattering.Delay.RadialDelayMotion
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! Covariance of the actual radial cuts and the weak total entry. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical RadialDelay QG.Spectral

variable {c : Constants} (S : RadialMotion) (x : Realized c)
variable {M : RadialDelay.UpperMesh}

private theorem sum_commute {ι : Type*} (s : Finset ι) (T : ι → Op x.H)
    (hT : ∀ i ∈ s, Function.Commute (T i) (S.act x)) :
    Function.Commute ((∑ i ∈ s, T i : Op x.H) : x.H.E → x.H.E) (S.act x) := by
  intro v
  simp only [sum_apply, S.act_sum]
  exact Finset.sum_congr rfl fun i hi => hT i hi v

theorem cell_commute (M : RadialDelay.UpperMesh) (j : ℕ) :
    Function.Commute (cellProjection x M j) (S.act x) :=
  S.energy_commute (UpperClock.cellEvent_measurable c M j)

theorem Lna_commute (d : Design c M) (n : ℕ) (a : ℤ) :
    Function.Commute (Lna x d n a) (S.act x) := by
  have hP : Function.Commute (Pna x d n a) (S.act x) := S.Pna_commute x d n a
  have hB : Function.Commute (B x d.g n (d.D n)) (S.act x) := S.B_commute x d.g n (d.D n)
  exact (hP.comp_left hB).comp_left hP

theorem LI_commute (d : Design c M) (j : ℕ) :
    Function.Commute (LI x d j) (S.act x) := by
  have hP := S.cell_commute x M j
  have hB := S.sum_commute x (Finset.Icc 5 ⌊(1 + M.edge (j+1))^4⌋₊)
    (fun n => B x d.g n (d.D n)) (fun n _ => S.B_commute x d.g n (d.D n))
  exact (hP.comp_left hB).comp_left hP

theorem cut_commute (b : ℝ) (N : ℕ) :
    Function.Commute (LowerClock.cut x b N) (S.act x) := by
  apply S.sum_commute
  intro n _
  exact (S.number_commute (measurableSet_singleton (n : ℝ))).comp_left
    (S.energy_commute (LowerClock.energySlice_measurable (c := c) b n))

variable {x}

theorem totalEntry_motion
    (hK : ∀ u y, Graph x.K.operator u y → Graph x.K.operator (S.act x u) (S.act x y))
    {T : Op x.H} (hT : Function.Commute T (S.act x)) {u v a b}
    (ha : RadialForms.totalEntry x T u v a)
    (hb : RadialForms.totalEntry x T (S.act x u) (S.act x v) b) : b = S.scalar a := by
  obtain ⟨Ku,Kv,hu,hv,rfl⟩ := ha
  obtain ⟨Ku',Kv',hu',hv',rfl⟩ := hb
  rw [graphUnique hu' (hK _ _ hu), graphUnique hv' (hK _ _ hv),
    hT Ku, hT u, S.inner_act, S.inner_act]
  simp only [map_div₀, map_neg, map_add, map_ofNat]

end QG.Scalar.Scattering.RadialMotion
