import QG.Scalar.Scattering.Radial.RadialMotionUpperCore
import QG.Scalar.Scattering.Radial.RadialMotionFlow
import QG.Scalar.Scattering.Radial.RadialReserveMotion

/-! The upper flow commutes with the physical motion on the entire Fock
space once the actual generator graph is covariant. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical RadialDelay

variable {c : Constants} {x : Realized c} (S : RadialMotion)

private theorem adjoint_commute {T : Op x.H} (hT : Function.Commute T (S.act x)) :
    Function.Commute T.adjoint (S.act x) := by
  intro v
  apply ext_inner_left ℂ
  intro u
  obtain ⟨u,rfl⟩ := S.act_surjective x u
  rw [T.adjoint_inner_right, hT u, S.inner_act, S.inner_act, T.adjoint_inner_right]

/-- Equivariance of the installed upper insertion, for arbitrary delay
design and frame on the physical reserve. -/
theorem upper_commute
    (hK : ∀ u y, Graph x.K.operator u y → Graph x.K.operator (S.act x u) (S.act x y))
    {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff} (C : CellReserve.Blocks M)
    (hres : 1 ≤ C.Eres) {d : Design c M}
    (U : UpperClock.Data d (physicalReserveData x C ϑ hres)) (t : ℝ) (v : x.H.E) :
    U.insert.run t (S.act x v) = S.act x (U.insert.run t v) := by
  let V := physicalReserveData x C ϑ hres
  let F := U.frame
  have hPa : Function.Commute F.Pa (S.act x) := by
    rw [F.activeRange]
    have hJ := S.op_commute F.injection.equivariant
    exact (hJ.comp_left (S.op_commute F.sourceEquivariant)).comp_left (S.adjoint_commute hJ)
  have hPb := S.op_commute F.pairEquivariant
  have hP (j : ℕ) := S.cell_commute x M j
  have hprotected (j : ℕ) : Function.Commute (UpperClock.protectedSpace V F j) (S.act x) := by
    intro w
    change cellProjection x M j (F.Pa (S.act x w) + F.Pb (S.act x w)) + V.R j (S.act x w) =
      S.act x (cellProjection x M j (F.Pa w + F.Pb w) + V.R j w)
    rw [hPa w, hPb w, ← S.act_add, hP j, S.reserve_commute x C ϑ hres j w, ← S.act_add]
  have hcompress (j : ℕ) : Function.Commute (UpperClock.compress d V F j) (S.act x) := by
    have hL : Function.Commute ((1 : Op x.H) - LI x d j : Op x.H) (S.act x) := by
      intro w
      change S.act x w - LI x d j (S.act x w) = S.act x (w - LI x d j w)
      rw [S.LI_commute x d j w, S.act_sub]
    have hR : Function.Commute ((1 : Op x.H) - UpperClock.protectedSpace V F j : Op x.H) (S.act x) := by
      intro w
      change S.act x w - UpperClock.protectedSpace V F j (S.act x w) =
        S.act x (w - UpperClock.protectedSpace V F j w)
      rw [hprotected j w, S.act_sub]
    exact hL.comp_left hR
  have htotal (j : ℕ) :
      Function.Commute (cellProjection x M j * U.total.op * cellProjection x M j : Op x.H)
        (S.act x) := by
    have hT : Function.Commute U.total.op (S.act x) := S.carrier_commute U.total
    exact ((hP j).comp_left hT).comp_left (hP j)
  refine S.flow_commute U.insert U.compression ?_ t v
  intro _ _ u w a b _ _ _ _ ha hb
  obtain ⟨rows,hsum,ha⟩ := ha
  obtain ⟨rows',hsum',hb⟩ := hb
  have eq : rows' = fun j => S.scalar (rows j) := by
    funext j
    have hbj := hb j
    change RadialForms.totalEntry x (cellProjection x M j * U.total.op * cellProjection x M j)
      (UpperClock.compress d V F j (S.act x u)) (UpperClock.compress d V F j (S.act x w))
      (rows' j) at hbj
    rw [hcompress j u, hcompress j w] at hbj
    exact S.totalEntry_motion hK (htotal j) (ha j) hbj
  rw [eq] at hsum'
  exact hsum'.unique (S.scalar_sum hsum)

end QG.Scalar.Scattering.RadialMotion
