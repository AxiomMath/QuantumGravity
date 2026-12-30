import QG.Scalar.Scattering.PairComparison.PairCompression
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellGraphCore

/-! The upper cell group for the pair and original mark prescription. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition RadialDelay RadialGroup LogMass Spectral QG.Canonical.UpperClock

open private upperCellInput upperCellInputCore upperCellRadialInputCore upperCellBaseValue
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellSandwich
open private upperCellBaseGroup upperCellBaseGroup_derivative upperCellBaseGroup_fixes_operator
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellFlow
open private collisionColumn collisionColumn_graph cellRadial_cell_left generator_cell_graph
  adjoint_commute_of_projection from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private upperCellBasePartial upperCellBasePartial_selfAdjoint upperCellGraphCore_of_closure
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGraphCore

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)

/-- The upper cell group formed from the one-step pair prescription. -/
def pairUpperCellGroup (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) : BoundedInteraction.Group x.H :=
  upperCellBaseGroup (pairOneStepCollisionLift p A hA) F hc T (carrier_star_eq_neg T) j

private theorem pairUpperCellAction_eq (g : GeneratorLaw p A false)
    (hg : ∀ u : collisionCoreSubmodule x,
      Graph x.K.operator (u : x.H.E) (pairLiftCoreOperator p A hA u))
    (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) (u : collisionCoreSubmodule x) :
    upperCellAction g F hc T j u =
      Complex.I • upperCellBaseValue (pairOneStepCollisionLift p A hA) F hc T j u := by
  let D := compress d V F j
  let P := cellProjection x M j
  let J := upperCellInput (d := d) (V := V) F j
  let B := cellRadial (M := M) T j
  let b := upperCellInputCore F hc j u
  let r := upperCellRadialInputCore F hc T j u
  let hD (v : x.H.E) (hv : v ∈ collisionCore x) := compress_collisionCore F hc j hv
  let hBD (v : x.H.E) (hv : v ∈ collisionCore x) := cellRadial_collisionCore (M := M) T j (hD v hv)
  have hPD : P (D u) = J u :=
    DFunLike.congr_fun (compress_cell_commute (d := d) (V := V) F j).symm.eq (u : x.H.E)
  have hBP : B * P = B := by
    change P * T.op * P * P = P * T.op * P
    rw [mul_assoc, cellProjection_idempotent]
  have hK₁ : B (collisionColumn g D hD u) = B (pairLiftCoreOperator p A hA b) := by
    have h := generator_cell_graph (M := M) g j (collisionColumn_graph g D hD u)
    change Graph x.K.operator (P (D u)) (P (collisionColumn g D hD u)) at h
    rw [hPD] at h
    rw [← QG.Spectral.graphUnique h (hg b)]
    exact (DFunLike.congr_fun hBP (collisionColumn g D hD u)).symm
  have hK₂ : collisionColumn g (B * D) hBD u = pairLiftCoreOperator p A hA r := by
    have h := collisionColumn_graph g (B * D) hBD u
    change Graph x.K.operator (B (D u)) _ at h
    have hB : B (D u) = B (J u) := by
      rw [← hPD]
      exact (DFunLike.congr_fun hBP (D u)).symm
    rw [hB] at h
    exact QG.Spectral.graphUnique h (hg r)
  have hKr : P (pairLiftCoreOperator p A hA r) = pairLiftCoreOperator p A hA r := by
    have h := generator_cell_graph (M := M) g j (hg r)
    change Graph x.K.operator (P r) (P (pairLiftCoreOperator p A hA r)) at h
    rw [show P r = r from cellRadial_cell_left T j (J u)] at h
    exact QG.Spectral.graphUnique h (hg r)
  have hJ (v : x.H.E) (hv : P v = v) : J.adjoint v = D.adjoint v := by
    have h : J.adjoint = P * D.adjoint := by
      change star (D * P) = P * star D
      rw [star_mul, (cellProjection_selfAdjoint x M j).star_eq]
    rw [h]
    have hcD := adjoint_commute_of_projection (compress_cell_commute (d := d) (V := V) F j)
      (cellProjection_selfAdjoint x M j)
    exact (DFunLike.congr_fun hcD.symm.eq v).trans (congrArg D.adjoint hv)
  have hI : Complex.I * (Complex.I / 4) = -(1 / 4 : ℂ) := by
    rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
  change (-(1 / 4 : ℂ)) • D.adjoint
    (B (collisionColumn g D hD u) + collisionColumn g (B * D) hBD u) = _
  rw [hK₁, hK₂, ← hJ _ (by rw [map_add, hKr, cellRadial_cell_left T j]),
    upperCellBaseValue, smul_smul, hI]
  rfl

/-- The derivative at zero is the canonical pair cell action on the collision core. -/
theorem pairUpperCellGroup_derivative (g : GeneratorLaw p A false)
    (hg : ∀ u : collisionCoreSubmodule x,
      Graph x.K.operator (u : x.H.E) (pairLiftCoreOperator p A hA u))
    (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => (pairUpperCellGroup p A hA F hc T j).U t u)
      (upperCellAction g F hc T j u) 0 := by
  rw [pairUpperCellAction_eq p A hA g hg F hc T j u]
  exact upperCellBaseGroup_derivative (pairOneStepCollisionLift p A hA) F hc T
    (carrier_star_eq_neg T) j u

/-- The finite-count bounded-energy collision core is a graph core for the pair cell. -/
theorem pairUpperCellGroup_graphCore (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) :
    ∃ S : Spectrum x.H, Stone S (pairUpperCellGroup p A hA F hc T j).U ∧
      IsGraphCore S.operator (collisionCore x) := by
  let L := pairOneStepCollisionLift p A hA
  obtain ⟨S, hS, hP⟩ := (pairUpperCellGroup p A hA F hc T j).exists_spectrum_eq_closure
    (upperCellBasePartial L F hc T j) (upperCellBasePartial_selfAdjoint L F hc T j)
    (upperCellBaseGroup_derivative L F hc T (carrier_star_eq_neg T) j)
  exact ⟨S, hS, hP ▸ upperCellGraphCore_of_closure L F hc T j⟩

theorem pairUpperCellGroup_fixes_complement (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) (s : ℝ) (v : x.H.E) :
    (pairUpperCellGroup p A hA F hc T j).U s ((1 - cellProjection x M j) v) =
      (1 - cellProjection x M j) v := by
  apply upperCellBaseGroup_fixes_operator (pairOneStepCollisionLift p A hA) F hc T
    (carrier_star_eq_neg T) j _ s v
  rw [upperCellInput, mul_assoc, mul_sub, mul_one, cellProjection_idempotent, sub_self, mul_zero]

theorem pairUpperCellGroup_fixes_protected (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ)
    (hid : protectedSpace V F j * protectedSpace V F j = protectedSpace V F j)
    (s : ℝ) (v : x.H.E) :
    (pairUpperCellGroup p A hA F hc T j).U s (protectedSpace V F j v) = protectedSpace V F j v := by
  apply upperCellBaseGroup_fixes_operator (pairOneStepCollisionLift p A hA) F hc T
    (carrier_star_eq_neg T) j _ s v
  have hz : (1 - protectedSpace V F j) * protectedSpace V F j = 0 := by
    rw [sub_mul, one_mul, hid, sub_self]
  rw [upperCellInput, mul_assoc, protectedSpace_cell_left, compress, mul_assoc, hz, mul_zero]

theorem pairUpperCellGroup_commutes_cell (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) (s : ℝ) (v : x.H.E) :
    cellProjection x M j ((pairUpperCellGroup p A hA F hc T j).U s v) =
      (pairUpperCellGroup p A hA F hc T j).U s (cellProjection x M j v) := by
  let P := cellProjection x M j
  let R : Op x.H := 1 - P
  let G := pairUpperCellGroup p A hA F hc T j
  have hfix (t : ℝ) : unitaryOp (G.U t) * R = R :=
    ContinuousLinearMap.ext fun w => pairUpperCellGroup_fixes_complement p A hA F hc T j t w
  have hs : (G.U (-s)).symm = G.U s := by
    ext w
    apply (G.U (-s)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, G.neg_apply]
  have hR : star R = R := by
    rw [show R = 1 - P from rfl, star_sub, star_one, (cellProjection_selfAdjoint x M j).star_eq]
  have hr := congrArg star (hfix (-s))
  rw [star_mul, hR,
    show star (unitaryOp (G.U (-s))) = unitaryOp (G.U (-s)).symm from (G.U (-s)).adjoint_eq_symm,
    hs] at hr
  have he : Commute R (unitaryOp (G.U s)) := hr.trans (hfix s).symm
  have hp : Commute P (unitaryOp (G.U s)) := by
    simpa only [R, sub_sub_cancel] using (Commute.one_left (unitaryOp (G.U s))).sub_left he
  exact DFunLike.congr_fun hp.eq v

end QG.Scalar.Scattering
