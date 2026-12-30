import QG.Scalar.Integration.Shapes.RegisteredShapePartnerAction

/-! The admission and partner changes of coordinates on the original entry seed. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening seed)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : QG.ScalarModel.Null.Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {P : OriginalWalk x H F s}

private theorem seed_expand (G : Entry P) (g : Mat3) (e : PartnerFrame.Signs)
    (v : (Dits P.orient).E) :
    PartnerEntry.seed G.admission P.transport g e v =
      ∑ k : Fin P.orient, ⟪ket k, v⟫_ℂ • seed G g e k := by
  let coordinates := P.frame.enter.toContinuousLinearMap.comp
    (G.admission.rotate g e).symm.toLinearIsometry.toContinuousLinearMap
  let S : (Dits P.orient).E →L[ℂ] P.transport.K.E :=
    ∑ t : Fin (IdleLaw.dimension P.d P.initial), ∑ i : P.partnerFrame.Index,
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin (IdleLaw.dimension P.d P.initial) => ℂ) t).comp
        coordinates).smulRight ((P.partnerFrame.partner P.frame.χ g e i / 2) •
          P.transport.body P.initial t (some i) x.o)
  have hS (u : (Dits P.orient).E) : S u = PartnerEntry.seed G.admission P.transport g e u := by
    simp only [S, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, coordinates, PartnerEntry.seed]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    change (P.frame.enter ((G.admission.rotate g e).symm u) t) •
      ((P.partnerFrame.partner P.frame.χ g e i / 2) •
        P.transport.body P.initial t (some i) x.o) = _
    rw [smul_smul, mul_div_assoc]
  have hv : (∑ k : Fin P.orient, ⟪ket k, v⟫_ℂ • ket k) = v :=
    (EuclideanSpace.basisFun (Fin P.orient) ℂ).sum_repr' v
  calc
    _ = S v := (hS v).symm
    _ = S (∑ k : Fin P.orient, ⟪ket k, v⟫_ℂ • ket k) := congrArg S hv.symm
    _ = _ := by
      rw [map_sum]
      simp_rw [map_smul, hS, seed]

/-- Change the admission basis and transport the partner matrix on the
actual initial vacuum legs of the seed. -/
theorem seed_change (G : Entry P) (T : Op P.transport.K)
    (D : Unitary (Dits P.orient) (Dits P.orient)) {g g' : Mat3}
    {e e' : PartnerFrame.Signs} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
    (hAdmission : ∀ v, (G.admission.rotate g e).symm v =
      (G.admission.rotate g' e').symm (D.symm v))
    (hPartner : ∀ l, P.partnerFrame.partner P.frame.χ g e l =
      ∑ i, M l i * P.partnerFrame.partner P.frame.χ g' e' i)
    (hBody : ∀ (t : Fin (IdleLaw.dimension P.d P.initial)) (i : P.partnerFrame.Index),
      T (P.transport.body P.initial t (some i) x.o) =
        ∑ l, M l i • P.transport.body P.initial t (some l) x.o)
    (j : Fin P.orient) :
    seed G g e j = ∑ k : Fin P.orient, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G g' e' k) := by
  calc
    seed G g e j = T (PartnerEntry.seed G.admission P.transport g' e' (D.symm (ket j))) := by
      simp only [seed, PartnerEntry.seed, hAdmission, map_sum, map_smul, hBody,
        Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hPartner l, Finset.mul_sum, Finset.sum_div, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ring
    _ = _ := by rw [seed_expand G g' e' (D.symm (ket j)), map_sum]; simp only [map_smul]

/-- For scalar reflection the matrix on the partner labels is the diagonal
character of the literal initial vacuum legs. -/
theorem seed_sign (G : Entry P) (T : Op P.transport.K)
    (D : Unitary (Dits P.orient) (Dits P.orient)) {g : Mat3} {e : PartnerFrame.Signs}
    (hAdmission : ∀ v, (G.admission.rotate g e).symm v =
      (G.admission.rotate g (e.1, !e.2)).symm (D.symm v))
    (hBody : ∀ (t : Fin (IdleLaw.dimension P.d P.initial)) (i : P.partnerFrame.Index),
      T (P.transport.body P.initial t (some i) x.o) =
        PartnerFrame.character i.2 (false, true) • P.transport.body P.initial t (some i) x.o)
    (j : Fin P.orient) :
    seed G g e j =
      ∑ k : Fin P.orient, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G g (e.1, !e.2) k) := by
  apply seed_change G T D (M := fun l i =>
    if l = i then PartnerFrame.character i.2 (false, true) else 0) hAdmission _ _ j
  · intro l
    simpa [ite_mul] using partner_sign P g e l
  · intro t i
    simpa [ite_smul] using hBody t i

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}

theorem seed_change (G : Feed p P) (T : Op P.transport.K)
    (D : Unitary (Dits P.orient) (Dits P.orient)) {g g' : Mat3}
    {e e' : PartnerFrame.Signs} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
    (hAdmission : ∀ v, (G.admission.rotate g e).symm v =
      (G.admission.rotate g' e').symm (D.symm v))
    (hPartner : ∀ l, P.partnerFrame.partner P.frame.χ g e l =
      ∑ i, M l i * P.partnerFrame.partner P.frame.χ g' e' i)
    (hBody : ∀ (t : Fin (IdleLaw.dimension P.d P.initial)) (i : P.partnerFrame.Index),
      T (P.transport.body P.initial t (some i) x.o) =
        ∑ l, M l i • P.transport.body P.initial t (some l) x.o)
    (j : Fin P.orient) :
    seed G g e j = ∑ k : Fin P.orient, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G g' e' k) :=
  OriginalWalk.seed_change (OriginalWalk.ofFeed G) T D hAdmission hPartner hBody j

theorem seed_sign (G : Feed p P) (T : Op P.transport.K)
    (D : Unitary (Dits P.orient) (Dits P.orient)) {g : Mat3} {e : PartnerFrame.Signs}
    (hAdmission : ∀ v, (G.admission.rotate g e).symm v =
      (G.admission.rotate g (e.1, !e.2)).symm (D.symm v))
    (hBody : ∀ (t : Fin (IdleLaw.dimension P.d P.initial)) (i : P.partnerFrame.Index),
      T (P.transport.body P.initial t (some i) x.o) =
        PartnerFrame.character i.2 (false, true) • P.transport.body P.initial t (some i) x.o)
    (j : Fin P.orient) :
    seed G g e j =
      ∑ k : Fin P.orient, ⟪ket k, D.symm (ket j)⟫_ℂ • T (seed G g (e.1, !e.2) k) :=
  OriginalWalk.seed_sign (OriginalWalk.ofFeed G) T D hAdmission hBody j

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
