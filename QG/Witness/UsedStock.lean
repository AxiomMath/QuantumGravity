import QG.Witness.StockRequests

/-! A realized operation acts at the stock reached on its branch.
Allow different versions of an instrument on null histories and
retain the first record through every subsequent adaptive step. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def SameOutput (V W : Ensemble H X) : Prop :=
  V.law = W.law ∧ ∀ᵐ z ∂V.law, SameState (V.state z) (W.state z)

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z] {n : ℕ}

theorem SameOutput.follow {V W : Ensemble H X} (h : SameOutput V W) (P : Adaptive H X K Y n) :
    SameOutput (P.run V) (P.run W) := by
  induction P with
  | done => exact h
  | step I _ ih =>
    apply ih
    apply Ensemble.sameOfReadings
    intro D hd T
    rw [advanceRead _ _ hd,advanceRead _ _ hd,← h.1]
    exact integral_congr_ae (h.2.mono fun _ hz => hz _)

variable {c : Constants} {x : Realized c} {V W : Ensemble x.H Y}
    {r : Request x.H} {u : Y → ℕ × (ℕ → ℝ)}
    {I J : Instrument x.H r.port Y r.outcome}

/-- The measurable instrument I implements the assigned operation
at every reached stock, up to one null set of prefix records. -/
def Used (x : Realized c) (V : Ensemble x.H Y) (r : Request x.H)
    (u : Y → ℕ × (ℕ → ℝ)) (I : Instrument x.H r.port Y r.outcome) : Prop :=
  ∀ᵐ y ∂V.law, ∃ M, x.Q.operation {r with history := u y,stock := V.state y} = some M ∧
    ∀ D, MeasurableSet D → ∀ T, (I.event y D).pull T = (M.event (u y) D).pull T

theorem Used.agrees (h : Used x V r u I) :
    ∀ᵐ y ∂V.law, Installed x {r with history := u y,stock := V.state y} ∧
      ∀ D, MeasurableSet D → ∀ T, (I.event y D).pull T = (r.proposed.event (u y) D).pull T := by
  filter_upwards [h] with y hy
  obtain ⟨M,hm,he⟩ := hy
  have hk := hm
  rw [x.Q.implements] at hk
  split at hk
  · cases Option.some.inj hk
    exact ⟨hm,he⟩
  contradiction

theorem usedIff (hu : Measurable u) :
    Used x V r u (controlled r.proposed u hu) ↔ Admitted x V r u :=
  ⟨fun h => h.agrees.mono fun _ hy => hy.1,fun h =>
    h.mono fun _ hy => ⟨r.proposed,hy,fun _ _ _ => rfl⟩⟩

theorem Used.next (h : Used x V r u I) (h' : Used x W r u J) (he : SameOutput V W) :
    SameOutput (advance V I) (advance W J) := by
  apply Ensemble.sameOfReadings
  intro D hd T
  rw [advanceRead _ _ hd,advanceRead _ _ hd,← he.1]
  apply integral_congr_ae
  have ha := h'.agrees
  rw [← he.1] at ha
  filter_upwards [h.agrees,ha,he.2] with y hi hj hy
  have hm : MeasurableSet (Prod.mk y ⁻¹' D) := (measurable_const.prodMk measurable_id) hd
  rw [hi.2 _ hm,hj.2 _ hm,hy _]

theorem Used.retained (h : Used x V r u I) (Q : Adaptive r.port (Y × r.outcome) H Z n)
    {A : Set Y} {D : Set r.outcome} (ha : MeasurableSet A) (hd : MeasurableSet D) :
    ((Q.run (advance V I)).law.map Q.prior).real (A ×ˢ D) =
      (∫ y in A, (V.state y).read ((r.proposed.event (u y) D).pull 1) ∂V.law).re := by
  rw [Q.marginal,← Complex.ofReal_re ((advance V I).law.real _),← Ensemble.readUnit,
    advanceRectangle _ I ha hd]
  exact congrArg Complex.re (integral_congr_ae
    ((ae_restrict_of_ae h.agrees).mono fun y hy => congrArg (V.state y).read (hy.2 D hd _)))

theorem Used.replace (h : Used x V r u I) (hs : StockStable x) (he : SameOutput V W)
    (hu : Measurable u) (Q : Adaptive r.port (Y × r.outcome) H Z n) :
    Used x W r u (controlled r.proposed u hu) ∧
    SameOutput (Q.run (advance V I)) (Q.run (advance W (controlled r.proposed u hu))) := by
  have hm : Admitted x V r u := h.agrees.mono fun _ hy => hy.1
  have hn := (usedIff hu).mpr ((hs.admitted r u he.1 he.2).mp hm)
  exact ⟨hn,(h.next hn he).follow Q⟩

end QG.Witness
