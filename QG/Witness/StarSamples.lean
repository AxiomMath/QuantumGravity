import QG.Witness.PatternRecovery

/-! Put a scalar product of two arbitrary mixed products on the
vacuum. Keep each intermediate graph, reverse the order on the left
and conjugate complex times in the closed right half-plane. -/

noncomputable section
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Witness
open ScalarModel Recognition Cutoffs

variable {n m : ℕ} {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar}
  {X : Values H}

def reverseDate (z : Date) : Date := ⟨conj z.val,z.property⟩

theorem reverseFlight (D : Dynamics H hbar) (z : Date) (t : ℝ) :
    (flight D z t).adjoint = flight D (reverseDate z) (-t) := by
  rw [flight, flight, boundedAdj _ (flightBorel z hbar t)]
  congr 1
  funext e
  simp [flightFactor,reverseDate,← Complex.exp_conj,neg_div]

/-- The first list of slots is copied twice, so the same input slot
may be used both by a generator and by a displacement. -/
def pairedSample (z : Sample n) (y : Sample m) : Sample (n+n+m) :=
  (Fin.append (Fin.append z.1 (fun i =>
    (-(z.1 i).1,(z.1 i).2.1,reverseDate (z.1 i).2.2))) y.1,
   Fin.append (Fin.append z.2 (-z.2)) y.2)

set_option synthInstance.maxSize 1024 in
theorem pairedContinuous :
    Continuous (fun p : Sample n × Sample m => pairedSample p.1 p.2) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
    cases i using Fin.addCases with
    | left j =>
      cases j using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right, Pi.neg_apply,reverseDate] <;> fun_prop
    | right j => simp only [Fin.append_right]; fun_prop

def opposite (m : ℕ) : Mark n → Mark (n+n+m)
  | .energy => .energy
  | .disp i => .disp (Fin.castAdd m (Fin.natAdd n i))
  | .heat i => .heat (Fin.castAdd m (Fin.natAdd n i))
  | .gen i => .gen (Fin.castAdd m (Fin.castAdd n i))
  | .dir i => .dir (Fin.castAdd m (Fin.castAdd n i))

def secondMark (n : ℕ) : Mark m → Mark (n+n+m)
  | .energy => .energy
  | .disp i => .disp (Fin.natAdd (n+n) i)
  | .heat i => .heat (Fin.natAdd (n+n) i)
  | .gen i => .gen (Fin.natAdd (n+n) i)
  | .dir i => .dir (Fin.natAdd (n+n) i)

theorem secondAction (D : Dynamics H hbar) (z : Sample n) (y : Sample m) (u : Mark m) :
    action D (pairedSample z y) (secondMark n u) = action D y u := by
  cases u <;> simp only [secondMark,action,labelAt,pairedSample,Fin.append_right]

private theorem symmetricStep (S : Spectrum H) {u v x y : H.E}
    (hu : Graph S.operator u v) (hx : Graph S.operator x y) :
    ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ := by
  rw [← hu.choose_spec,← hx.choose_spec]
  exact realSymmetric S measurable_id ⟨u,hu.choose⟩ ⟨x,hx.choose⟩

theorem oppositeStep (h : Runs D X) (z : Sample n) (y : Sample m)
    (b : Mark n) (u : Mixed n) (v : Mixed (n+n+m)) :
    ⟪X n (b :: u) z,X _ v (pairedSample z y)⟫_ℂ =
    ⟪X n u z,X _ (opposite m b :: v) (pairedSample z y)⟫_ℂ := by
  have ha := h.step n b u z
  have hb := h.step _ (opposite m b) v (pairedSample z y)
  cases b with
  | energy => exact symmetricStep D.energy ha hb
  | gen i =>
    simp only [opposite,action,labelAt,pairedSample,Fin.append_left] at hb
    exact symmetricStep (D.field (labelAt z i)) ha hb
  | dir i =>
    simp only [opposite,action,pairedSample,Fin.append_left] at hb
    exact symmetricStep (D.field (z.1 i).2.1) ha hb
  | heat i =>
    simp only [opposite,h.heat,pairedSample,Fin.append_left,Fin.append_right,Pi.neg_apply]
    rw [← reverseFlight,ContinuousLinearMap.adjoint_inner_right]
  | disp i =>
    have hneg : labelAt (pairedSample z y) (Fin.castAdd m (Fin.natAdd n i)) = -labelAt z i := by
      simp only [labelAt,pairedSample,Fin.append_left,Fin.append_right,Pi.neg_apply]
      rw [neg_smul (z.2 i) ((z.1 i).2.1),neg_add]
    rw [opposite,h.disp,h.disp,hneg]
    rw [← (D.S.act (.disp (labelAt z i))).inner_map_map (X n u z)]
    rw [show Letter.disp (-labelAt z i) = -(Letter.disp (labelAt z i)) from rfl, D.S.cancel]

theorem reverseMoves (h : Runs D X) (z : Sample n) (y : Sample m)
    (u : Mixed n) (v : Mixed (n+n+m)) :
    ⟪X n u z,X _ v (pairedSample z y)⟫_ℂ =
    ⟪D.S.vacuum,X _ (u.reverse.map (opposite m) ++ v) (pairedSample z y)⟫_ℂ := by
  induction u generalizing v with
  | nil => rw [h.start]; rfl
  | cons b u ih =>
    rw [oppositeStep h,ih,List.reverse_cons,List.map_append,List.append_assoc]
    rfl

def pairedWord (u : Mixed n) (v : Mixed m) : Mixed (n+n+m) :=
  u.reverse.map (opposite m) ++ v.map (secondMark n)

theorem pairedMoment (h : Runs D X) (u : Mixed n) (v : Mixed m) (z : Sample n) (y : Sample m) :
    ⟪X n u z,X m v y⟫_ℂ =
      ⟪D.S.vacuum,X _ (pairedWord u v) (pairedSample z y)⟫_ℂ := by
  have hx := h.evaluates (v.map (secondMark n)) (pairedSample z y)
  rw [List.map_map, show action D (pairedSample z y) ∘ secondMark n = action D y from
    funext (secondAction D z y)] at hx
  rw [sameEvaluation (H := H) (h.evaluates v y) hx]
  exact reverseMoves h z y u _

end QG.Witness
