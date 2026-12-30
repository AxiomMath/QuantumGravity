import QG.Scalar.BlackHoles.Microscopic.Partners.ComparisonVacuumVisit
import QG.Scalar.BlackHoles.Microscopic.Partners.TimedVacuumHistory

/-! Finite microscopic vacuum histories in the comparison walk.
Every retained index records one word per visit, including unsuccessful
attempts and the subsequent empty-body visits. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.ComparisonVacuum

open private visitEmpty_adjoint_coord from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private unitaryOp_pow_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- A finite sequence of destinations and their words. The most recent
contact is the last factor. -/
def Path (d : Mesh s) (M : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Path d M n × Edge d M

instance {M : ℕ} (n : ℕ) : Fintype (Path d M n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    let _ : Fintype (Path d M n) := ih
    exact inferInstanceAs (Fintype (Path d M n × Edge d M))

/-- The row at the end of a finite history. -/
def lastRow {M : ℕ} (a : Row d M) : {n : ℕ} → Path d M n → Row d M
  | 0, _ => a
  | _ + 1, p => p.2.1

/-- The literal exit words in increasing visit order, padded by vacuum. -/
def words {M : ℕ} : {n : ℕ} → Path d M n → ℕ → VisitSlotWord
  | 0, _, _ => visitVacuumWord
  | n + 1, p, k => if k = n then word p.2 else words p.1 k

theorem words_append {M n : ℕ} (p : Path d M n) (e : Edge d M) :
    words (n := n + 1) (p,e) n = word e := by
  simp [words]

theorem words_append_of_lt {M n k : ℕ} (p : Path d M n) (e : Edge d M) (hk : k < n) :
    words (n := n + 1) (p,e) k = words p k := by
  simp [words,hk.ne]

variable (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d)

/-- The coherent path coefficient. Each factor is read from the literal
vacuum column at its source row. -/
def amplitude {M : ℕ} (a : Row d M) : {n : ℕ} → Path d M n → ℂ
  | 0, _ => 1
  | _ + 1, p =>
    amplitude a p.1 * coefficient (F := F) G A E (lastRow a p.1) p.2

variable {c : Constants} (x : Realized c) (H : Harmonics)

private abbrev U := visitStep x H d G.spacing_pos (gate (F := F) G A E)
private abbrev S (d : Mesh s) := visitFree d x

private theorem inPast_append {M n : ℕ} (p : Path d M n) (e : Edge d M) :
    TimedVacuumHistory.inPast x H d G.spacing_pos n (words (n := n + 1) (p,e)) =
      TimedVacuumHistory.inPast x H d G.spacing_pos n (words p) := by
  unfold TimedVacuumHistory.inPast
  rw [TimedVacuumHistory.column_congr x H d G.spacing_pos n (fun k hk => words_append_of_lt p e hk)]

/-- The actual finite comparison state from one microscopic body row and
the incident field vacuum, in the unchanged Schrödinger coordinates. -/
theorem iterate (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {M : ℕ} (a : Row d M) (n : ℕ) :
    (U (F := F) G A E x H)^[n] (visitBody d x.H (level a) (row a) x.F.o) =
      ∑ p : Path d M n, amplitude (F := F) G A E a p •
        visitBody d x.H (level (lastRow a p)) (row (lastRow a p))
          (TimedVacuumHistory.inPast x H d G.spacing_pos n (words p)) := by
  induction n with
  | zero =>
    change _ = ∑ p : Unit, amplitude (F := F) G A E a (n := 0) p • _
    simp [amplitude, lastRow, TimedVacuumHistory.inPast, TimedVacuumHistory.initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    change _ = ∑ p : Path d M n × Edge d M, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    obtain ⟨v,hv⟩ := TimedVacuumHistory.has_vacuum_slot x H d G.spacing_pos n (words p)
    rw [map_smul, ← hv, step G A E x H hsep, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [smul_smul]
    have h := TimedVacuumHistory.passed x H d G.spacing_pos n (words (n := n + 1) (p,e)) v
      (hv.trans (inPast_append G x H p e).symm)
    rw [words_append] at h
    rw [h]
    rfl

private theorem extract_body {M : ℕ} (a : Row d M) (w : x.H.E) :
    (visitEmpty d x.H).toContinuousLinearMap.adjoint (visitBody d x.H (level a) (row a) w) =
      if level a = 0 then w else 0 := by
  by_cases h : level a = 0
  · rw [ite_eq_left h]
    rcases a with ⟨⟨⟨m,hm⟩,hu⟩,j⟩
    change m = 0 at h
    subst m
    change (visitEmpty d x.H).toContinuousLinearMap.adjoint (visitBody d x.H 0 j w) = w
    rw [visitBody_ground, visitEmpty_adjoint_coord]
    let j₀ : VisitBodyIndex d := ⟨0,⟨0,by simp [visit_dimension_zero]⟩⟩
    change lp.single (E := fun _ : VisitBodyIndex d => x.H.E) 2 j₀ w j₀ = w
    exact lp.single_apply_self (E := fun _ : VisitBodyIndex d => x.H.E) 2 j₀ w
  · rw [ite_eq_right h, visitEmpty_adjoint_coord, visitBody_apply]
    exact lp.single_apply_ne _ _ _ (fun he => h (congrArg Sigma.fst he).symm)

private theorem inverse_iterate (n : ℕ) (v : x.H.E) :
    (S x d).symm^[n] ((S x d)^[n] v) = v :=
  (show Function.LeftInverse (S x d).symm (S x d) from (S x d).symm_apply_apply).iterate n v

/-- The finite interaction-picture extraction is the coherent sum of
the ordinary timed Fock columns with zero body level at that horizon.
The filter retains precisely the nonzero microscopic path coefficients. -/
theorem extract (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    {M : ℕ} (a : Row d M) (n : ℕ) :
    visitExitAt (U (F := F) G A E x H) (S x d) (visitEmpty d x.H) n
      (visitBody d x.H (level a) (row a) x.F.o) =
      ∑ p ∈ Finset.univ.filter (fun p : Path d M n =>
          level (lastRow a p) = 0 ∧ amplitude (F := F) G A E a p ≠ 0),
        amplitude (F := F) G A E a p • physicalHistory x H d G.spacing_pos n (words p) := by
  rw [visitExitAt_apply, iterate G A E x H hsep, map_sum, Finset.sum_filter]
  rw [← unitaryOp_pow_apply (S x d).symm n, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, map_smul, extract_body x]
  by_cases hz : level (lastRow a p) = 0
  · rw [ite_eq_left hz]
    have he : (unitaryOp (S x d).symm ^ n)
        (TimedVacuumHistory.inPast x H d G.spacing_pos n (words p)) =
        physicalHistory x H d G.spacing_pos n (words p) := by
      change (unitaryOp (S x d).symm ^ n) ((S x d)^[n] _) = _
      rw [unitaryOp_pow_apply, inverse_iterate]
    rw [he]
    by_cases ha : amplitude (F := F) G A E a p = 0 <;> simp [hz,ha]
  · simp [hz]

end QG.Scalar.Microscopic.ComparisonVacuum
