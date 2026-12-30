import QG.Scalar.Laboratory.Communication.Controllers.ShiftProduct

/-! The installed shifted column is a finite clock sum of physically
displaced columns with the working occupations initially zero. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ} {U : Canonical.Timing.StockBand A j ε}
  {F : Canonical.Spares.Frame U.D m}
  {M : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

/-- The shifted working ground in an installed frame is obtained by the
exact physical momentum displacement, leaving the specified clock and high
occupations in place. This identity holds for every residual vector. -/
theorem installed_shiftedColumn_eq_physical_sum
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (P : Frame U F order) (H : Canonical.Timing.Circle U.D M ε y g t)
    (s : Canonical.Timing.Preset) (v : P.rem.E) :
    P.shiftedColumn H s v = ∑ k : Frequency U.r, (H.initial k / (H.weight U.r : ℂ)) •
      w.W (∑ i, (-y i (-1)) • P.p (.inl i)) (P.V (occupied s k 0) v) := by
  let axis : ι ↪ (Low ι m U.r ⊕ Fin 40) :=
    ⟨fun i => .inl (.inl (.inl i)), fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))⟩
  let q (i : ι) := P.q (.inl i)
  let p (i : ι) := P.p (.inl i)
  have hShift : Shift q p := by
    refine ⟨fun i => P.skew.1 (.inl (.inl i)), fun i l => ?_⟩
    simpa only [Sum.elim_inl, Sum.inl.injEq, q, p] using P.skew.2 (.inl (.inl i)) (.inl (.inl l))
  have hLadder (i : ι) :
      ladderAt P.toColumns (LinearIsometryEquiv.refl ℂ x.H.E) (w.Φ (q i)) (w.Φ (p i)) (axis i) :=
    P.physicalLow (.inl (.inl i))
  have hOther (k : Frequency U.r) (d : ι → ℕ) (l : Low ι m U.r ⊕ Fin 40)
      (hl : l ∉ Set.range axis) : occupied s k d l = occupied s k 0 l := by
    rcases l with ((i | i) | i) | i
    · exact False.elim (hl ⟨i, rfl⟩)
    · rfl
    · rfl
    · rfl
  let C (d : ι → ℕ) := ∏ i, coherentCoefficient (y i (-1)) (d i)
  let z (k : Frequency U.r) := H.initial k / (H.weight U.r : ℂ)
  let u (k : Frequency U.r) := w.W (∑ i, (-y i (-1)) • p i) (P.V (occupied s k 0) v)
  have hs (k : Frequency U.r) :
      HasSum (fun d : ι → ℕ => z k • (C d • P.V (occupied s k d) v)) (z k • u k) := by
    have h := physical_working_shift_hasSum σ S β hx w hShift P.toColumns axis hLadder
      (occupied s k) (fun _ _ => rfl) (hOther k) v (fun i => y i (-1))
    exact ((z k) • ContinuousLinearMap.id ℂ x.H.E).hasSum h
  have hTotal := hasSum_sum (s := Finset.univ) fun k _ => hs k
  change P.shiftedColumn H s v = ∑ k, z k • u k
  rw [← hTotal.tsum_eq, Frame.shiftedColumn]
  apply tsum_congr
  intro d
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm (C d) (z k) _

end QG.Scalar.Measurements.Laboratory
