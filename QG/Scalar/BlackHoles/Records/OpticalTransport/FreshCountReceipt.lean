import QG.Canonical.BlackHoles.Driven
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! The receiving permutation preserves the ceiling on the entire attached guide. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open Canonical.BH.Driven
open Canonical.RelayBank

/-- In every block, including overflow and a rejected counter update,
the receiving permutation preserves membership in the whole-guide low sector. -/
theorem receiveAll_wholeCount_le_iff (j cap bound others remainder l k m : ℕ)
    (hrem : remainder ≤ others) :
    remainder + (receiveAll j cap bound others l k m).2.1 ≤ bound ↔
      remainder + k ≤ bound := by
  by_cases h : others + l + k ≤ bound
  · rw [receiveAll, ite_eq_left h]
    simp only [receive]
    split
    · change remainder + l ≤ bound ↔ remainder + k ≤ bound
      exact iff_of_true (by omega) (by omega)
    · rfl
  · rw [receiveAll, ite_eq_right h]

theorem receiveAll_wholeCount_le {j cap bound others remainder l k m : ℕ}
    (hrem : remainder ≤ others) (hin : remainder + k ≤ bound) :
    remainder + (receiveAll j cap bound others l k m).2.1 ≤ bound :=
  (receiveAll_wholeCount_le_iff j cap bound others remainder l k m hrem).mpr hin

/-- The weighted capacity does not by itself impose the per-port ceiling.
A one-port sector above the ceiling is among the summation labels whenever
the counter still has room for that port. -/
theorem freshGuard_overflow_sector {F : Barrier}
    {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
    (u : t.Port) (hn : guard d R + 1 ≤ s₀)
    (hprice : t.freq u * (guard d R + 1) ≤ s₀) :
    ∃ a : t.Port → Fin (s₀ + 1),
      a ∈ Finset.univ.filter (fun a : t.Port → Fin (s₀ + 1) =>
        (∑ v, t.freq v * (a v).val) ≤ s₀) ∧ guard d R < (a u).val := by
  let k : Fin (s₀ + 1) := ⟨guard d R + 1, Nat.lt_succ_of_le hn⟩
  let a (v : t.Port) : Fin (s₀ + 1) := if v = u then k else 0
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [Finset.sum_eq_single u]
    · simpa only [a, k, ite_true] using hprice
    · intro v _ hv
      simp only [a, ite_eq_right hv, Fin.val_zero, mul_zero]
    · simp
  · simp only [a, k, ite_true]
    omega

private theorem numberProjection_atom (S : Spectrum H) {k bound : ℕ} {v : H.E}
    (hv : S.P {(k : ℝ)} v = v) :
    S.P (Set.Iic (bound : ℝ)) v = if k ≤ bound then v else 0 := by
  have he : S.P (Set.Iic (bound : ℝ)) v =
      S.P (Set.Iic (bound : ℝ) ∩ {(k : ℝ)}) v := by
    rw [S.inter _ _ measurableSet_Iic (measurableSet_singleton _), mul_apply_eq_comp, hv]
  by_cases hk : k ≤ bound
  · have hcast : (k : ℝ) ≤ bound := by exact_mod_cast hk
    have hsub : ({(k : ℝ)} : Set ℝ) ⊆ Set.Iic (bound : ℝ) := Set.singleton_subset_iff.mpr hcast
    rw [he, ite_eq_left hk, Set.inter_eq_right.mpr hsub, hv]
  · have hcast : ¬ (k : ℝ) ≤ bound := by exact_mod_cast hk
    have hempty : Set.Iic (bound : ℝ) ∩ {(k : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro a ⟨ha, rfl⟩
      exact hcast ha
    rw [he, ite_eq_right hk, hempty]
    have hz := S.mass v ∅ MeasurableSet.empty
    simp only [MeasureTheory.measureReal_def, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hz
    have heq : ‖S.P ∅ v‖ * ‖S.P ∅ v‖ = 0 := by simpa only [pow_two] using hz.symm
    rcases mul_eq_zero.mp heq with hn | hn <;> exact norm_eq_zero.mp hn

section Physical

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {T : Ports E t} {G : Lines Y D}

/-- Carry a guide operator through the stock and through the placement used
by the receiving block identities. -/
def placedGuideOperator (G : Lines Y D) (A : Op G.guides) : Op E.kit.H :=
  pullOp E.placed.symm (E.kit.split.right.pull (E.extras.left.pull (G.system.left.pull A)))

theorem placedGuideOperator_apply (G : Lines Y D) (A : Op G.guides)
    (v : x.H.E) (w : G.guides.E) (z : G.other.E) (y : E.frame.body.E) :
    placedGuideOperator G A (placed E v (G.system.pair w z) y) =
      placed E v (G.system.pair (A w) z) y := by
  change E.placed ((E.kit.split.right.pull (E.extras.left.pull (G.system.left.pull A)))
      (E.placed.symm (E.placed (E.kit.split.pair v (E.extras.pair (G.system.pair w z) y))))) = _
  rw [E.placed.symm_apply_apply, E.kit.split.second, E.extras.first, G.system.first]
  rfl

/-- Complete input columns start in the whole-guide low sector in the
placed coordinates. This uses the exact empty-guide leg of the stock. -/
theorem placedGuideCeiling_engine_start {Z : PortBank T} {counter : Spectrum G.other}
    {digit : ℕ → G.other.E} (J : Registers Z G counter digit)
    (u : t.Port) (bound : ℕ) (v : x.H.E) :
    let A := placedGuideOperator G ((G.number u).P (Set.Iic (bound : ℝ)))
    Y.parts.left.pull A (Y.start v) = Y.start v := by
  intro A
  have hstock : E.vacuum = G.system.pair J.zero (J.other false true 0 0 J.aux) := by
    rw [← Z.stock, J.initial, J.same]
  have hatom : (G.number u).P {((0 : ℕ) : ℝ)} J.zero = J.zero := by
    simpa only [Nat.cast_zero] using J.empty u
  have hvac : (G.number u).P (Set.Iic (bound : ℝ)) J.zero = J.zero := by
    simpa only [Nat.cast_zero, Nat.zero_le, ite_true] using
      numberProjection_atom (G.number u) (k := 0) (bound := bound) hatom
  rw [Y.independent, Y.parts.first, E.supply, hstock]
  change Y.parts.pair (placedGuideOperator G _ (placed E v (G.system.pair J.zero _) _)) _ = _
  rw [placedGuideOperator_apply, hvac]
  rfl

/-- The actual receiving operation preserves the physical whole-guide
projection on every resolved block, including bypass and counter failures. -/
theorem receivingBlock_wholeGuideCommute {H : ScalarModel.Null.Harmonics} {u : t.Port} {q δ : ℝ}
    {A : Opening x H L u q 4 δ} {Z : PortBank T}
    {counter : Spectrum G.other} {digit : ℕ → G.other.E}
    {J : Registers Z G counter digit} {guide : ℕ → G.guides.E}
    {Fock : Guide G u q guide} {g : Pulse E.kit.H} (hlaw : receives A J Fock g)
    (a b : Bool) (r : PortOccupations t) (z : J.rest.E) (y : E.frame.body.E)
    (n : ↥d.list × Fin A.n → ℕ) (v : A.frame.rem.E) (k : ℕ) (m : Fin (s₀ + 1))
    (h : Fock.rem.E) (j : ℕ) (hj : Fock.remainder j h = h) :
    let I := placed E (A.frame.V n v)
      (Z.sector a b r (J.slots.V m (J.split.pair (Fock.V k h) z))) y
    let P := placedGuideOperator G ((G.number u).P (Set.Iic (guard d R : ℝ)))
    P (g.applied q I) = g.applied q (P I) ∧
      (j + k ≤ guard d R → P (g.applied q I) = g.applied q I) := by
  intro I P
  let put (e : ↥d.list × Fin A.n → ℕ) (l : ℕ) (p : Fin (s₀ + 1)) :=
    placed E (A.frame.V e v) (Z.sector a b r (J.slots.V p (J.split.pair (Fock.V l h) z))) y
  let others := j + ∑ i ∈ Finset.univ.erase A.active, n i
  let out := receiveAll (t.freq u) s₀ (guard d R) others (n A.active) k m.val
  obtain ⟨p, _, hp⟩ := hlaw a b r z y n v k m h j hj
  change g.applied q (put n k m) = put (changeNumber n A.active out.1) out.2.1 p at hp
  have hP (e : ↥d.list × Fin A.n → ℕ) (l : ℕ) (s : Fin (s₀ + 1)) :
      P (put e l s) = if j + l ≤ guard d R then put e l s else 0 := by
    have hatom : (G.number u).P {((l + j : ℕ) : ℝ)} (Fock.V l h) = Fock.V l h := by
      rw [Fock.whole, hj]
    have hcut := numberProjection_atom (G.number u) (bound := guard d R) hatom
    change placedGuideOperator G _ (put e l s) = _
    unfold put
    rw [J.same, placedGuideOperator_apply, hcut]
    rw [Nat.add_comm l j]
    split
    · rfl
    · have h₁ : G.system.pair 0 (J.other a b r s z) = 0 := by
        simpa only [zero_apply, map_zero] using
          (G.system.first (0 : Op G.guides) (Fock.V l h) (J.other a b r s z)).symm
      have h₂ : E.extras.pair 0 y = 0 := by
        simpa only [zero_apply, map_zero] using (E.extras.first (0 : Op E.internal) E.vacuum y).symm
      have h₃ : E.kit.split.pair (A.frame.V e v) 0 = 0 := by
        simpa only [zero_apply, map_zero] using
          (E.kit.split.second (0 : Op E.kit.equipment) (A.frame.V e v) (E.extras.pair E.vacuum y)).symm
      simp only [placed, h₁, h₂, h₃, map_zero]
  have hout : j + out.2.1 ≤ guard d R ↔ j + k ≤ guard d R :=
    receiveAll_wholeCount_le_iff _ _ _ others j _ _ _ (Nat.le_add_right j _)
  have hp' := congrArg P hp
  rw [hP] at hp'
  constructor
  · change P (g.applied q (put n k m)) = g.applied q (P (put n k m))
    rw [hP]
    by_cases hle : j + k ≤ guard d R
    · rw [ite_eq_left hle, hp', ite_eq_left (hout.mpr hle)]
      exact hp.symm
    · rw [ite_eq_right hle, hp', ite_eq_right (fun h => hle (hout.mp h)), map_zero]
  · intro hle
    rw [ite_eq_left (hout.mpr hle)] at hp'
    exact hp'.trans hp.symm

end Physical
section Installed

open Witness Recognition

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem left_compression_zero {H K L : Hilbert} (S : Split H K L) {P T : Op H}
    (hzero : P * T * P = 0) : S.left.pull P * S.left.pull T * S.left.pull P = 0 := by
  have h : S.left.pull (P * T * P) = S.left.pull P * S.left.pull T * S.left.pull P := by
    apply onTotal (pairTotal S)
    rintro ⟨v, w⟩
    simp only [S.first, mul_apply_eq_comp]
  rw [← h, hzero, map_zero]

/-- A zero detector matrix element on the whole-guide low sector remains
zero after lifting to the full engine, with all spectator legs retained. -/
theorem delivered_matrix_zero_of_guide (V : Run Q r) (q : ℝ) (u : Q.timing.Port)
    (T : Op Q.tape.H)
    (hzero : ∀ v w : V.line.guides.E,
      (let P := (V.line.number u).P (Set.Iic (guard d R : ℝ))
       P v = v ∧ P w = w) →
      ⟪v, (V.line.detector q).pull T w⟫_ℂ = 0)
    (v w : V.engine.H.E)
    (hguard :
      let P := V.engine.stock (V.line.system.left.pull
        ((V.line.number u).P (Set.Iic (guard d R : ℝ))))
      P v = v ∧ P w = w) :
    ⟪v, V.line.deliver q T w⟫_ℂ = 0 := by
  let S := V.line.number u
  let E := Set.Iic (guard d R : ℝ)
  let P := S.P E
  let G := V.engine.stock (V.line.system.left.pull P)
  let U := (V.line.detector q).pull T
  have hP : P.adjoint = P := (S.symm E measurableSet_Iic).adjoint_eq
  have hPP : P * P = P := by
    rw [← S.inter E E measurableSet_Iic measurableSet_Iic, Set.inter_self]
  have hp (a : V.line.guides.E) : P (P a) = P a :=
    DFunLike.congr_fun hPP a
  have hz : P * U * P = 0 := by
    ext a
    apply ext_inner_left ℂ
    intro z
    change ⟪z, P (U (P a))⟫_ℂ = ⟪z, (0 : Op V.line.guides) a⟫_ℂ
    rw [zero_apply, inner_zero_right]
    have hinner := ContinuousLinearMap.adjoint_inner_right P z (U (P a))
    rw [hP] at hinner
    exact hinner.trans (hzero (P z) (P a) ⟨hp z, hp a⟩)
  have hg : G.adjoint = G := by
    change (V.engine.parts.left.pull (Q.base.kit.split.right.pull (Q.base.extras.left.pull
      (V.line.system.left.pull P)))).adjoint = _
    simp only [← pullAdjoint, hP]
    rfl
  have hG : G * V.line.deliver q T * G = 0 :=
    left_compression_zero V.engine.parts
      (left_compression_zero (swapLegs Q.base.kit.split)
        (left_compression_zero Q.base.extras (left_compression_zero V.line.system hz)))
  calc
    ⟪v, V.line.deliver q T w⟫_ℂ = ⟪G v, V.line.deliver q T (G w)⟫_ℂ := by
      rw [hguard.1, hguard.2]
    _ = ⟪v, (G * V.line.deliver q T * G) w⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hg]
      rfl
    _ = 0 := by rw [hG, zero_apply, inner_zero_right]

/-- The installed tape diagonal is the matrix element on the actual
reached column of the full engine. No condition is put on the old digits. -/
theorem installed_record_diagonal (V : Run Q r) (letter : Fin 3) (s : Q.tape.String) :
    (stateAt letter).read (V.read.record.pull (diag s)) =
      let v := V.engine.atTime V.engine.stop (Q.incoming (ket letter))
      ⟪v, V.line.deliver V.engine.stop (diag s) v⟫_ℂ := by
  rw [V.field]
  have hn : ‖ket letter‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one letter
  change (Density.pure (ket letter) hn).read _ = _
  rw [pureRead (ket letter) hn]
  exact sandwichEntry ((V.engine.atTime V.engine.stop).comp Q.incoming).toContinuousLinearMap
    (V.line.deliver V.engine.stop (diag s)) (ket letter) (ket letter)

/-- Apply supplied detector zeros on the guarded physical columns to the
installed read. Preserved flags stay in the record, independently of their
numerical digits. Taking `flags = ∅` gives a per-port bound on every label. -/
theorem installed_diagonal_freshCount_le_or_flag (V : Run Q r)
    (flags : Finset Q.tape.String) (letter : Fin 3) (s : Q.tape.String) (u : Q.timing.Port)
    (hguard :
      let v := V.engine.atTime V.engine.stop (Q.incoming (ket letter))
      V.engine.stock (V.line.system.left.pull
        ((V.line.number u).P (Set.Iic (guard d R : ℝ)))) v = v)
    (hzero : s ∉ flags → guard d R < Driven.units Q.radiation s u →
      ∀ v w : V.engine.H.E,
        (let G := V.engine.stock (V.line.system.left.pull
          ((V.line.number u).P (Set.Iic (guard d R : ℝ))))
         G v = v ∧ G w = w) →
        ⟪v, V.line.deliver V.engine.stop (diag s) w⟫_ℂ = 0)
    (hnonzero : ((stateAt letter).read (V.read.record.pull (diag s))).re ≠ 0) :
    s ∈ flags ∨ Driven.units Q.radiation s u ≤ guard d R := by
  by_cases hs : s ∈ flags
  · exact Or.inl hs
  right
  by_contra! hh
  apply hnonzero
  rw [installed_record_diagonal V]
  exact congrArg Complex.re (hzero hs hh _ _ ⟨hguard, hguard⟩)

/-- Guide-space version of the installed diagonal bound. The detector
supplies its zeros before lifting to the stock and clock spaces. -/
theorem installed_diagonal_freshCount_le_or_flag_of_guide (V : Run Q r)
    (flags : Finset Q.tape.String) (letter : Fin 3) (s : Q.tape.String) (u : Q.timing.Port)
    (hguard :
      let v := V.engine.atTime V.engine.stop (Q.incoming (ket letter))
      V.engine.stock (V.line.system.left.pull
        ((V.line.number u).P (Set.Iic (guard d R : ℝ)))) v = v)
    (hzero : s ∉ flags → guard d R < Driven.units Q.radiation s u →
      ∀ v w : V.line.guides.E,
        (let P := (V.line.number u).P (Set.Iic (guard d R : ℝ))
         P v = v ∧ P w = w) →
        ⟪v, (V.line.detector V.engine.stop).pull (diag s) w⟫_ℂ = 0)
    (hnonzero : ((stateAt letter).read (V.read.record.pull (diag s))).re ≠ 0) :
    s ∈ flags ∨ Driven.units Q.radiation s u ≤ guard d R :=
  installed_diagonal_freshCount_le_or_flag V flags letter s u hguard
    (fun hs hh v w h => delivered_matrix_zero_of_guide V V.engine.stop u (diag s)
      (hzero hs hh) v w h) hnonzero

end Installed

end QG.Scalar.Records
