import QG.ScalarModel.BlackHoles.Guides

/-! Volume V · The same offset acts in the load and, after transmission, on every new
guide. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.GuideOffset
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

abbrev Mode (R : ℝ) := Fin (⌈Real.log R⌉₊+1)

/-- The centred free multiplier, in the actual outgoing momentum variable. -/
def tilted (D : Receiver t L P) (u : t.Port) (q ρ : ℝ) : Wave :=
  fun k => cis (-(k-price t u)*ρ) * D.G u 0 q k

theorem tilted_eq (D : Receiver t L P) (u : t.Port) (q ρ : ℝ) :
    tilted D u q ρ = D.G u 0 (q+ρ) := by
  funext k
  exact (D.free u 0 q ρ k).symm

def coefficient (D : Receiver t L P) (u : t.Port) (ρ : ℝ) (m : Mode R) : ℂ :=
  waveGram (D.G u m (L.recv u)) (tilted D u (L.recv u) ρ)

theorem coefficient_zero (D : Receiver t L P) (u : t.Port) (m : Mode R) :
    coefficient D u 0 m = if m = 0 then 1 else 0 := by
  rw [coefficient, tilted_eq, add_zero]
  exact (D.basis u (L.recv u)).2.1 m 0

def weight (D : Receiver t L P) (u : t.Port) (ρ : ℝ) : ℝ :=
  ∑ m : Mode R, ‖coefficient D u ρ m‖^2

def projected (D : Receiver t L P) (u : t.Port) (ρ : ℝ) : Wave :=
  ∑ m : Mode R, coefficient D u ρ m • D.G u m (L.recv u)

/-- Normalization in the measured span. The window theorem supplies the
positive weight on every offset of the clock trace. -/
def unitCoefficient (D : Receiver t L P) (u : t.Port) (ρ : ℝ) (m : Mode R) : ℂ :=
  coefficient D u ρ m / Real.sqrt (weight D u ρ)

def Window (D : Receiver t L P) (ε : ℝ) : Prop :=
  ∀ ρ ∈ Set.Icc (-width R) (width R), ∀ u,
    let f := tilted D u (L.recv u) ρ
    let e := f - projected D u ρ
    0 < weight D u ρ ∧ IntegrableOn (fun k => ‖e k‖^2) (Set.Ioi (0:ℝ)) ∧
      (1+(s₀ : ℝ)) * Real.sqrt (∫ k in Set.Ioi (0:ℝ), ‖e k‖^2) ≤ R^(-3+ε)

/-- The normalized bosonic coefficient for all occupations in one guide. -/
def occupationCoefficient (a : Mode R → ℂ) (n : ℕ) (j : Mode R → ℕ) : ℂ :=
  if ∑ m, j m = n then
    (Real.sqrt (n.factorial : ℝ) : ℂ) *
      ∏ m, a m ^ j m / (Real.sqrt ((j m).factorial : ℝ) : ℂ)
  else 0

def pathCoefficient (D : Receiver t L P) (ρ : ℝ) (π : Path t) (b : P.String) : ℂ :=
  ∏ u : t.Port, occupationCoefficient (unitCoefficient D u ρ) (π u).val
    (fun m => (b (D.fresh u m)).val)

/-- New guide slots rotate jointly. The old record is carried by its own
coefficients, with the same value in every old occupation slot. -/
def Columns (D : Receiver t L P) (M : Hilbert) (guide : Path t → Iso M P.H)
    (offset : ℝ → Path t → Iso M P.H) : Prop :=
  offset 0 = guide ∧
  ∀ ρ ∈ Set.Icc (-width R) (width R), ρ ≠ 0 → ∀ π v b,
    ⟪ket b, offset ρ π v⟫_ℂ = pathCoefficient D ρ π b *
      (∑ a : P.String, if letter D π a ∧ identical P D.old a b
        then ⟪ket a, guide π v⟫_ℂ else 0)

/-- A single complex displacement determines both quadratures of the
occupation matrix. This is the normally ordered Weyl matrix element. -/
def weylEntry (z : ℂ) (a b : ℕ) : ℂ :=
  (Real.exp (-(‖z‖^2)/2) * Real.sqrt (a.factorial : ℝ) * Real.sqrt (b.factorial : ℝ) : ℝ) *
    ∑ j ∈ Finset.range (min a b+1),
      z^(a-j) * (-conj z)^(b-j) / ((j.factorial : ℂ) * ((a-j).factorial : ℂ) * ((b-j).factorial : ℂ))

def displacement (D : Receiver t L P) (u : t.Port) (q : ℝ) (a : Mode R → ℂ) : Wave :=
  ∑ m, a m • D.G u m q

def completed (D : Receiver t L P) (q : ℝ) : P.Part :=
  Finset.univ.filter (fun j => ∃ u, L.recv u ≤ q ∧ ∃ m, D.fresh u m = j)

theorem prefixCompleted (D : Receiver t L P) {y q : ℝ} (h : ageAt (L := L) y ≤ q) :
    P.through y ⊆ completed D q ∪ D.old := by
  classical
  intro j hj
  by_cases hold : j ∈ D.old
  · exact Finset.mem_union_right _ hold
  · have hnew : j ∈ Set.range (Function.uncurry D.fresh) := by
      by_contra hn
      apply hold
      exact (Set.ext_iff.mp D.split j).mpr hn
    obtain ⟨⟨u,m⟩, hm⟩ := hnew
    have hDate : L.recv u / R^3 ≤ y := by
      simpa only [Tape.through, Finset.mem_filter, Finset.mem_univ, true_and,
        ← hm, Function.uncurry_apply_pair, D.newDates] using hj
    have hFinite : {z | ∃ u : t.Port, z = L.recv u ∧ z/R^3 ≤ y}.Finite :=
      (Set.finite_range L.recv).subset (by rintro _ ⟨u, rfl, _⟩; exact ⟨u, rfl⟩)
    have hRecv : L.recv u ≤ q := (le_csSup (hFinite.insert 0).bddAbove
      (Set.mem_insert_of_mem 0 ⟨u, rfl, hDate⟩)).trans ((le_max_right _ _).trans h)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hRecv, m, hm⟩)

/-- Calibrate the actual detector against the joint Weyl matrices of the
completed guides, using one embedding for those matrices and the old tape
coordinates. The read exposes their full finite register algebras. -/
structure FullRead {E : Base x d R} {Y : Engine E} {D : Receiver t L P}
    (G : Lines Y D) where
  embed : ℝ → Iso P.H G.guides
  matrices : ∀ q (a : t.Port → Mode R → ℂ) (b b' : P.String),
    let A := (List.ofFn (fun u : t.Port => if L.recv u ≤ q then
      unitaryOp (G.modes u (displacement D u q (a u))) else (1 : Op G.guides))).prod
    ⟪embed q (ket b), A (embed q (ket b'))⟫_ℂ =
      if identical P (completed D q)ᶜ b b' then
        ∏ u : t.Port, if L.recv u ≤ q then
          ∏ m : Mode R, weylEntry (a u m) (b (D.fresh u m)).val (b' (D.fresh u m)).val
        else 1
      else 0
  detector : ∀ q, loadTime R+2 ≤ q → ∀ B : P.Part, B ⊆ completed D q ∪ D.old →
    ∀ A ∈ P.algebra B, isometry (embed q) ((G.detector q).pull A) = A

/-- The completed fresh displacements, restricted to the addressed tape slots. -/
def freshWeyl {E : Base x d R} {Y : Engine E} {D : Receiver t L P}
    (G : Lines Y D) (q : ℝ) (B : P.Part) (a : t.Port → Mode R → ℂ) : Op G.guides :=
  (List.ofFn fun u : t.Port => if L.recv u ≤ q then
    unitaryOp (G.modes u (displacement D u q (fun m => if D.fresh u m ∈ B then a u m else 0)))
    else (1 : Op G.guides)).prod

def freshGenerators {E : Base x d R} {Y : Engine E} {D : Receiver t L P}
    (G : Lines Y D) (q : ℝ) (B : P.Part) : Algebra G.guides :=
  {A | ∃ u, L.recv u ≤ q ∧ ∃ a : Mode R → ℂ,
    (∀ m, D.fresh u m ∉ B → a m = 0) ∧ A = unitaryOp (G.modes u (displacement D u q a))}

end QG.Canonical.GuideOffset
