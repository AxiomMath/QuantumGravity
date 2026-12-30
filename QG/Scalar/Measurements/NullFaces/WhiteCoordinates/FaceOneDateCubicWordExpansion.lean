import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicJetProduct

/-! The finite expansion of each removed word through the cubic phase. -/

noncomputable section

open QG.ScalarModel QG.Oscillator

namespace QG.Scalar.Laboratory

open private schwartzLower from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private jetProduct jetMultiply_apply from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicJetProduct

variable {n : ℕ}

/-- One product term consists of jet factors and an ordered word acting
on the original input. -/
structure OneDateCubicTerm (n : ℕ) where
  jets : List (OneDateCubicJet n)
  removals : List (Fin n)

/-- One shifted removal creates these terms with their multiplicities. -/
def OneDateCubicTerm.step (i : Fin n) (T : OneDateCubicTerm n) : List (OneDateCubicTerm n) :=
  [⟨T.jets, i :: T.removals⟩, ⟨.first i :: T.jets, T.removals⟩] ++
    (oneDateCubicJetProductDerivatives i T.jets).map (fun Js => ⟨Js, T.removals⟩)

/-- Expand a word from its innermost removal to its outermost removal. -/
def oneDateCubicWordTerms : List (Fin n) → List (OneDateCubicTerm n)
  | [] => [⟨[], []⟩]
  | i :: rest => (oneDateCubicWordTerms rest).flatMap (OneDateCubicTerm.step i)

/-- Apply the ordered removals to the input and then multiply by the jet factors. -/
def OneDateCubicTerm.apply (B : CoordinateCubic n) (t : ℝ)
    (f : SchwartzMap (Coord n) ℂ) (T : OneDateCubicTerm n) : SchwartzMap (Coord n) ℂ :=
  oneDateCubicJetMultiply B t T.jets (T.removals.foldr coordinateLowerSchwartz f)

private theorem shiftedLower_add (B : CoordinateCubic n) (t : ℝ) (i : Fin n)
    (f g : SchwartzMap (Coord n) ℂ) :
    coordinateCubicShiftedLower B t i (f + g) =
      coordinateCubicShiftedLower B t i f + coordinateCubicShiftedLower B t i g := by
  have hQ : schwartzCanonical 1 (.inl i) (f + g) =
      schwartzCanonical 1 (.inl i) f + schwartzCanonical 1 (.inl i) g :=
    (SchwartzMap.smulLeftCLM ℂ _).map_add _ _
  simp only [coordinateCubicShiftedLower, coordinateLowerSchwartz, schwartzLower,
    hQ, LineDeriv.lineDerivOp_add, smul_add, map_add]
  abel

private theorem shiftedLower_zero (B : CoordinateCubic n) (t : ℝ) (i : Fin n) :
    coordinateCubicShiftedLower B t i 0 = 0 := by
  have hQ : schwartzCanonical 1 (.inl i) 0 = 0 :=
    (SchwartzMap.smulLeftCLM ℂ _).map_zero
  simp [coordinateCubicShiftedLower, coordinateLowerSchwartz, schwartzLower, hQ]

private theorem expand_step (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (i : Fin n) (f : SchwartzMap (Coord n) ℂ) (Ts : List (OneDateCubicTerm n)) :
    coordinateCubicShiftedLower B t i ((Ts.map (OneDateCubicTerm.apply B t f)).sum) =
      (((Ts.flatMap (OneDateCubicTerm.step i)).map (OneDateCubicTerm.apply B t f)).sum) := by
  induction Ts with
  | nil => simp [shiftedLower_zero]
  | cons T rest ih =>
    simp only [List.map_cons, List.sum_cons, shiftedLower_add, ih, List.flatMap_cons,
      List.map_append, List.sum_append]
    congr 1
    simpa only [OneDateCubicTerm.apply, OneDateCubicTerm.step, List.foldr_cons, List.cons_append,
      List.nil_append, List.map_cons, List.map_map, List.sum_cons, Function.comp_def, add_assoc]
      using oneDateCubicShiftedLower_jetProduct B hB t i T.jets (T.removals.foldr coordinateLowerSchwartz f)

/-- The exact expansion on the original normalized Schwartz word.
Every term uses the same cubic phase. -/
theorem oneDateCubicWord_expand (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (word : List (Fin n)) (f : SchwartzMap (Coord n) ℂ) :
    word.foldr coordinateLowerSchwartz (cubicPhaseSchwartz B t f) =
      cubicPhaseSchwartz B t
        (((oneDateCubicWordTerms word).map (OneDateCubicTerm.apply B t f)).sum) := by
  rw [coordinateCubicPhase_iterateLower B hB t word f]
  congr 1
  induction word with
  | nil =>
    simp only [List.foldr_nil, oneDateCubicWordTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, OneDateCubicTerm.apply]
    ext x
    simp [jetMultiply_apply, jetProduct]
  | cons i rest ih =>
    rw [List.foldr_cons, ih, oneDateCubicWordTerms, expand_step B hB t i f]

/-- The original indices recorded on a jet, in derivative order. -/
def OneDateCubicJet.indices : OneDateCubicJet n → List (Fin n)
  | .first i => [i]
  | .second i j => [i, j]
  | .third i j k => [i, j, k]

private theorem derivative_indices (i : Fin n) (J K : OneDateCubicJet n)
    (h : K ∈ J.derivative i) : List.Perm K.indices (i :: J.indices) := by
  cases J with
  | first j =>
    simp only [OneDateCubicJet.derivative, List.mem_singleton] at h
    subst K
    exact List.Perm.swap i j []
  | second j k =>
    simp only [OneDateCubicJet.derivative, List.mem_singleton] at h
    subst K
    exact (List.Perm.cons j (List.Perm.swap i k [])).trans (List.Perm.swap i j [k])
  | third j k l => simp [OneDateCubicJet.derivative] at h

private theorem productDerivative_indices (i : Fin n) (Js Ks : List (OneDateCubicJet n))
    (h : Ks ∈ oneDateCubicJetProductDerivatives i Js) :
    List.Perm (Ks.flatMap OneDateCubicJet.indices) (i :: Js.flatMap OneDateCubicJet.indices) := by
  induction Js generalizing Ks with
  | nil => simp [oneDateCubicJetProductDerivatives] at h
  | cons J rest ih =>
    simp only [oneDateCubicJetProductDerivatives, List.mem_append, List.mem_map] at h
    rcases h with ⟨K, hK, rfl⟩ | ⟨Ks, hKs, rfl⟩
    · simpa only [List.flatMap_cons, List.cons_append] using
        (derivative_indices i J K hK).append_right (rest.flatMap OneDateCubicJet.indices)
    · simp only [List.flatMap_cons]
      refine ((ih Ks hKs).append_left J.indices).trans ?_
      exact List.perm_middle

/-- There is no repeated use of a position in the expansion. The jets
together with the input word use exactly the original ordered list up
to permutation, with multiplicities included. -/
theorem oneDateCubicWordTerms_indices (word : List (Fin n)) (T : OneDateCubicTerm n)
    (hT : T ∈ oneDateCubicWordTerms word) :
    List.Perm (T.jets.flatMap OneDateCubicJet.indices ++ T.removals) word := by
  induction word generalizing T with
  | nil =>
    simp only [oneDateCubicWordTerms, List.mem_singleton] at hT
    subst T
    exact List.Perm.nil
  | cons i rest ih =>
    simp only [oneDateCubicWordTerms, List.mem_flatMap] at hT
    obtain ⟨S, hS, hStep⟩ := hT
    have hRest := ih S hS
    simp only [OneDateCubicTerm.step, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hStep
    rcases hStep with (rfl | rfl) | ⟨Js, hJs, rfl⟩
    · exact List.perm_middle.trans (hRest.cons i)
    · exact hRest.cons i
    · exact ((productDerivative_indices i S.jets Js hJs).append_right S.removals).trans (hRest.cons i)

private theorem derivativeProduct_length (i : Fin n) (Js : List (OneDateCubicJet n)) :
    (oneDateCubicJetProductDerivatives i Js).length ≤ Js.length := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    have hJ : (J.derivative i).length ≤ 1 := by cases J <;> simp [OneDateCubicJet.derivative]
    simp only [oneDateCubicJetProductDerivatives, List.length_append, List.length_map, List.length_cons]
    omega

private theorem jetCount_le_indexCount (Js : List (OneDateCubicJet n)) :
    Js.length ≤ (Js.flatMap OneDateCubicJet.indices).length := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    have hJ : 1 ≤ J.indices.length := by cases J <;> simp [OneDateCubicJet.indices]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem flatMap_length_bound {α β : Type*} (xs : List α) (g : α → List β) (k : ℕ)
    (hg : ∀ x ∈ xs, (g x).length ≤ k) :
    (xs.flatMap g).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hg x (List.mem_cons_self)
    have hxs := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- The number of terms has a bound depending only on word length,
uniformly in the number of white coordinates and the removal indices. -/
theorem oneDateCubicWordTerms_length_le (word : List (Fin n)) :
    (oneDateCubicWordTerms word).length ≤ (word.length + 1).factorial := by
  induction word with
  | nil => simp [oneDateCubicWordTerms]
  | cons i rest ih =>
    have hS (T : OneDateCubicTerm n) (hT : T ∈ oneDateCubicWordTerms rest) :
        (T.step i).length ≤ rest.length + 2 := by
      have hIndices := (oneDateCubicWordTerms_indices rest T hT).length_eq
      have hJets := jetCount_le_indexCount T.jets
      have hTerms := derivativeProduct_length i T.jets
      simp only [List.length_append] at hIndices
      simp only [OneDateCubicTerm.step, List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
    calc
      _ ≤ (rest.length + 2) * (oneDateCubicWordTerms rest).length :=
        flatMap_length_bound _ _ _ hS
      _ ≤ (rest.length + 2) * (rest.length + 1).factorial := Nat.mul_le_mul_left _ ih
      _ = _ := (Nat.factorial_succ (rest.length + 1)).symm

/-- Substitute the coordinate label for each position in a jet. -/
def OneDateCubicJet.relabel {k : ℕ} (a : Fin n → Fin k) : OneDateCubicJet n → OneDateCubicJet k
  | .first i => .first (a i)
  | .second i j => .second (a i) (a j)
  | .third i j l => .third (a i) (a j) (a l)

/-- Substitute the coordinate labels in a product term. -/
def OneDateCubicTerm.relabel {k : ℕ} (a : Fin n → Fin k) (T : OneDateCubicTerm n) :
    OneDateCubicTerm k :=
  ⟨T.jets.map (OneDateCubicJet.relabel a), T.removals.map a⟩

private theorem derivative_relabel {k : ℕ} (a : Fin n → Fin k) (i : Fin n) (J : OneDateCubicJet n) :
    (J.derivative i).map (OneDateCubicJet.relabel a) = (J.relabel a).derivative (a i) := by
  cases J <;> rfl

private theorem derivativeProduct_relabel {k : ℕ} (a : Fin n → Fin k)
    (i : Fin n) (Js : List (OneDateCubicJet n)) :
    (oneDateCubicJetProductDerivatives i Js).map (List.map (OneDateCubicJet.relabel a)) =
      oneDateCubicJetProductDerivatives (a i) (Js.map (OneDateCubicJet.relabel a)) := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [oneDateCubicJetProductDerivatives, List.map_cons, List.map_append, List.map_map]
    congr 1
    · rw [← derivative_relabel, List.map_map]
      rfl
    · rw [← ih, List.map_map]
      rfl

private theorem step_relabel {k : ℕ} (a : Fin n → Fin k) (i : Fin n) (T : OneDateCubicTerm n) :
    (T.step i).map (OneDateCubicTerm.relabel a) = (T.relabel a).step (a i) := by
  simp only [OneDateCubicTerm.step, OneDateCubicTerm.relabel, OneDateCubicJet.relabel,
    List.map_append, List.map_cons, List.map_nil, List.map_map]
  rw [← derivativeProduct_relabel, List.map_map]
  rfl

/-- Expand distinct word positions once and then assign their coordinate
labels. Labels may coincide, while the position partition stays unchanged. -/
theorem oneDateCubicWordTerms_relabel {k : ℕ} (a : Fin n → Fin k) (word : List (Fin n)) :
    oneDateCubicWordTerms (word.map a) = (oneDateCubicWordTerms word).map (OneDateCubicTerm.relabel a) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, oneDateCubicWordTerms, ih, List.flatMap_map, List.map_flatMap,
      step_relabel]

end QG.Scalar.Laboratory
