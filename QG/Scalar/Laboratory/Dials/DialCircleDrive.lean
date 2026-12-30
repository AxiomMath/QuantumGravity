import QG.Scalar.Laboratory.Dials.DialStockCompression
import QG.Boson.Parity

/-! Hermiticity of the circle controller in the addressed frequency basis. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab QG.Canonical.Timing

private theorem circle_cis_conj (t : ℝ) : conj (cis t) = cis (-t) := by
  rw [cis, cis, ← Complex.exp_conj]
  simp

/-- The exact Fourier entries of the installed drive are adjoints under
transposition, on the full operator space before finite stock compression. -/
theorem circle_entry_adjoint {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ}
    {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)} (C : Canonical.Timing.Circle D S ε y g t)
    {r : ℕ} (a b : Frequency r) : (C.entry a b).adjoint = C.entry b a := by
  classical
  let adj : Op x.H →L[ℝ] Op x.H :=
    (starL' ℝ : Op x.H ≃L[ℝ] Op x.H).toContinuousLinearMap
  have hA (u : ℝ) : (C.B u).adjoint = C.B u := (C.regular.2 u).star_eq
  have h (u : ℝ) : adj (cis ((ω b - ω a) * u) • C.B u) = cis ((ω a - ω b) * u) • C.B u := by
    change (cis ((ω b - ω a) * u) • C.B u).adjoint = _
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint, hA,
      Complex.star_def, circle_cis_conj]
    congr 2
    ring
  have hCis : Continuous cis := by unfold cis; fun_prop
  have hcont : Continuous (fun u : ℝ => cis ((ω b - ω a) * u) • C.B u) :=
    (hCis.comp (continuous_const.mul continuous_id)).smul (C.regular.1 0).continuous
  have hI := adj.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) (-8 : ℝ) 8)
  simp only [h] at hI
  unfold Canonical.Timing.Circle.entry
  change adj (_ + (16:ℝ)⁻¹ • _) = _
  rw [map_add, map_smul, ← hI]
  congr 1
  by_cases hab : a = b
  · subst b
    simp [adj]
  · simp [hab, Ne.symm hab]

section DialMatrix

open scoped InnerProductSpace

variable {c : Constants} {x : Realized c} {r : ℕ}

local instance : Fintype Preset := @Fintype.ofFinite _ Fields.preset_finite

/-- Compress the operator-valued circle matrix on the dial's unchanged
finite stock and keep each preset in its own addressed block. -/
def dialPresetMatrix (B : Canonical.Timing.DialBank x r) (E : Preset → Frequency r → Frequency r → Op x.H) : Op x.H :=
  ∑ s : Preset, ∑ a : Frequency r, ∑ b : Frequency r,
    B.V s a * E s a b * (B.V s b).adjoint

theorem dialPresetMatrix_selfAdjoint (B : Canonical.Timing.DialBank x r) {E : Preset → Frequency r → Frequency r → Op x.H}
    (hE : ∀ s a b, (E s a b).adjoint = E s b a) : IsSelfAdjoint (dialPresetMatrix B E) := by
  change star (dialPresetMatrix B E) = dialPresetMatrix B E
  unfold dialPresetMatrix
  simp only [star_sum, star_mul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint, hE, mul_assoc]
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.sum_comm

theorem dialPresetMatrix_address (B : Canonical.Timing.DialBank x r) (E : Preset → Frequency r → Frequency r → Op x.H)
    (s : Preset) (k : Frequency r) (v : x.H.E) :
    dialPresetMatrix B E (B.V s k v) = ∑ l, B.V s l (E s l k (B.Q v)) := by
  classical
  have h (u : Preset) (a b : Frequency r) :
      (B.V u a * E u a b * (B.V u b).adjoint) (B.V s k v) =
      if u = s ∧ b = k then B.V u a (E u a b (B.Q v)) else 0 := by
    have hr := congrArg (fun T : Op x.H => T v) (B.orthogonal u b s k)
    change (B.V u b).adjoint (B.V s k v) = _ at hr
    change B.V u a (E u a b ((B.V u b).adjoint (B.V s k v))) = _
    rw [hr]
    split <;> simp
  simp only [dialPresetMatrix, sum_apply, h]
  rw [Finset.sum_eq_single s]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

theorem dialPresetMatrix_vanishes (B : Canonical.Timing.DialBank x r) (E : Preset → Frequency r → Frequency r → Op x.H)
    (v : x.H.E) (h : ∀ s k, (B.V s k).adjoint v = 0) : dialPresetMatrix B E v = 0 := by
  simp [dialPresetMatrix, mul_apply_eq_comp, h]

theorem dialPresetMatrix_vanishes_at_mate (B : Canonical.Timing.DialBank x r) (E : Preset → Frequency r → Frequency r → Op x.H)
    (s : Preset) (k : Frequency r) (v : x.H.E) :
    dialPresetMatrix B E (x.θ.boundary.symmetry.mate (B.V s k v)) = 0 :=
  dialPresetMatrix_vanishes B E _ fun u l => B.reverse u l s k v

/-- If the original dial rows lie in the even sector, their compressed
operator matrix automatically preserves scalar sign, regardless of the
entries on the ambient Hilbert space. -/
theorem dialPresetMatrix_commutes_of_fixed_rows (B : Canonical.Timing.DialBank x r)
    (E : Preset → Frequency r → Frequency r → Op x.H) (V : Unitary x.H x.H)
    (h : ∀ s k v, V (B.V s k v) = B.V s k v) : Function.Commute (dialPresetMatrix B E) V := by
  have hAdj (s : Preset) (k : Frequency r) (v : x.H.E) :
      (B.V s k).adjoint (V v) = (B.V s k).adjoint v := by
    apply ext_inner_right ℂ
    intro z
    simp only [ContinuousLinearMap.adjoint_inner_left]
    rw [← h s k z, LinearIsometryEquiv.inner_map_map, h s k z]
  intro v
  simp only [dialPresetMatrix, sum_apply, mul_apply_eq_comp, map_sum, h, hAdj]


/-- Repeat one operator-valued matrix on every addressed preset. -/
def dialMatrix (B : Canonical.Timing.DialBank x r) (E : Frequency r → Frequency r → Op x.H) : Op x.H :=
  dialPresetMatrix B (fun _ => E)

theorem dialMatrix_selfAdjoint (B : Canonical.Timing.DialBank x r) {E : Frequency r → Frequency r → Op x.H}
    (hE : ∀ a b, (E a b).adjoint = E b a) : IsSelfAdjoint (dialMatrix B E) :=
  dialPresetMatrix_selfAdjoint B (fun _ => hE)

theorem dialMatrix_address (B : Canonical.Timing.DialBank x r) (E : Frequency r → Frequency r → Op x.H)
    (s : Preset) (k : Frequency r) (v : x.H.E) :
    dialMatrix B E (B.V s k v) = ∑ l, B.V s l (E l k (B.Q v)) :=
  dialPresetMatrix_address B _ s k v

theorem dialMatrix_vanishes (B : Canonical.Timing.DialBank x r) (E : Frequency r → Frequency r → Op x.H)
    (v : x.H.E) (h : ∀ s k, (B.V s k).adjoint v = 0) : dialMatrix B E v = 0 :=
  dialPresetMatrix_vanishes B _ v h

theorem dialMatrix_vanishes_at_mate (B : Canonical.Timing.DialBank x r) (E : Frequency r → Frequency r → Op x.H)
    (s : Preset) (k : Frequency r) (v : x.H.E) :
    dialMatrix B E (x.θ.boundary.symmetry.mate (B.V s k v)) = 0 :=
  dialPresetMatrix_vanishes_at_mate B _ s k v

theorem dialMatrix_commutes_of_fixed_rows (B : Canonical.Timing.DialBank x r)
    (E : Frequency r → Frequency r → Op x.H) (V : Unitary x.H x.H)
    (h : ∀ s k v, V (B.V s k v) = B.V s k v) : Function.Commute (dialMatrix B E) V :=
  dialPresetMatrix_commutes_of_fixed_rows B _ V h

end DialMatrix

section ReflectedDial

open Boson
open scoped InnerProductSpace

variable {c : Constants} {x : Realized c} {r : ℕ}

private def reflectedDial (S : Sectors x.H) (T : Op x.H) : Op x.H where
  toLinearMap :=
    { toFun := fun v => S.mate (T (S.mate v))
      map_add' u v := by simp only [S.mate_add, map_add]
      map_smul' z v := by simp only [S.mate_smul, map_smul, starRingEnd_apply, star_star, RingHom.id_apply] }
  cont := S.mate_continuous.comp (T.continuous.comp S.mate_continuous)

private theorem reflectedDial_adjoint (S : Sectors x.H) (T : Op x.H) :
    (reflectedDial S T).adjoint = reflectedDial S T.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪(reflectedDial S T).adjoint x, y⟫_ℂ = ⟪S.mate (T.adjoint (S.mate x)), y⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, S.mate (T (S.mate y))⟫_ℂ = _
  calc
    _ = conj ⟪S.mate x, T (S.mate y)⟫_ℂ := by
      simpa only [S.mate_sq x] using S.anti (S.mate x) (T (S.mate y))
    _ = conj ⟪T.adjoint (S.mate x), S.mate y⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by
      simpa only [S.mate_sq y] using (S.anti (T.adjoint (S.mate x)) (S.mate y)).symm

/-- Extend the independent addressed blocks by their reflected action
on the same chosen stock and by zero off those two ranges. -/
theorem exists_reflectedPresetDial (B : Canonical.Timing.DialBank x r) (S : Sectors x.H)
    (E : Preset → Frequency r → Frequency r → Op x.H)
    (hE : ∀ s a b, (E s a b).adjoint = E s b a)
    (hSign : x.θ.boundary.symmetry.sign = S.sign)
    (hMate : x.θ.boundary.symmetry.mate = S.mate)
    (signRows : Function.Commute (dialPresetMatrix B E) S.sign) :
    ∃ d : Op x.H, conjugateRows B d ∧
      ∀ s k v, d (B.V s k v) = ∑ l, B.V s l (E s l k (B.Q v)) := by
  let T := dialPresetMatrix B E
  let U := reflectedDial S T
  have hT : IsSelfAdjoint T := dialPresetMatrix_selfAdjoint B hE
  have hU : IsSelfAdjoint U := by
    change (reflectedDial S T).adjoint = _
    rw [reflectedDial_adjoint, show T.adjoint = T from hT.star_eq]
  have hzero : S.mate 0 = 0 := S.mateEquiv.map_zero
  refine ⟨T + U, ⟨hT.add hU, ?_, ?_, ?_⟩, ?_⟩
  · rw [hMate]
    intro v
    change T (S.mate v) + S.mate (T (S.mate (S.mate v))) =
      S.mate (T v + S.mate (T (S.mate v)))
    rw [S.mate_sq, S.mate_add, S.mate_sq, add_comm]
  · rw [hSign]
    intro v
    change T (S.sign v) + S.mate (T (S.mate (S.sign v))) =
      S.sign (T v + S.mate (T (S.mate v)))
    rw [map_add, signRows v, S.sign_commutes v, signRows (S.mate v), S.sign_commutes]
  · intro v h
    have h₁ : T v = 0 := dialPresetMatrix_vanishes B _ v fun s k => (h s k).1
    have h₂ : T (S.mate v) = 0 := dialPresetMatrix_vanishes B _ _ fun s k => by
      simpa only [← hMate] using (h s k).2
    change T v + S.mate (T (S.mate v)) = 0
    rw [h₁, h₂, hzero, add_zero]
  · intro s k v
    have h₂ : T (S.mate (B.V s k v)) = 0 := by
      rw [← hMate]
      exact dialPresetMatrix_vanishes_at_mate B _ s k v
    change T (B.V s k v) + S.mate (T (S.mate (B.V s k v))) = _
    rw [h₂, hzero, add_zero]
    exact dialPresetMatrix_address B _ s k v

/-- A common circle can be repeated on every addressed preset. -/
theorem exists_dialCircleDrive {w : Field x} {ι : Type} [Fintype ι]
    {A : OscFrame w ι} {D : Ordinary A} {S₀ ε : ℝ} {y : Means ι}
    {g : List (Step ι)} {t : List (ℝ × ℝ)} (C : Canonical.Timing.Circle D S₀ ε y g t)
    (B : Canonical.Timing.DialBank x r) (S : Sectors x.H)
    (hSign : x.θ.boundary.symmetry.sign = S.sign)
    (hMate : x.θ.boundary.symmetry.mate = S.mate)
    (signRows : Function.Commute (dialMatrix B C.entry) S.sign)
    (hweight : 1 - ε ≤ C.weight r) (hpos : 0 < C.weight r) :
    ∃ d : Op x.H, conjugateRows B d ∧ ∀ s, blockClock B C d s := by
  obtain ⟨d, hd, hAct⟩ := exists_reflectedPresetDial B S (fun _ => C.entry)
    (fun _ => circle_entry_adjoint C) hSign hMate signRows
  exact ⟨d, hd, fun s => ⟨hweight, hpos, hAct s⟩⟩

end ReflectedDial

end QG.Scalar.Laboratory
