import QG.Scalar.Laboratory.Communication.Offers.ScaledGate
import QG.Canonical.ClockSlots

/-! Positive dilation transports a fixed unit-scale circle and its
separated-step drive without changing its normalized clock functions. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledCircle

open ScalarModel Boson Recognition Canonical.Timing QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Step Means slotRate)
open ScaledSpares ScaledGate

/-- Both physical coordinates of a slot scale with its stage. -/
def scaleSlot (L : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (L * q.1, L * q.2)

private theorem slotRate_scale {L : ℝ} (hL : 0 < L) {q : ℝ × ℝ} {f : ℝ → ℝ}
    (hf : slotRate 1 q f) : slotRate L (scaleSlot L q) f := by
  refine ⟨hf.1, hf.2.1, ?_, hf.2.2.2⟩
  intro u hu
  have h := hf.2.2.1 hu
  change |1 * u - q.1| < q.2 / 2 at h
  change |L * u - L * q.1| < L * q.2 / 2
  rw [← mul_sub, abs_mul, abs_of_pos hL, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (by simpa only [one_mul] using h) hL

theorem slotProfile_scale {L : ℝ} (hL : 0 < L) (q : ℝ × ℝ) :
    slotProfile L (scaleSlot L q) = slotProfile 1 q := by
  have h : slotProgress L (scaleSlot L q) = slotProgress 1 q := by
    funext u
    unfold slotProgress
    change Real.smoothTransition ((L * u - L * q.1) / (L * q.2 / 2) + 1 / 2) = _
    rw [← mul_sub, show L * q.2 / 2 = L * (q.2 / 2) by ring,
      mul_div_mul_left _ _ hL.ne', one_mul]
  unfold slotProfile
  rw [h]

private theorem carry_norm {H : Hilbert} (J : Unitary H H) (K : Op H) :
    ‖carry J K‖ = ‖K‖ := by
  have hInv : carry J.symm (carry J K) = K := by
    apply ContinuousLinearMap.ext
    intro v
    rw [carryApply, LinearIsometryEquiv.symm_symm, carryAt, J.symm_apply_apply]
  apply le_antisymm (carryBound J K)
  have h := carryBound J.symm (carry J K)
  rwa [hInv] at h

private theorem carry_selfAdjoint {H : Hilbert} (J : Unitary H H) {K : Op H}
    (h : IsSelfAdjoint K) : IsSelfAdjoint (carry J K) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [← carryAdj, ContinuousLinearMap.isSelfAdjoint_iff'.mp h]

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L ε : ℝ}
  {O : Ordinary A} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}
  (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hL : 0 < L) (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)

local notation "Uₗ" => S.scaling L
local notation "O₁" => ordinary a S b hx hL hq hp O

/-- The period-16 circle uses the original pulse, cutoff and rates,
and carries its entire operator-valued drive. -/
def circle (C : Circle O 1 ε y g slots) : Circle O₁ L ε y g (slots.map (scaleSlot L)) where
  matched := by simpa only [List.length_map] using C.matched
  K i := carry Uₗ (C.K i)
  gates i := logGate_scaling a S b hx hL hq hp O (C.gates i)
  rate := C.rate
  smooth i := by
    simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] using
      slotRate_scale hL (C.smooth i)
  cutoff := C.cutoff
  clipped := C.clipped
  B u := carry Uₗ (C.B u)
  periodic u := congrArg (carry Uₗ) (C.periodic u)
  regular := by
    refine ⟨fun k => ?_, fun u => carry_selfAdjoint Uₗ (C.regular.2 u)⟩
    simp only [← carryLinear_apply]
    exact ((carryLinear Uₗ).restrictScalars ℝ).contDiff.comp (C.regular.1 k)
  step u hu := by
    rw [C.step u hu]
    exact (generator_scaling a S b hx hL hp C.K C.rate y C.clipped u).symm
  Δ := C.Δ
  narrow := by
    refine ⟨C.narrow.1, C.narrow.2.1, fun u => ?_⟩
    have hD := ((C.regular.1 1).differentiable (by norm_num) u).hasDerivAt
    have hNew := ((carryLinear Uₗ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u hD
    have hDeriv : deriv (fun u => carry Uₗ (C.B u)) u = carry Uₗ (deriv C.B u) := by
      simp only [← carryLinear_apply]
      exact hNew.deriv
    rw [hDeriv, carry_norm]
    exact C.narrow.2.2 u
  ψ := C.ψ
  pulse := C.pulse

theorem circle_slot (C : Circle O 1 ε y g slots) (i : Fin g.length) :
    (circle a S b hx hL hq hp C).slot i = scaleSlot L (C.slot i) := by
  simp only [Circle.slot, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

theorem circle_B (C : Circle O 1 ε y g slots) (u : ℝ) :
    (circle a S b hx hL hq hp C).B u = carry Uₗ (C.B u) := rfl

theorem circle_ψ (C : Circle O 1 ε y g slots) :
    (circle a S b hx hL hq hp C).ψ = C.ψ := rfl

theorem circle_Δ (C : Circle O 1 ε y g slots) :
    (circle a S b hx hL hq hp C).Δ = C.Δ := rfl

omit [Fintype ι] in
private theorem does_unique (D : Ordinary A) {k : Step ι} {U V : Unitary x.H x.H}
    (hU : does D U k) (hV : does D V k) : U = V := by
  cases k with
  | transfer I J =>
    apply unitaryOnTotal (labColumnTotal D.toColumns)
    rintro ⟨n, v⟩
    exact (hU n v).trans (hV n v).symm
  | detect f I J =>
    obtain ⟨U', rfl, hU'⟩ := hU
    obtain ⟨V', rfl, hV'⟩ := hV
    have h (s : Bool) : U' s = V' s := by
      apply unitaryOnTotal (labColumnTotal D.toColumns)
      rintro ⟨n, v⟩
      exact (hU' s n v).trans (hV' s n v).symm
    rw [h false, h true]
  | copy J =>
    apply unitaryOnTotal (labColumnTotal D.toColumns)
    rintro ⟨n, v⟩
    exact (hU n v).trans (hV n v).symm

theorem drive_generator_scale (D : Ordinary A) (k : Step ι) (hk : labStepSeparated k) :
    (StageParity.drive (ordinary a S b hx hL hq hp D) L).generator k =
      carry Uₗ ((StageParity.drive D 1).generator k) := by
  obtain ⟨U, _, hU, hK⟩ := StageParity.drive_generator D 1 k hk
  obtain ⟨V, _, hV, hK'⟩ := StageParity.drive_generator (ordinary a S b hx hL hq hp D) L k hk
  rw [hK', hK, does_unique _ hV (does_scaling a S b hx hL hq hp D U hU), ← carry_unitaryOp]
  have hOne : carry Uₗ (1 : Op x.H) = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [carryApply]
    exact (Uₗ).apply_symm_apply v
  simp only [← carryLinear_apply] at hOne ⊢
  simp only [← Complex.coe_smul, map_smul, map_sub, hOne]

/-- The transported circle uses the actual drive at the scaled stage.
The midpoint test holds with the scaled physical slot centre. -/
theorem circle_uses (C : Circle O 1 ε y g slots) (hg : ∀ i : Fin g.length, labStepSeparated (g.get i))
    (h : uses C (StageParity.drive O 1)) :
    uses (circle a S b hx hL hq hp C) (StageParity.drive O₁ L) := by
  intro i
  have hSlot := circle_slot a S b hx hL hq hp C i
  have hProfile := slotProfile_scale hL (C.slot i)
  refine ⟨?_, ?_, ?_⟩
  · change carry Uₗ (C.K i) = _
    rw [(h i).1, drive_generator_scale a S b hx hL hq hp O (g.get i) (hg i)]
  · change C.rate i = slotProfile L ((circle a S b hx hL hq hp C).slot i)
    rw [hSlot, hProfile]
    exact (h i).2.1
  · intro u hu
    change progress (C.rate i) u = 1 / 2 ↔ L * u = ((circle a S b hx hL hq hp C).slot i).1
    rw [(h i).2.2 u hu, hSlot, scaleSlot, one_mul]
    exact ⟨congrArg (L * ·), mul_left_cancel₀ hL.ne'⟩

end QG.Scalar.Measurements.Laboratory.ScaledCircle
