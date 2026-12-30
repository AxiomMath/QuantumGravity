import QG.Scalar.Laboratory.Controls.MainWorkingRails

/-! A finite library of working patterns across arbitrarily many relay
cells. Relays share templates at their distinct physical centres. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Canonical.CellPatterns

inductive MainWorkingRole (n : ℕ) where
  | source (t b : Bool)
  | relay (i : Fin (n+1)) (t b : Bool)
  | stage (t b : Bool)
  | port (k : Use) (t b : Bool)
  | write (j b : Bool) (i : Fin 4)

namespace MainWorkingRole

abbrev Slot := (Fin 6 × Bool × Bool) ⊕ (Bool × Bool × Fin 4)

private def portCode : Use → Fin 6
  | .entry => 3
  | .first => 4
  | .second => 5

def slot {n : ℕ} : MainWorkingRole n → Slot
  | .source t b => .inl (0, t, b)
  | .relay _ t b => .inl (1, t, b)
  | .stage t b => .inl (2, t, b)
  | .port k t b => .inl (portCode k, t, b)
  | .write j b i => .inr (j, b, i)

def site {n : ℕ} : MainWorkingRole n → MainPilotSite n
  | .source .. => .source
  | .relay i .. => .relay i
  | _ => .terminal

def address {n : ℕ} {ι : Type} (R : Wiring ι) (s : Program) : MainWorkingRole n → ι
  | .source t b => R.origin s t b
  | .relay i t b => R.chain i.val t b
  | .stage t b => R.stage s t b
  | .port k t b => R.port s k t b
  | .write j b i => R.memories s j b i

theorem range_address {n : ℕ} {ι : Type} (R : Wiring ι) (s : Program) :
    Set.range (address (n := n) R s) = places R s n := by
  ext k
  constructor
  · rintro ⟨r, rfl⟩
    cases r with
    | source t b => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(t,b), rfl⟩)))
    | relay i t b =>
      exact Or.inl (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨i.val, Set.mem_iUnion.mpr ⟨Nat.le_of_lt_succ i.isLt, ⟨(t,b), rfl⟩⟩⟩))))
    | stage t b => exact Or.inl (Or.inl (Or.inr ⟨(t,b), rfl⟩))
    | port u t b => exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨u, (t,b), rfl⟩))
    | write j b i => exact Or.inr ⟨(j,b,i), rfl⟩
  · rintro ((((⟨⟨t,b⟩, rfl⟩ | hr) | ⟨⟨t,b⟩, rfl⟩) | hp) | ⟨⟨j,b,i⟩, rfl⟩)
    · exact ⟨.source t b, rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
      obtain ⟨hle, ⟨⟨t,b⟩, rfl⟩⟩ := Set.mem_iUnion.mp hi
      exact ⟨.relay ⟨i, Nat.lt_succ_of_le hle⟩ t b, rfl⟩
    · exact ⟨.stage t b, rfl⟩
    · obtain ⟨u, ⟨⟨t,b⟩, rfl⟩⟩ := Set.mem_iUnion.mp hp
      exact ⟨.port u t b, rfl⟩
    · exact ⟨.write j b i, rfl⟩

private theorem center_relay_injective {n : ℕ} {c : Constants} {s : Program} {S : ℝ}
    (hd : 0 < c.length * cell S n) :
    Function.Injective (fun i : Fin (n+1) => (MainPilotSite.relay i).center c s S) := by
  intro i j he
  have hc : c.length ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos c.gravity c.quantum)
  have hl : link S n ≠ 0 := by
    rintro h
    simp [cell, h] at hd
  have h := congrArg (fun x : Space3 => x 2) he
  change (c.length • (((i.val:ℝ) * link S n) • axis 2) : Space3) 2 =
    (c.length • (((j.val:ℝ) * link S n) • axis 2) : Space3) 2 at h
  simp only [PiLp.smul_apply, smul_eq_mul, axis, EuclideanSpace.single, PiLp.single_apply,
    ite_true, mul_one] at h
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hl (mul_left_cancel₀ hc h)))

/-- The same working template may be reused at every relay, while
coincident centres always retain distinct slots for distinct roles. -/
theorem eq_of_center_slot {n : ℕ} {c : Constants} {s : Program} {S : ℝ}
    (hd : 0 < c.length * cell S n) (u v : MainWorkingRole n)
    (hc : u.site.center c s S = v.site.center c s S) (hs : u.slot = v.slot) : u = v := by
  cases u <;> cases v <;> simp [slot] at hs
  case source.source => simp only [source.injEq]; exact hs
  case source.port _ _ k _ _ => cases k <;> norm_num [portCode] at hs
  case relay.relay i t b j t' b' =>
    have he : i = j := center_relay_injective (s := s) hd hc
    rcases hs with ⟨rfl, rfl⟩
    rw [he]
  case relay.port _ _ _ k _ _ => cases k <;> norm_num [portCode] at hs
  case stage.stage => simp only [stage.injEq]; exact hs
  case stage.port _ _ k _ _ => cases k <;> norm_num [portCode] at hs
  case port.source k _ _ _ _ => cases k <;> norm_num [portCode] at hs
  case port.relay k _ _ _ _ _ => cases k <;> norm_num [portCode] at hs
  case port.stage k _ _ _ _ => cases k <;> norm_num [portCode] at hs
  case port.port k _ _ l _ _ =>
    cases k <;> cases l <;> norm_num [portCode] at hs
    all_goals simp only [port.injEq, true_and]; exact hs
  case write.write => simp only [write.injEq]; exact hs

private def kind : Slot → Bool × Bool
  | .inl (_, t, b) => (t,b)
  | .inr (_, b, _) => (true,b)

private def kindFin (i : Fin (Fintype.card Slot)) : Bool × Bool :=
  kind ((Fintype.equivFin Slot).symm i)

def library : Library := workingRailLibrary kindFin

def template {n : ℕ} (r : MainWorkingRole n) : Slice :=
  workingRail (kind r.slot).1 (kind r.slot).2 (Fintype.equivFin Slot r.slot)

/-- The library and its cardinality are independent of the number of
relays, and each working role uses one of its physical unit templates. -/
theorem template_mem {n : ℕ} (r : MainWorkingRole n) :
    template r = library.pattern ((Fintype.equivFin Slot r.slot).natAdd 34) := by
  symm
  change (workingRailLibrary kindFin).pattern _ = _
  rw [workingRailLibrary_slot]
  simp [template, kindFin]

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}
  {T : Installation w ι} {s : Program} {S : ℝ} {n : ℕ}

/-- Assigned labels may be shared by canonical roles. Choose one role
for each actually used label, and use that representative for placement.
The finite slot set works on all stages of the laboratory diagonal. -/
theorem placement_of_roles (hd : 0 < c.length * cell S n)
    (role : {k // k ∈ places (wiring T S n) s n} → MainWorkingRole n)
    (hRole : ∀ k, address (wiring T S n) s (role k) = k.val)
    (hPhysical : ∀ k, Dilated (T.shapes k.val) (template (role k))
      ((role k).site.center c s S) (c.length * cell S n)) :
    MainWorkingPlacement tripleMainHeadPacking T s S (tripleMainPilotPreset (n := n)) := by
  let K := {k // k ∈ places (wiring T S n) s n}
  let chooseRole (k : ι) := if hk : k ∈ places (wiring T S n) s n then role ⟨k, hk⟩ else .source false false
  apply mainWorkingPlacement_of_siteSlots hd (kind ∘ slot ∘ chooseRole)
    (site ∘ role) (fun k : K => Fintype.equivFin Slot (role k).slot)
  · intro k l hC hS
    have he := eq_of_center_slot hd (role k) (role l) hC ((Fintype.equivFin Slot).injective hS)
    exact Subtype.ext ((hRole k).symm.trans ((congrArg (address (wiring T S n) s) he).trans (hRole l)))
  · intro k
    simpa [chooseRole, k.property, template] using hPhysical k

end MainWorkingRole
end QG.Scalar.Laboratory
