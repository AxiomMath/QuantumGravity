import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! Endpoints of the consecutive spectator identifications in a finite ordered product. -/

namespace QG.Scalar.Scattering

variable {S α : Type*}

private def follow (rank : S → ℕ) (next : S → Option S)
    (hstep : ∀ x y, next x = some y → rank y < rank x) (x : S) : S :=
  match _h : next x with
  | none => x
  | some y => follow rank next hstep y
termination_by rank x
decreasing_by exact hstep x y _h

private theorem follow_none {rank : S → ℕ} {next : S → Option S}
    {hstep : ∀ x y, next x = some y → rank y < rank x} {x : S}
    (hx : next x = none) : follow rank next hstep x = x := by
  rw [follow, hx]

private theorem follow_some {rank : S → ℕ} {next : S → Option S}
    {hstep : ∀ x y, next x = some y → rank y < rank x} {x y : S}
    (hx : next x = some y) : follow rank next hstep x = follow rank next hstep y := by
  rw [follow, hx]

private theorem follow_preserves {rank : S → ℕ} {next : S → Option S}
    {hstep : ∀ x y, next x = some y → rank y < rank x}
    (f : S → α) (hf : ∀ x y, next x = some y → f y = f x) (x : S) :
    f (follow rank next hstep x) = f x := by
  cases hx : next x with
  | none => rw [follow_none hx]
  | some y =>
    rw [follow_some hx]
    exact (follow_preserves f hf y).trans (hf x y hx)
termination_by rank x
decreasing_by exact hstep x y hx

private theorem follow_terminal {rank : S → ℕ} {next : S → Option S}
    {hstep : ∀ x y, next x = some y → rank y < rank x} (x : S) :
    next (follow rank next hstep x) = none := by
  cases hx : next x with
  | none => rwa [follow_none hx]
  | some y =>
    rw [follow_some hx]
    exact follow_terminal (hstep := hstep) y
termination_by rank x
decreasing_by exact hstep x y hx

private theorem follow_rank_le {rank : S → ℕ} {next : S → Option S}
    {hstep : ∀ x y, next x = some y → rank y < rank x} (x : S) :
    rank (follow rank next hstep x) ≤ rank x := by
  cases hx : next x with
  | none => rw [follow_none hx]
  | some y =>
    rw [follow_some hx]
    exact (follow_rank_le (hstep := hstep) y).trans (hstep x y hx).le
termination_by rank x
decreasing_by exact hstep x y hx

/-- At each time boundary, a spectator slot has at most one matching slot
on either side. The two partial maps are inverse where they are defined. -/
structure SpectatorLinks (S : Type*) where
  before : S → Option S
  after : S → Option S
  time : S → ℕ
  lastTime : ℕ
  time_le : ∀ x, time x ≤ lastTime
  inverse : ∀ x y, after x = some y ↔ before y = some x
  strictly_ordered : ∀ x y, after x = some y → time x < time y

namespace SpectatorLinks

variable (L : SpectatorLinks S)

private theorem past_decrease (x y : S) (h : L.before x = some y) :
    L.time y < L.time x := L.strictly_ordered y x ((L.inverse y x).mpr h)

private theorem future_decrease (x y : S) (h : L.after x = some y) :
    L.lastTime - L.time y < L.lastTime - L.time x := by
  have hx := L.strictly_ordered x y h
  have hy := L.time_le y
  omega

/-- Earliest slot of the spectator line through the selected slot. -/
def start (x : S) : S := follow L.time L.before L.past_decrease x

/-- Latest slot of the spectator line through the selected slot. -/
def finish (x : S) : S := follow (fun y => L.lastTime - L.time y) L.after L.future_decrease x

theorem start_terminal (x : S) : L.before (L.start x) = none :=
  follow_terminal x

theorem finish_terminal (x : S) : L.after (L.finish x) = none :=
  follow_terminal x

theorem start_time_le (x : S) : L.time (L.start x) ≤ L.time x :=
  follow_rank_le x

theorem time_le_finish (x : S) : L.time x ≤ L.time (L.finish x) := by
  have h := follow_rank_le (hstep := L.future_decrease) x
  change L.lastTime - L.time (L.finish x) ≤ L.lastTime - L.time x at h
  have hx := L.time_le x
  have hy := L.time_le (L.finish x)
  omega

theorem start_unchanged_of_no_before {x : S} (hx : L.before x = none) :
    L.start x = x := follow_none hx

theorem finish_unchanged_of_no_after {x : S} (hx : L.after x = none) :
    L.finish x = x := follow_none hx

theorem start_same_of_link {x y : S} (h : L.after x = some y) :
    L.start x = L.start y := (follow_some ((L.inverse x y).mp h)).symm

theorem finish_same_of_link {x y : S} (h : L.after x = some y) :
    L.finish x = L.finish y := follow_some h

theorem finish_of_start (x : S) : L.finish (L.start x) = L.finish x :=
  follow_preserves L.finish (fun a b h => L.finish_same_of_link ((L.inverse b a).mpr h)) x

theorem start_of_finish (x : S) : L.start (L.finish x) = L.start x :=
  follow_preserves L.start (fun _ _ h => (L.start_same_of_link h).symm) x

/-- The line carries one momentum or any other datum matched on every
successive spectator identification. -/
theorem datum_start_eq (f : S → α) (hf : ∀ x y, L.after x = some y → f y = f x)
    (x : S) : f (L.start x) = f x :=
  follow_preserves f (fun a b h => (hf b a ((L.inverse b a).mpr h)).symm) x

theorem datum_finish_eq (f : S → α) (hf : ∀ x y, L.after x = some y → f y = f x)
    (x : S) : f (L.finish x) = f x :=
  follow_preserves f hf x

/-- The two terminal slot sets are in bijection by following the matching
spectator slots through the ordered history. -/
def endpoints :
    {x : S // L.before x = none} ≃ {y : S // L.after y = none} where
  toFun x := ⟨L.finish x, L.finish_terminal x⟩
  invFun y := ⟨L.start y, L.start_terminal y⟩
  left_inv x := Subtype.ext ((L.start_of_finish x).trans (L.start_unchanged_of_no_before x.property))
  right_inv y := Subtype.ext ((L.finish_of_start y).trans (L.finish_unchanged_of_no_after y.property))

end SpectatorLinks
end QG.Scalar.Scattering
