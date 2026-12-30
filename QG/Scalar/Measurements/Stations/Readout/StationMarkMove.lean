import QG.Scalar.Measurements.Stations.Writing.StationCountMove

/-! Bounded number moves on flag-free marked columns. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition
open scoped Classical InnerProductSpace

set_option autoImplicit false

private def stationMarkedColumns {ι : Type} {H : Hilbert}
    (T : Columns H (ι → ℕ)) : Columns H (StationNumberLabel ι Empty) where
  rem := T.rem
  V p := T.V p.1
  orthogonal p q hp v z := T.orthogonal p.1 q.1 (fun h => hp (Prod.ext h (funext fun i => i.elim))) v z
  total := by
    have h : (⋃ p : StationNumberLabel ι Empty, Set.range (T.V p.1)) =
        ⋃ p : ι → ℕ, Set.range (T.V p) := by
      ext u
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨p,hp⟩ => ⟨p.1,hp⟩, fun ⟨p,hp⟩ => ⟨(p,fun _ => false),hp⟩⟩
    rw [h]
    exact T.total

/-- Move one marked number coordinate from occupation `n` to `m`. -/
def stationMarkMove {ι : Type} {H : Hilbert} (T : Columns H (ι → ℕ))
    (i : ι) (n m : ℕ) : Op H :=
  stationNumberMove (stationMarkedColumns T) i n m

theorem stationMarkMove_apply {ι : Type} {H : Hilbert} (T : Columns H (ι → ℕ))
    (i : ι) (n m : ℕ) (p : ι → ℕ) (a : T.rem.E) :
    stationMarkMove T i n m (T.V p a) = if p i = n then T.V (changeNumber p i m) a else 0 :=
  stationNumberMove_apply (stationMarkedColumns T) i n m p (fun _ => false) a

/-- The two weak ladder identities determine the full bounded marked move. -/
theorem stationMarkMove_weak {ι : Type} {H K Y : Hilbert} (T : Columns H (ι → ℕ)) (J : Split H K Y)
    (i : ι) (f : ℕ → Y.E)
    (h : ∀ (t : ℕ) (s : Bool) (n : ι → ℕ) a b,
      let g := fun m => J.pair (T.V m a) b
      ⟪stationMomentStep s (n i) true • g (changeNumber n i (n i+1)) +
        stationMomentStep s (n i) false • g (changeNumber n i (n i-1)), f t⟫_ℂ =
        ⟪g n,stationMomentStep s t true • f (t+1) + stationMomentStep s t false • f (t-1)⟫_ℂ) :
    ∀ n m t, J.left.pull (stationMarkMove T i n m) (f t) = if t = n then f m else 0 :=
  stationCountMove (stationMarkedColumns T) J i f (fun t s n _ a b => h t s n a b)

end QG.Scalar.Measurements.Stations
