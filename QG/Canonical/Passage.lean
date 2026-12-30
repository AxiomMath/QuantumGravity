import QG.Canonical.Bracket
import QG.Canonical.Spares
import QG.Canonical.ClockSlots

/-! Volume III · Follow the same translated pulse through the whole program. A terminal
observation alone cannot count the crossings. The confidence comparisons use the untested
states and the full simultaneous output. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology
namespace QG.Canonical.Timing
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {s : Program} {S t δ : ℝ} {n j : ℕ}
  {y : Means ι} {g : List (Step ι)} {l : List (ℝ × ℝ)}

/-- Before a direct load the same staging exchange delivers blank. -/
def includeBlank {α : Type} (s : Program) (land : α) (rows : List α) :=
  if s.trial = .receiver ∨ s.trial = .sender then land :: rows else rows

def commands (s : Program) (S : ℝ) (n : ℕ) :=
  includeBlank s (delivery s S n) (schedule s S n)

def actions (R : Wiring ι) (s : Program) (n : ℕ) :=
  includeBlank s (Step.transfer (R.stage s) (R.port s .entry)) (program R s n)

def due (s : Program) (S : ℝ) (n : ℕ) :=
  (commands s S n).filter (fun a => decide (a.1 ≤ terminal s S n .second))

def onTime (s : Program) (S : ℝ) (n : ℕ) (δ : ℝ) (r : List ℝ) :=
  List.Forall₂ (fun t a => |t - a.1| ≤ δ * window S n) r (due s S n)

def mesh (dates : Fin (j+1) → ℝ) (L U S : ℝ) (n : ℕ) :=
  Monotone dates ∧ dates 0 = L ∧ dates (Fin.last j) = U ∧
    (∀ i : Fin j, dates i.succ - dates i.castSucc ≤ S / (n:ℝ)^6) ∧
    j ≤ 5*n^6 + 8*n + 40

/-- Both slot faces and the two bracket marks are on the same finite
mesh. A pulse displaced by Sθ reaches the level at center − Sθ. -/
def traversed (dates : Fin (j+1) → ℝ) (S δ Δ : ℝ) (n : ℕ) (a : ℝ × ℝ) :=
  a.1 - a.2/2 ∈ Set.range dates ∧ a.1 + a.2/2 ∈ Set.range dates ∧
    ∃ l ∈ Set.range dates, ∃ r ∈ Set.range dates, Bracket S n δ a.1 l r ∧
      ∀ θ : ℝ, |θ| ≤ Δ → a.1 - S*θ ∈ Set.Icc l r

theorem singleCrossing {a : ℝ × ℝ} {dates : Fin (j+1) → ℝ} {Δ θ : ℝ}
    (h : traversed dates S δ Δ n a) (offset : |θ| ≤ Δ) :
    ∃! u, u + S*θ = a.1 ∧ |u - a.1| ≤ δ * window S n := by
  obtain ⟨_, _, l, _, r, _, bracket, shifts⟩ := h
  exact ⟨a.1 - S*θ, ⟨sub_add_cancel _ _, bracket.time_error (shifts θ offset)⟩,
    fun _ hu => eq_sub_of_add_eq hu.1⟩

/-- On each clock fibre solve the bounded time-dependent equation. The
time parameter is physical time in units of c.length, as in lowWait. -/
structure Trajectory (H : Circle D S δ y g l) where
  U : ℝ → ℝ → Unitary x.H x.H
  initial : ∀ θ, |θ| ≤ H.Δ → ∀ v, U θ (-S) v = v
  continuous : ∀ v, Continuous (fun z : ℝ × ℝ => U z.1 z.2 v)
  derivative : ∀ θ, |θ| ≤ H.Δ → ∀ a ∈ Set.Icc (-S) (4*S), ∀ v,
    HasDerivAt (fun r => U θ r v) ((-Complex.I / S) • H.B (a/S + θ) (U θ a v)) a

variable {H : Circle D S δ y g l}

/-- Fourier coefficients are added coherently. The packet and the modes
are the ones in the actual compressed operator. -/
def liftPacket {r : ℕ} (B : DialBank x r) (H : Circle D S δ y g l) (s : Preset)
    (a : ℝ) (u : ℝ → x.H.E) :=
  ∑ k : Frequency r, B.V s k
    (((4 * H.weight r : ℝ)⁻¹) •
      ∫ θ in (-H.Δ)..H.Δ, (cis (-ω k * (a/S + θ)) * H.ψ (-1+θ)) • u θ)

variable (U : StockBand A j δ)

/-- Compare columns before and after the same branch of the opening.
The comparison covers partial operations inside the slots. -/
def closeColumns (u : ℕ → Forty → x.H.E) (v : ℕ → x.H.E) :=
  (∀ i, MemLp (u i) 2 volume) ∧
  (∑' h, ∫⁻ X, ENNReal.ofReal (‖u h X - packet U.E j X • v h‖^2)) ≤ ENNReal.ofReal (δ^2)

variable {L : Pilot ι} {s₀ : Dials A L} {o : Opening A} {tag : ℤ}
  {C : Circle U.D (physicalS j) δ y g l}

def follows (P : Trajectory C) (s : Program) (τ σ : State x.H)
    (E : Compared U.D o s₀ n (physicalS j) tag t) :=
  let S := physicalS j
  let initial := fun i => pilotShift A y (σ.vec i)
  let stop := terminal s S n .second + window S n
  (∀ a ∈ Set.Icc (-S) t, closeColumns U (lowColumn U τ a)
    (fun i => liftPacket U.modes C (.inl s) a (fun θ => P.U θ a (initial i)))) ∧
  ∀ l f, ∀ a ∈ Set.Icc t stop, closeColumns U
    (fun i X => lowWait U X (a-t) (E.row l f (lowColumn U τ t i X)))
    (fun i => liftPacket U.modes C (.inl s) a (fun θ =>
      P.U θ a ((P.U θ t).symm (E.row l f (P.U θ t (initial i))))))

/-- A single confidence bound on the post-load path, including the
printed count. The pre-load checks are charged on the unmonitored
preparations. The observer chooses the requested extra date. -/
def Passage (T : Installation w ι) (s : Program) (S : ℝ) (n : ℕ) (δ Δ t : ℝ) :=
  let endTime := terminal s S n .second
  let clock := w.Φ (T.modes.q (T.pilot s 7))
  0 < S ∧ 0 < n ∧ S * Δ < δ * window S n ∧
  ∀ a ∈ Set.Icc t endTime,
    ∃ (k m : ℕ) (pre : Fin (k+1) → ℝ) (post : Fin (m+1) → ℝ),
      mesh pre (-S) t S n ∧ mesh post t endTime S n ∧ a ∈ Set.range post ∧
      (∀ b ∈ commands s S n,
        if b.1 < t then traversed pre S δ Δ n b
        else if b.1 ≤ endTime then traversed post S δ Δ n b
        else endTime + S * Δ < b.1 - b.2/2) ∧
      (∑ i, Real.sqrt (probability (T.install s) (waitMap x ((pre i+S)*c.length)
        (clock.P (confidence S n (pre i))ᶜ)))) ≤ δ ∧
      Confidence T s S n δ t post ((due s S n).map Prod.fst)

theorem Passage.crossings {T : Installation w ι} {Δ θ : ℝ} {b : ℝ × ℝ}
    (h : Passage T s S n δ Δ t) (ht : t ≤ terminal s S n .second)
    (hb : b ∈ due s S n) (hθ : |θ| ≤ Δ) :
    ∃! u, u + S*θ = b.1 ∧ |u-b.1| ≤ δ * window S n := by
  obtain ⟨_, _, _, _, _, _, _, test, _⟩ := h.2.2.2 t ⟨le_rfl,ht⟩
  obtain ⟨member, endTime⟩ := List.mem_filter.mp hb
  specialize test b member
  split at test
  · exact singleCrossing test hθ
  · rw [ite_eq_left (of_decide_eq_true endTime)] at test
    exact singleCrossing test hθ

end QG.Canonical.Timing
