import QG.Scalar.Fields.Operators.Ladders
import QG.Scalar.Fields.Operators.MixedShift
import QG.Scalar.Fields.Operators.HighField

/-! One occupation basis for corrected physical modes and ordinary high packets. -/

noncomputable section
namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
  (hx : x.θ.boundary = a.boundary S b) (w : Field x)

include hx

theorem ladderGraphs {α β : Type} [Fintype α] [Fintype β] {χ : ℝ → ℝ}
    (hχ : ∀ t, lowEdge x ≤ t → χ t = 0) {q p q₀ p₀ : α → Amp}
    (hl : Shift q p) (hs : sameSpan q p (cutAmp c χ ∘ q₀) (cutAmp c χ ∘ p₀))
    (f : β → Amp) (hf : ∀ i, Annular (f i)) (hn : ∀ i, pairAmp (f i) (f i) = 1)
    (hh : ∀ i k, k ∈ tsupport (f i) → lowEdge x ≤ c.length * ‖k‖)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))) :
    ∃ T : Columns x.H ((α ⊕ β) → ℕ),
      (∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (w.Φ (q i)) (w.Φ (p i)) (.inl i)) ∧
      ∀ i, ladderAt T x.J.symm (w.freeΦ (modeQ (f i))) (w.freeΦ (modeP (f i))) (.inr i) := by
  have h := mixed_shift x hχ hl hs f hf hn hh hd
  obtain ⟨T,ht⟩ := physical_ladders a S b hx w h
  refine ⟨T, fun i => ht (.inl i), fun i => ?_⟩
  exact (high_ladderAt a S b hx w (hf i).1 (highFieldSupport_of_tsupport x (hh i)) T
    (.inr i)).mp (ht (.inr i))

open ScalarModel.Lab Canonical.Timing

omit hx in
theorem preset_finite : Finite Preset := by
  let t : Trial → Fin 4
    | .long => 0
    | .sender => 1
    | .receiver => 2
    | .writer => 3
  have ht : Function.Injective t := by intro i j; cases i <;> cases j <;> decide
  let _ : Finite Trial := Finite.of_injective t ht
  let p (i : Program) := (i.through,i.early,i.trial,i.coherent,i.basis,i.writer,i.accept)
  have hp : Function.Injective p := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩
    simp [p]
  let _ : Finite Program := Finite.of_injective p hp
  let f : CheckPort → Bool ⊕ Bool ⊕ Bool
    | .paired => .inl false
    | .standby => .inl true
    | .record k => .inr (.inl k)
    | .memory k => .inr (.inr k)
  have hf : Function.Injective f := by intro i j; cases i <;> cases j <;> simp [f]
  let _ : Finite CheckPort := Finite.of_injective f hf
  let g (i : Check) := (i.site,i.port,i.second)
  have hg : Function.Injective g := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp [g]
  let _ : Finite Check := Finite.of_injective g hg
  infer_instance

/-- Install the actual frame from the classical corrected and packet data alone. -/
theorem installedFrame {ι : Type} [Fintype ι] {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ}
    (U : Canonical.Timing.StockBand A j ε) (F : Canonical.Spares.Frame U.D m)
    {χ : ℝ → ℝ} (cutoff : (∀ n : ℕ, ContDiff ℝ n χ) ∧ (∀ t, χ t ∈ Set.Icc 0 1) ∧
      (∀ t, t ≤ lowEdge x / 2 → χ t = 1) ∧ (∀ t, lowEdge x ≤ t → χ t = 0))
    {q p : (ι ⊕ Fin m) → Amp} {clock : Clock U.r → Amp}
    (species : ∀ i,
      ((ScalarOnly (F.q i) ∧ ScalarOnly (F.p i)) → ScalarOnly (q i) ∧ ScalarOnly (p i)) ∧
      ((TensorOnly (F.q i) ∧ TensorOnly (F.p i)) → TensorOnly (q i) ∧ TensorOnly (p i)))
    (clockSpecies : ∀ i, TensorOnly (clock i))
    (skew : Shift (Sum.elim q (modeQ ∘ clock)) (Sum.elim p (modeP ∘ clock)))
    (corrected : sameSpan (Sum.elim q (modeQ ∘ clock)) (Sum.elim p (modeP ∘ clock))
      (cutAmp c χ ∘ Sum.elim F.q (modeQ ∘ clockAmp U.modes))
      (cutAmp c χ ∘ Sum.elim F.p (modeP ∘ clockAmp U.modes)))
    (working : ∀ i k, k ≤ order →
      let dq := pricedAmp c k (q i - F.q i)
      let dp := pricedAmp c k (p i - F.p i)
      Amplitude dq ∧ Amplitude dp ∧ normAmp dq + normAmp dp ≤ ε)
    (clocks : ∀ i k, k ≤ order →
      let df := pricedAmp c k (clock i - clockAmp U.modes i)
      Amplitude df ∧ normAmp df ≤ ε)
    (packets : ∀ i,
      let f := packetAmp c U.E j i
      Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
        lowEdge x ≤ c.length * ‖k‖ ∧
        |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧ 0 < side i * k 2)
    (distinct : ∀ i l, i ≠ l →
      Disjoint (tsupport (packetAmp c U.E j i)) (tsupport (packetAmp c U.E j l))) :
    ∃ P : Frame U F order, P.χ = χ ∧ P.q = q ∧ P.p = p ∧ P.clock = clock := by
  let _ : Finite Preset := preset_finite
  let _ : Fintype (Clock U.r) := Fintype.ofFinite _
  obtain ⟨T,hl,hh⟩ := ladderGraphs a S b hx w cutoff.2.2.2 skew corrected (packetAmp c U.E j)
    (fun i => (packets i).1) (fun i => (packets i).2.1)
    (fun i k hk => ((packets i).2.2 k hk).1) distinct
  exact ⟨⟨T,χ,cutoff,q,p,clock,species,clockSpecies,skew,corrected,working,clocks,
    packets,distinct,hl,hh⟩,rfl,rfl,rfl,rfl⟩

end QG.Scalar.Fields
