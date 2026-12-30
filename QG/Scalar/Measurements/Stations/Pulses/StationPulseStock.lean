import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Scalar.Measurements.Stations.Pulses.StationMomentStock
import QG.Scalar.Measurements.Stations.Pulses.StationMomentOrdinary
import QG.Scalar.Measurements.Stations.Pulses.StationMomentVacuum
import QG.Scalar.Measurements.Stations.Pulses.StationPortStock
import QG.Scalar.Measurements.Stations.Writing.StationFlagPrefixSchedule
import QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates

/-! The physical bare space in any normalized chart of the ordinary field. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Boson
open QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs reassociateSplit_exists)

set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {ι κ τ Key Group Slot Key' Group' Slot' : Type}
    [Fintype ι] [Fintype κ] [Fintype τ] [Fintype Key] [Fintype Group] [Fintype Slot]
    [Fintype Key'] [Fintype Group'] [Fintype Slot']
    {H K I V Y : Hilbert} {c : Constants} {x : Realized c}

/-- Expose the first register with the remaining equipment, idle and
ordinary field as its spectator. This works for either order. -/
private theorem stationStockSplit {A B : Hilbert}
    (X : Split A B K) (U : Split K I V) (R : Split H V Y) :
    ∃ (D : Hilbert) (J : Split A D Y) (p : H.E → B.E → I.E → D.E),
      (∀ a, J.left.pull a = R.right.pull (U.left.pull (X.left.pull a))) ∧
      ∀ h a b v, J.pair a (p h b v) = R.pair h (U.pair (X.pair a b) v) := by
  obtain ⟨M,⟨Z⟩⟩ := hasSplit B I
  obtain ⟨N,hN,hA,_,_⟩ := reassociateSplit_exists X U Z
  obtain ⟨D,⟨S⟩⟩ := hasSplit M H
  obtain ⟨J,hJ,hJ',_,_⟩ := reassociateSplit_exists N (swapLegs R) S
  refine ⟨D,J,fun h b v => S.pair (Z.pair b v) h,?_,?_⟩
  · intro a
    exact (hJ' a).trans (congrArg R.right.pull (hA a))
  · intro h a b v
    rw [hJ,hN]
    rfl

private theorem stationStockRegister {B : Hilbert} {α : Type} [Fintype α]
    (X : Split (StationEquipment ι Key Group Slot) B K) (U : Split K I V)
    (R : Split H V Y) (D : StationBatteryData Group Slot)
    (T : (α → ℕ) → I.E → Y.E) (e : ι → α) (he : Function.Injective e)
    (f : (α → ℕ) → H.E) (g : (α → ℕ) → B.E)
    (hf : ∀ n j k, f (changeNumber n (e j) k) = f n)
    (hg : ∀ n j k, g (changeNumber n (e j) k) = g n)
    (hT : ∀ n v, T n v = R.pair (f n) (U.pair (X.pair
      (stationEquipmentBasis ι Key Group Slot ((n ∘ e,fun _ => true),D.nominal)) (g n)) v)) :
    let C := stationEquipmentColumns ι Key Group Slot
    let E := stationMomentCore T
    ∃ (A : Hilbert) (J : Split (StationEquipment ι Key Group Slot) A Y),
      (∀ a, J.left.pull a = R.right.pull (U.left.pull (X.left.pull a))) ∧
      (∀ key : Group → Key, ∀ out : Group → Slot, ∀ v ∈ E,
        J.left.pull (stationFlagSlice C (fun _ => true)
          (ket (stationSlotPattern D key out (fun _ => true)))) v = v) ∧
      ∀ r : AxisIndex α → Module.End ℂ Y.E, StationMomentLadder T r → ∀ L : Finset ι,
        StationPortAxes C J L E r (LinearIsometryEquiv.refl ℂ _)
          (stationStockAxes (fun j : ↥L => e j.val)) := by
  intro C E
  obtain ⟨A,J,p,hJ,hp⟩ := stationStockSplit X U R
  let b (n : α → ℕ) := p (f n) (g n)
  have hb (n : α → ℕ) (j : ι) (k : ℕ) : b (changeNumber n (e j) k) = b n := by
    simp only [b,hf,hg]
  have h (n : α → ℕ) (v : I.E) :
      T n v = J.pair (stationEquipmentBasis ι Key Group Slot
        ((n ∘ e,fun _ => true),D.nominal)) (b n v) := by
    rw [hT]
    exact (hp _ _ _ _).symm
  refine ⟨A,J,hJ,fun key out => stationFlagStock D key out J T (fun n => n ∘ e) b h,?_⟩
  intro r hr L
  apply stationPortStock J C (fun _ => true) (ket D.nominal) T r hr e he b hb _ L
  intro n v
  rw [h]
  exact congrArg (fun u => J.pair u (b n v)) (stationEquipmentColumns_ket _ _).symm

/-- All bare superpositions, including arbitrary correlations with the idle.
The field and the reading equipment start in their vacuum columns. -/
def stationBareInput (x : Realized c)
    (X : Split (StationEquipment ι Key Group Slot) (StationEquipment τ Key' Group' Slot') K)
    (U : Split K I V) (R : Split x.H V Y)
    (d : Group → Slot) (e : Group' → Slot') (n : ℕ) : Set Y.E :=
  {u | ‖u‖ ≤ 1 ∧ ∃ v : (ι → Bit) → I.E, u =
    ∑ b, R.pair x.o (U.pair (X.pair (stationLetterWord (Key := Key) d n b)
      (stationEquipmentBasis τ Key' Group' Slot' ((0,fun _ => true),e))) (v b))}

/-- Both equipment splits act on the same physical stock as the field.
All initial axis and slice tests use the same number columns. -/
theorem stationPulseStockNumbers (w : Field x) (sh : Shear c) (S : Sectors x.H)
    (basis : WhiteBasis) (hx : x.θ.boundary = sh.boundary S basis)
    (X : Split (StationEquipment ι Key Group Slot) (StationEquipment τ Key' Group' Slot') K)
    (U : Split K I V) (R : Split x.H V Y)
    (D : StationBatteryData Group Slot) (D' : StationBatteryData Group' Slot')
    (f : AxisIndex κ → Amp) (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hI : ∀ i, f (i,true) = Complex.I • f (i,false)) :
    let α := ι ⊕ (κ ⊕ τ)
    let C := stationEquipmentColumns ι Key Group Slot
    let C' := stationEquipmentColumns τ Key' Group' Slot'
    let b := fun z : ι → Bit => (Sum.elim (fun i => some (z i)) (fun _ => none) : α → Option Bit)
    Function.Injective b ∧
    ∃ (T : (α → ℕ) → Iso I Y) (A A' : Hilbert)
      (J : Split (StationEquipment ι Key Group Slot) A Y)
      (J' : Split (StationEquipment τ Key' Group' Slot') A' Y),
      let E := stationMomentCore (fun n => T n)
      let idY := LinearIsometryEquiv.refl ℂ Y.E
      (∀ a, J.left.pull a = R.right.pull (U.left.pull (X.left.pull a))) ∧
      (∀ a, J'.left.pull a = R.right.pull (U.left.pull (X.right.pull a))) ∧
      (∀ m n, m ≠ n → ∀ u v, ⟪T m u,T n v⟫_ℂ = 0) ∧
      (∀ key : Group → Key, ∀ out : Group → Slot, ∀ v ∈ E,
        J.left.pull (stationFlagSlice C (fun _ => true)
          (ket (stationSlotPattern D key out (fun _ => true)))) v = v) ∧
      (∀ key : Group' → Key', ∀ out : Group' → Slot', ∀ v ∈ E,
        J'.left.pull (stationFlagSlice C' (fun _ => true)
          (ket (stationSlotPattern D' key out (fun _ => true)))) v = v) ∧
      (∀ r : AxisIndex α → Module.End ℂ Y.E, StationMomentLadder (fun n => T n) r →
        StationFieldAxes (x := x) R f E r idY (stationStockAxes (fun j => Sum.inr (.inl j))) ∧
        (∀ L : Finset ι, StationPortAxes C J L E r idY
          (stationStockAxes (fun j : ↥L => Sum.inl j.val))) ∧
        (∀ L : Finset τ, StationPortAxes C' J' L E r idY
          (stationStockAxes (fun j : ↥L => Sum.inr (.inr j.val))))) ∧
      (∀ m : ι → ℕ, ∀ v, T (Sum.elim m (fun _ => 0)) v = R.pair x.o
        (U.pair (X.pair (stationEquipmentBasis ι Key Group Slot ((m,fun _ => true),D.nominal))
          (stationEquipmentBasis τ Key' Group' Slot' ((0,fun _ => true),D'.nominal))) v)) ∧
      ∀ n u, u ∈ stationBareInput x X U R D.nominal D'.nominal n ↔
        ‖u‖ ≤ 1 ∧ ∃ v, u = stationMomentBare (fun m => T m) n b v := by
  intro α C C' b
  have hS : x.F = S.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  obtain ⟨Q,hQ⟩ := stationMomentOrdinary sh S basis hx w f hf
  obtain ⟨z,hz,hunit⟩ := stationMomentVacuum w S hS f (stationAxis_valid hf) hI Q hQ
  have hVac : Q.V 0 z = x.o := by rw [show x.o = x.F.o from x.Q.vacuum,hS]; exact hz
  obtain ⟨r₀,hr₀,hG⟩ := stationMomentCore_actions (fun n => Q.V n)
    (fun i => w.freeΦ (Real.sqrt 2 • f i)) hQ
  obtain ⟨T,hT,ho,hLetter⟩ := stationMomentStock Q z hunit X U R D.nominal D'.nominal
  let F (n : α → ℕ) := Q.V (fun j => n (.inr (.inl j))) z
  let W (n : α → ℕ) := stationEquipmentBasis ι Key Group Slot
    ((fun j => n (.inl j),fun _ => true),D.nominal)
  let B (n : α → ℕ) := stationEquipmentBasis τ Key' Group' Slot'
    ((fun j => n (.inr (.inr j)),fun _ => true),D'.nominal)
  obtain ⟨A,J,hJ,hFlag,hPort⟩ := stationStockRegister X U R D (fun n => T n) Sum.inl
    Sum.inl_injective F B (by intros; simp [F,changeNumber])
    (by intros; simp [B,changeNumber]) hT
  obtain ⟨A',J',hJ',hFlag',hPort'⟩ := stationStockRegister (swapLegs X) U R D' (fun n => T n)
    (fun j => Sum.inr (.inr j)) (by intro i j h; simpa using h) F W
    (by intros; simp [F,changeNumber]) (by intros; simp [W,changeNumber]) hT
  refine ⟨?_,T,A,A',J,J',hJ,hJ',ho,hFlag,hFlag',?_,?_,?_⟩
  · intro s t h
    exact funext fun i => Option.some.inj (congrFun h (.inl i))
  · intro r hr
    refine ⟨?_,hPort r hr,hPort' r hr⟩
    exact stationFieldStock w R Q z f (stationAxis_valid hf) r₀ hr₀
      (fun i v hv => (hG i v hv).2.1) (fun n => T n) r hr (fun j => Sum.inr (.inl j))
      (by intro i j h; simpa using h) (fun n v => U.pair (X.pair (W n) (B n)) v)
      (by intros; simp [W,B,changeNumber]) hT
  · intro m v
    rw [hT,← hVac]
    rfl
  · intro n u
    have hInput (v : (ι → Bit) → I.E) : stationMomentBare (fun m => T m) n b v =
        ∑ j, R.pair x.o (U.pair (X.pair (stationLetterWord (Key := Key) D.nominal n j)
          (stationEquipmentBasis τ Key' Group' Slot' ((0,fun _ => true),D'.nominal))) (v j)) := by
      unfold stationMomentBare
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (hLetter n j (v j)).trans (by rw [hVac])
    constructor
    · rintro ⟨hu,v,rfl⟩
      exact ⟨hu,v,(hInput v).symm⟩
    · rintro ⟨hu,v,rfl⟩
      exact ⟨hu,v,hInput v⟩

/-- The input ball is the span of all bare letter columns with arbitrary idle. -/
theorem stationPulseStock (w : Field x) (sh : Shear c) (S : Sectors x.H)
    (basis : WhiteBasis) (hx : x.θ.boundary = sh.boundary S basis)
    (X : Split (StationEquipment ι Key Group Slot) (StationEquipment τ Key' Group' Slot') K)
    (U : Split K I V) (R : Split x.H V Y)
    (D : StationBatteryData Group Slot) (D' : StationBatteryData Group' Slot')
    (f : AxisIndex κ → Amp) (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hI : ∀ i, f (i,true) = Complex.I • f (i,false)) :
    let α := ι ⊕ (κ ⊕ τ)
    let C := stationEquipmentColumns ι Key Group Slot
    let C' := stationEquipmentColumns τ Key' Group' Slot'
    let b := fun z : ι → Bit => (Sum.elim (fun i => some (z i)) (fun _ => none) : α → Option Bit)
    Function.Injective b ∧
    ∃ (T : (α → ℕ) → Iso I Y) (A A' : Hilbert)
      (J : Split (StationEquipment ι Key Group Slot) A Y)
      (J' : Split (StationEquipment τ Key' Group' Slot') A' Y),
      let E := stationMomentCore (fun n => T n)
      let idY := LinearIsometryEquiv.refl ℂ Y.E
      (∀ a, J.left.pull a = R.right.pull (U.left.pull (X.left.pull a))) ∧
      (∀ a, J'.left.pull a = R.right.pull (U.left.pull (X.right.pull a))) ∧
      (∀ m n, m ≠ n → ∀ u v, ⟪T m u,T n v⟫_ℂ = 0) ∧
      (∀ key : Group → Key, ∀ out : Group → Slot, ∀ v ∈ E,
        J.left.pull (stationFlagSlice C (fun _ => true)
          (ket (stationSlotPattern D key out (fun _ => true)))) v = v) ∧
      (∀ key : Group' → Key', ∀ out : Group' → Slot', ∀ v ∈ E,
        J'.left.pull (stationFlagSlice C' (fun _ => true)
          (ket (stationSlotPattern D' key out (fun _ => true)))) v = v) ∧
      (∀ r : AxisIndex α → Module.End ℂ Y.E, StationMomentLadder (fun n => T n) r →
        StationFieldAxes (x := x) R f E r idY (stationStockAxes (fun j => Sum.inr (.inl j))) ∧
        (∀ L : Finset ι, StationPortAxes C J L E r idY
          (stationStockAxes (fun j : ↥L => Sum.inl j.val))) ∧
        (∀ L : Finset τ, StationPortAxes C' J' L E r idY
          (stationStockAxes (fun j : ↥L => Sum.inr (.inr j.val))))) ∧
      ∀ n u, u ∈ stationBareInput x X U R D.nominal D'.nominal n ↔
        ‖u‖ ≤ 1 ∧ ∃ v, u = stationMomentBare (fun m => T m) n b v := by
  obtain ⟨hb,T,A,A',J,J',hJ,hJ',ho,hFlag,hFlag',hAxes,_,hInput⟩ :=
    stationPulseStockNumbers w sh S basis hx X U R D D' f hf hI
  exact ⟨hb,T,A,A',J,J',hJ,hJ',ho,hFlag,hFlag',hAxes,hInput⟩

end QG.Scalar.Measurements.Stations
