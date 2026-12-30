import QG.Scalar.BlackHoles.Records.OpticalTransport.RelayChronology
import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactOpticalMatrix
import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses

/-! Pointwise positive swaps on the literal launch and read columns. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace Topology
namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t} {P : Tape} {D : Receiver t L P} {Y : Engine E}
variable {H : Harmonics} {u : t.Port} {q δ : ℝ}

private theorem occupation_sum_update {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (i : ι) (m : ℕ) :
    (∑ j, changeNumber n i m j) = (∑ j ∈ Finset.univ.erase i, n j) + m := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hh : ∑ j ∈ Finset.univ.erase i, changeNumber n i m j =
      ∑ j ∈ Finset.univ.erase i, n j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [changeNumber, (Finset.mem_erase.mp hj).1]
  rw [hh]
  simp [changeNumber]

private theorem write_write_same (r : PortOccupations t) (u : t.Port)
    (j : Fin (relays d R + 1)) (m n : ℕ) :
    (r.write u j m).write u j n = r.write u j n := by
  funext v k
  by_cases h : v = u ∧ k = j <;> simp [PortOccupations.write, h]

private theorem write_same (r : PortOccupations t) (u : t.Port)
    (j : Fin (relays d R + 1)) :
    r.write u j (r u j) = r := by
  funext v k
  by_cases h : v = u ∧ k = j
  · rcases h with ⟨rfl,rfl⟩
    simp [PortOccupations.write]
  · simp [PortOccupations.write, h]

private abbrev FlightOccupation (A : Opening x H L u q y δ) := (↥d.list × Fin A.n) → ℕ

private abbrev StockOccupation (t : Schedule F d R s₀) := Bool × Bool × PortOccupations t

private def launchLabels (A : Opening x H L u q 1 δ)
    (p : FlightOccupation A × StockOccupation t) :
    FlightOccupation A × StockOccupation t :=
  let j := Fin.last (relays d R)
  let (n,a,b,r) := p
  if (∑ i, n i) + r u j ≤ guard d R then
    (changeNumber n A.active (r u j), a, b, r.write u j (n A.active))
  else p

private theorem launchLabels_involutive (A : Opening x H L u q 1 δ) :
    Function.Involutive (launchLabels A) := by
  rintro ⟨n,a,b,r⟩
  let j := Fin.last (relays d R)
  change launchLabels A (launchLabels A (n,a,b,r)) = (n,a,b,r)
  by_cases hl : (∑ i, n i) + r u j ≤ guard d R
  · have hsum := occupation_sum_update n A.active (r u j)
    have ho : (∑ i, n i) = (∑ i ∈ Finset.univ.erase A.active, n i) + n A.active := by
      simpa [changeNumber] using occupation_sum_update n A.active (n A.active)
    have hh : (∑ i, changeNumber n A.active (r u j) i) +
        r.write u j (n A.active) u j ≤ guard d R := by
      rw [hsum, PortOccupations.write_here]
      omega
    have hstep : launchLabels A (n,a,b,r) =
        (changeNumber n A.active (r u j), a, b, r.write u j (n A.active)) := by
      simp only [launchLabels, show (∑ i, n i) + r u (Fin.last (relays d R)) ≤ guard d R
        from hl, ite_true]
      rfl
    rw [hstep]
    dsimp only [launchLabels]
    rw [ite_eq_left hh]
    simp [j, changeNumber, PortOccupations.write_here, write_write_same, write_same]
  · have hstep : launchLabels A (n,a,b,r) = (n,a,b,r) := by
      dsimp only [launchLabels]
      rw [ite_eq_right hl]
    rw [hstep, hstep]

private theorem launchLabels_fixed (A : Opening x H L u q 1 δ)
    (n : FlightOccupation A) (a b : Bool) (r : PortOccupations t) (h : guard d R < ∑ i, n i) :
    launchLabels A (n,a,b,r) = (n,a,b,r) := by
  simp only [launchLabels]
  rw [ite_eq_right (by omega)]

/-- The receiver counter exchanges the active field and guide digits on
exactly the admissible range of both the occupation and the resulting
counter. Every other block is fixed. -/
theorem receiveAll_involutive_of_cap (j cap bound others l k m : ℕ) (hm : m ≤ cap) :
    let p := receiveAll j cap bound others l k m
    receiveAll j cap bound others p.1 p.2.1 p.2.2 = (l,k,m) := by
  by_cases hg : others + l + k ≤ bound
  · by_cases hs : l + k ≤ bound ∧ j*k ≤ m+j*l ∧ m+j*l ≤ cap+j*k
    · obtain ⟨hs₁, hs₂, hs₃⟩ := hs
      have hs' : m+j*l-j*k+j*k = m+j*l := Nat.sub_add_cancel hs₂
      have hx : (m+j*l-j*k+j*k)-j*l = m := by rw [hs']; omega
      change receiveAll j cap bound others
        (receiveAll j cap bound others l k m).1
        (receiveAll j cap bound others l k m).2.1
        (receiveAll j cap bound others l k m).2.2 = _
      have hs : l + k ≤ bound ∧ j*k ≤ m+j*l ∧ m+j*l ≤ cap+j*k := ⟨hs₁,hs₂,hs₃⟩
      have hstep : receiveAll j cap bound others l k m = (k,l,m+j*l-j*k) := by
        simp only [receiveAll, ite_eq_left hg, receive, ite_eq_left hs]
      have hg' : others + k + l ≤ bound := by omega
      have hs'' : k + l ≤ bound ∧ j*l ≤ m+j*l-j*k+j*k ∧ m+j*l-j*k+j*k ≤ cap+j*l := by
        rw [hs']
        omega
      rw [hstep]
      simp only [receiveAll, ite_eq_left hg', receive, ite_eq_left hs'', hx]
    · have hstep : receiveAll j cap bound others l k m = (l,k,m) := by
        simp only [receiveAll, ite_eq_left hg, receive, ite_eq_right hs]
      change receiveAll j cap bound others
        (receiveAll j cap bound others l k m).1
        (receiveAll j cap bound others l k m).2.1
        (receiveAll j cap bound others l k m).2.2 = _
      rw [hstep, hstep]
  · have hstep : receiveAll j cap bound others l k m = (l,k,m) := by
      simp only [receiveAll, ite_eq_right hg]
    change receiveAll j cap bound others
      (receiveAll j cap bound others l k m).1
      (receiveAll j cap bound others l k m).2.1
      (receiveAll j cap bound others l k m).2.2 = _
    rw [hstep, hstep]

theorem receiveAll_counter_le (j cap bound others l k m : ℕ) (hm : m ≤ cap) :
    (receiveAll j cap bound others l k m).2.2 ≤ cap := by
  by_cases hg : others + l + k ≤ bound
  · rw [receiveAll, ite_eq_left hg]
    change (if l + k ≤ bound ∧ j*k ≤ m+j*l ∧ m+j*l ≤ cap+j*k then
      (k,l,m+j*l-j*k) else (l,k,m)).2.2 ≤ cap
    split
    · change m+j*l-j*k ≤ cap
      omega
    · exact hm
  · rw [receiveAll, ite_eq_right hg]
    exact hm

section LocalGate

variable {A K M : Hilbert} {ι : Type} {κ : Type*}

/-- Two labelled product columns are orthogonal if their field occupations
differ, with the field remainder factored out of the stock Gram kernel. -/
private theorem flightPair_inner [DecidableEq ι] (J : Split A K M) (C : ScalarModel.Columns A ι) (z : κ → K.E)
    (i j : ι × κ) (v w : C.rem.E) :
    ⟪J.pair (C.V i.1 v) (z i.2), J.pair (C.V j.1 w) (z j.2)⟫_ℂ =
      (if i.1 = j.1 then ⟪z i.2,z j.2⟫_ℂ else 0) * ⟪v,w⟫_ℂ := by
  rw [J.inner]
  by_cases h : i.1 = j.1
  · rw [← h, (C.V i.1).inner_map_map, ite_eq_left rfl, mul_comm]
  · rw [C.orthogonal _ _ h, ite_eq_right h, zero_mul, zero_mul]

private def flightPair (J : Split A K M) (C : ScalarModel.Columns A ι) (z : κ → K.E)
    (p : (ι × κ) × C.rem.E) : M.E :=
  J.pair (C.V p.1.1 p.2) (z p.1.2)

/-- Exact relative unitary, fixing the complement of the complete column
family by reflection in the orthogonal complement of the differences. -/
def relativeFlightGate (J : Split A K M) (C : ScalarModel.Columns A ι) (z : κ → K.E)
    (σ : ι × κ → ι × κ) : Unitary M M :=
  columnInvolutionUnitary (flightPair J C z) (fun p => (σ p.1, p.2))

theorem relativeFlightGate_apply [DecidableEq ι] (J : Split A K M) (C : ScalarModel.Columns A ι) (z : κ → K.E)
    (σ : ι × κ → ι × κ) (hs : Function.Involutive σ)
    (hg : ∀ i j, (if (σ i).1 = (σ j).1 then ⟪z (σ i).2,z (σ j).2⟫_ℂ else 0) =
      (if i.1 = j.1 then ⟪z i.2,z j.2⟫_ℂ else 0))
    (p : ι × κ) (v : C.rem.E) :
    relativeFlightGate J C z σ (J.pair (C.V p.1 v) (z p.2)) =
      J.pair (C.V (σ p).1 v) (z (σ p).2) := by
  apply columnInvolutionUnitary_apply (i := (p,v))
  · intro a
    exact Prod.ext (hs a.1) rfl
  · intro a b
    change ⟪J.pair (C.V (σ a.1).1 a.2) (z (σ a.1).2),
        J.pair (C.V (σ b.1).1 b.2) (z (σ b.1).2)⟫_ℂ =
      ⟪J.pair (C.V a.1.1 a.2) (z a.1.2), J.pair (C.V b.1.1 b.2) (z b.1.2)⟫_ℂ
    rw [flightPair_inner J C z, flightPair_inner J C z, hg]

theorem relativeFlightGate_involutive (J : Split A K M) (C : ScalarModel.Columns A ι)
    (z : κ → K.E) (σ : ι × κ → ι × κ) :
    Function.Involutive (relativeFlightGate J C z σ) :=
  Submodule.reflection_involutive _

end LocalGate

/-- Attach a relative gate to the actual rotor and conjugate by placement. -/
def placeFlightGate (pose : Frame E) (U : Unitary E.unsituated E.unsituated) :
    Unitary E.kit.H E.kit.H :=
  (E.placed.symm.trans
    (QG.Scalar.Integration.splitUnitary pose.tensor U (LinearIsometryEquiv.refl ℂ _))).trans E.placed

theorem placeFlightGate_apply (pose : Frame E) (U : Unitary E.unsituated E.unsituated)
    (v : x.H.E) (z : E.internal.E) (y : E.frame.body.E) :
    placeFlightGate pose U (placed E v z y) =
      E.placed (pose.tensor.pair (U (E.localFrame.pair v z)) y) := by
  simp only [placeFlightGate, placed, LinearIsometryEquiv.trans_apply, ← pose.simple,
    LinearIsometryEquiv.symm_apply_apply, QG.Scalar.Integration.splitUnitary_pair]
  rfl

theorem placeFlightGate_involutive (pose : Frame E) (U : Unitary E.unsituated E.unsituated)
    (hU : Function.Involutive U) : Function.Involutive (placeFlightGate pose U) := by
  let W := QG.Scalar.Integration.splitUnitary pose.tensor U (LinearIsometryEquiv.refl ℂ _)
  have h : W.trans W = LinearIsometryEquiv.refl ℂ _ := by
    apply unitaryOnTotal (pairTotal pose.tensor)
    rintro ⟨v,y⟩
    simp only [W, LinearIsometryEquiv.trans_apply, QG.Scalar.Integration.splitUnitary_pair]
    rw [hU v]
    rfl
  intro v
  simp only [placeFlightGate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  change E.placed (W (W (E.placed.symm v))) = v
  have hw : W (W (E.placed.symm v)) = E.placed.symm v :=
    DFunLike.congr_fun h (E.placed.symm v)
  rw [hw, E.placed.apply_symm_apply]

private abbrev LaunchStock (Z : PortBank T) := StockOccupation t × Z.spectators.E

private abbrev launchStock (Z : PortBank T) (z : LaunchStock Z) : E.internal.E :=
  Z.sector z.1.1 z.1.2.1 z.1.2.2 z.2

private def launchExchange (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (p : FlightOccupation A × LaunchStock Z) : FlightOccupation A × LaunchStock Z :=
  let c := launchLabels A (p.1,p.2.1)
  (c.1,c.2,p.2.2)

private theorem launchExchange_involutive (A : Opening x H L u q 1 δ) (Z : PortBank T) :
    Function.Involutive (launchExchange A Z) := by
  rintro ⟨n, ⟨r,z⟩⟩
  exact congrArg (fun p => (p.1,p.2,z)) (launchLabels_involutive A (n,r))

private theorem launchStocks_gram (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (i j : FlightOccupation A × LaunchStock Z) :
    (if (launchExchange A Z i).1 = (launchExchange A Z j).1 then
      ⟪launchStock Z (launchExchange A Z i).2,launchStock Z (launchExchange A Z j).2⟫_ℂ else 0) =
      (if i.1 = j.1 then ⟪launchStock Z i.2,launchStock Z j.2⟫_ℂ else 0) := by
  have hg (p p' : FlightOccupation A × LaunchStock Z) :
      (if p.1 = p'.1 then ⟪launchStock Z p.2,launchStock Z p'.2⟫_ℂ else 0) =
        if (p.1,p.2.1) = (p'.1,p'.2.1) then ⟪p.2.2,p'.2.2⟫_ℂ else 0 := by
    rcases p with ⟨n,⟨r,v⟩⟩
    rcases p' with ⟨n',⟨r',w⟩⟩
    by_cases hn : n = n'
    · subst n'
      by_cases hr : r = r'
      · subst r'
        simp [launchStock, LinearIsometry.inner_map_map]
      · rw [ite_eq_left rfl, ite_eq_right (fun h => hr (congrArg Prod.snd h))]
        exact Z.separated _ _ _ _ _ _ v w hr
    · rw [ite_eq_right hn, ite_eq_right (fun h => hn (congrArg Prod.fst h))]
  rw [hg, hg]
  have he : ((launchExchange A Z i).1,(launchExchange A Z i).2.1) =
      ((launchExchange A Z j).1,(launchExchange A Z j).2.1) ↔
      (i.1,i.2.1) = (j.1,j.2.1) := by
    change launchLabels A (i.1,i.2.1) = launchLabels A (j.1,j.2.1) ↔ _
    exact (launchLabels_involutive A).injective.eq_iff
  rw [if_congr he] <;> rfl

/-- The literal port-to-field swap at a single installed aperture. -/
def relativeLaunchGate (A : Opening x H L u q 1 δ) (Z : PortBank T) :
    Unitary E.unsituated E.unsituated :=
  relativeFlightGate E.localFrame A.frame (launchStock Z) (launchExchange A Z)

theorem relativeLaunchGate_apply (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E)
    (n : FlightOccupation A) (v : A.frame.rem.E) :
    let j := Fin.last (relays d R)
    let put := fun m s => E.localFrame.pair (A.frame.V m v) (Z.sector a b s z)
    relativeLaunchGate A Z (put n r) =
      if (∑ i, n i) + r u j ≤ guard d R then
        put (changeNumber n A.active (r u j)) (r.write u j (n A.active))
      else put n r := by
  have h := relativeFlightGate_apply E.localFrame A.frame (launchStock Z)
    (launchExchange A Z) (launchExchange_involutive A Z) (launchStocks_gram A Z)
    (n,(a,b,r),z) v
  dsimp only
  rw [relativeLaunchGate, h]
  by_cases ha : (∑ i, n i) + r u (Fin.last (relays d R)) ≤ guard d R
  · simp only [launchExchange, launchLabels, ite_eq_left ha]
  · simp only [launchExchange, launchLabels, ite_eq_right ha]

section FiniteRange

open private compactMatrix_apply from QG.Scalar.BlackHoles.Records.OpticalTransport.CompactOpticalMatrix
open private occupations occupationTotal mem_occupations occupationColumns_total
  from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift
open private pair_columns_total from QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses
open private commute_finset_sum from QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountEvolution

variable {K M : Hilbert} {ι : Type} [Fintype ι] {κ : Type*}

private def flightBlock (J : Split x.H K M) (C : ScalarModel.Columns x.H (ι → ℕ)) (v : C.rem.E)
    (U : Unitary M M) (m n : ι → ℕ) : Op K :=
  let L i := pairWith (swapLegs J) (C.V i v)
  (L m).adjoint.comp ((unitaryOp U - 1).comp (L n))

private def flightDifference (J : Split x.H K M) (C : ScalarModel.Columns x.H (ι → ℕ))
    (v : C.rem.E) (U : Unitary M M) (cap : ℕ) : Op M :=
  ∑ m ∈ occupations cap, ∑ n ∈ occupations cap,
    J.left.pull (QG.Canonical.CompactModes.matrix C m n) * J.right.pull (flightBlock J C v U m n)

private theorem flightBlock_apply (J : Split x.H K M) (C : ScalarModel.Columns x.H (ι → ℕ))
    (v : C.rem.E) (hv : ⟪v,v⟫_ℂ = 1) (U : Unitary M M)
    (n m n' : ι → ℕ) (a b : K.E)
    (h : U (J.pair (C.V n v) a) = J.pair (C.V n' v) b) :
    flightBlock J C v U m n a = (if m = n' then b else 0) - (if m = n then a else 0) := by
  have hi (k : ι → ℕ) :
      ⟪C.V m v,C.V k v⟫_ℂ = if m = k then (1 : ℂ) else 0 := by
    split
    · rename_i he
      rw [← he, (C.V m).inner_map_map, hv]
    · exact C.orthogonal _ _ ‹_› _ _
  change (pairWith (swapLegs J) (C.V m v)).adjoint (U (J.pair (C.V n v) a) -
    J.pair (C.V n v) a) = _
  rw [h, map_sub]
  change (pairWith (swapLegs J) (C.V m v)).adjoint ((swapLegs J).pair b (C.V n' v)) -
    (pairWith (swapLegs J) (C.V m v)).adjoint ((swapLegs J).pair a (C.V n v)) = _
  rw [pairWith_adjoint, pairWith_adjoint, hi, hi]
  simp only [ite_smul, one_smul, zero_smul]

private theorem flightDifference_eq (J : Split x.H K M) (C : ScalarModel.Columns x.H (ι → ℕ))
    (z : κ → K.E) (hz : Total z) (σ : (ι → ℕ) × κ → (ι → ℕ) × κ)
    (v : C.rem.E) (hv : ⟪v,v⟫_ℂ = 1) (U : Unitary M M) (cap : ℕ)
    (hu : ∀ p w, U (J.pair (C.V p.1 w) (z p.2)) = J.pair (C.V (σ p).1 w) (z (σ p).2))
    (hfix : ∀ p, p.1 ∉ occupations cap → σ p = p)
    (hcap : ∀ p, p.1 ∈ occupations cap → (σ p).1 ∈ occupations cap) :
    unitaryOp U - 1 = flightDifference J C v U cap := by
  let S := occupations (ι := ι) cap
  have he (n : ι → ℕ) (w : C.rem.E) (a : κ) :
      (unitaryOp U - 1) (J.pair (C.V n w) (z a)) =
        flightDifference J C v U cap (J.pair (C.V n w) (z a)) := by
    let p := σ (n,a)
    let B := flightBlock J C v U
    have hf (i j : ι → ℕ) :
        (J.left.pull (QG.Canonical.CompactModes.matrix C i j) * J.right.pull (B i j))
            (J.pair (C.V n w) (z a)) =
          if j = n then J.pair (C.V i w) (B i n (z a)) else 0 := by
      rw [mul_apply_eq_comp, J.second, J.first, compactMatrix_apply]
      by_cases hj : j = n
      · subst j
        simp
      · rw [ite_eq_right hj, ite_eq_right hj]
        exact map_zero (pairWith J (B i j (z a)))
    change U (J.pair (C.V n w) (z a)) - J.pair (C.V n w) (z a) = _
    rw [hu (n,a) w]
    simp only [flightDifference, sum_apply]
    change J.pair (C.V p.1 w) (z p.2) - J.pair (C.V n w) (z a) =
      ∑ i ∈ S, ∑ j ∈ S, (J.left.pull (QG.Canonical.CompactModes.matrix C i j) *
        J.right.pull (B i j)) (J.pair (C.V n w) (z a))
    simp only [hf, Finset.sum_ite_eq']
    by_cases hn : n ∈ S
    · have hp : p.1 ∈ S := hcap (n,a) hn
      have hb (i : ι → ℕ) : B i n (z a) =
          (if i = p.1 then z p.2 else 0) - (if i = n then z a else 0) :=
        flightBlock_apply J C v hv U n i p.1 (z a) (z p.2) (hu (n,a) v)
      have hsub (i : ι → ℕ) (b c : K.E) :
          J.pair (C.V i w) (b - c) = J.pair (C.V i w) b - J.pair (C.V i w) c :=
        map_sub (pairWith (swapLegs J) (C.V i w)) b c
      have hzero (i : ι → ℕ) : J.pair (C.V i w) (0 : K.E) = 0 :=
        map_zero (pairWith (swapLegs J) (C.V i w))
      simp only [ite_eq_left hn, hb, hsub, apply_ite (J.pair (C.V _ w)),
        hzero, Finset.sum_sub_distrib, Finset.sum_ite_eq', hp, ite_true]
    · have hp : p = (n,a) := hfix (n,a) hn
      rw [hp]
      simp [hn]
  apply onTotal (pair_columns_total (occupationColumns_total C) J)
  rintro ⟨⟨n,w⟩,a⟩
  let L := pairWith (swapLegs J) (C.V n w)
  have hh : (unitaryOp U - 1).comp L = (flightDifference J C v U cap).comp L :=
    onTotal hz (he n w)
  exact DFunLike.congr_fun hh a

/-- A guard-limited label permutation that preserves the stock Gram
kernel belongs to the algebra generated by the field matrix units and
all stock operators. The field remainder is unrestricted. -/
theorem relativeFlightGate_mem_generated (J : Split x.H K M)
    (C : ScalarModel.Columns x.H (ι → ℕ)) (z : κ → K.E) (hz : Total z)
    (σ : (ι → ℕ) × κ → (ι → ℕ) × κ) (hs : Function.Involutive σ)
    (hg : ∀ i j, (if (σ i).1 = (σ j).1 then ⟪z (σ i).2,z (σ j).2⟫_ℂ else 0) =
      (if i.1 = j.1 then ⟪z i.2,z j.2⟫_ℂ else 0))
    (v : C.rem.E) (hv : ⟪v,v⟫_ℂ = 1) (cap : ℕ) (region : Algebra x.H)
    (hmatrix : ∀ m n, QG.Canonical.CompactModes.matrix C m n ∈ region)
    (hfix : ∀ p, cap < ∑ i, p.1 i → σ p = p)
    (hcap : ∀ p, (∑ i, p.1 i) ≤ cap → (∑ i, (σ p).1 i) ≤ cap) :
    (1 - unitaryOp (relativeFlightGate J C z σ)) ∈
      generated (J.left.pull '' region ∪ range J.right.pull) := by
  let U := relativeFlightGate J C z σ
  have he := flightDifference_eq J C z hz σ v hv U cap
    (relativeFlightGate_apply J C z σ hs hg)
    (fun p hp => hfix p (lt_of_not_ge (mt (mem_occupations cap p.1).mpr hp)))
    (fun p hp => (mem_occupations cap _).mpr (hcap p ((mem_occupations cap p.1).mp hp)))
  have he' : 1 - unitaryOp U = -flightDifference J C v U cap := by
    rw [← he, neg_sub]
  rw [he']
  intro B hB
  apply Commute.neg_left
  apply Commute.symm
  apply commute_finset_sum
  intro m _
  apply commute_finset_sum
  intro n _
  exact (hB _ (Or.inl (Or.inl ⟨_, hmatrix m n, rfl⟩))).mul_right
    (hB _ (Or.inl (Or.inr ⟨_, rfl⟩)))

end FiniteRange

private abbrev ReceiveCore (ι : Type) (cap : ℕ) := (ι → ℕ) × ℕ × Fin (cap+1)

private def readCore {ι : Type} [Fintype ι] [DecidableEq ι] (active : ι)
    (freq cap guard tail : ℕ) (p : ReceiveCore ι cap) : ReceiveCore ι cap :=
  let r := receiveAll freq cap guard (tail + ∑ i ∈ Finset.univ.erase active, p.1 i)
    (p.1 active) p.2.1 p.2.2.val
  (changeNumber p.1 active r.1, r.2.1,
    ⟨r.2.2, Nat.lt_succ_of_le (receiveAll_counter_le _ _ _ _ _ _ _ (Nat.lt_succ_iff.mp p.2.2.isLt))⟩)

private theorem readCore_involutive {ι : Type} [Fintype ι] [DecidableEq ι] (active : ι)
    (freq cap guard tail : ℕ) : Function.Involutive (readCore active freq cap guard tail) := by
  rintro ⟨n,k,m⟩
  let other := tail + ∑ i ∈ Finset.univ.erase active, n i
  let r := receiveAll freq cap guard other (n active) k m.val
  have hother : tail + ∑ i ∈ Finset.univ.erase active, changeNumber n active r.1 i = other := by
    unfold other
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by
      simp [changeNumber, (Finset.mem_erase.mp hi).1])
  let r' := receiveAll freq cap guard
    (tail + ∑ i ∈ Finset.univ.erase active, changeNumber n active r.1 i)
    (changeNumber n active r.1 active) r.2.1 r.2.2
  have hr' : r' = (n active,k,m.val) := by
    unfold r'
    rw [hother, show changeNumber n active r.1 active = r.1 by simp [changeNumber]]
    exact receiveAll_involutive_of_cap _ _ _ _ _ _ _ (Nat.lt_succ_iff.mp m.isLt)
  change
    (changeNumber (changeNumber n active r.1) active r'.1, r'.2.1,
      (⟨r'.2.2, _⟩ : Fin (cap+1))) = (n,k,m)
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · change changeNumber (changeNumber n active r.1) active r'.1 = n
    rw [hr']
    simp [changeNumber, Function.update_idem]
  · exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hr'
  · exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hr'

private theorem readCore_fixed {ι : Type} [Fintype ι] [DecidableEq ι] (active : ι)
    (freq cap guard tail : ℕ) (p : ReceiveCore ι cap) (h : guard < ∑ i, p.1 i) :
    readCore active freq cap guard tail p = p := by
  rcases p with ⟨n,k,m⟩
  have hn : (∑ i ∈ Finset.univ.erase active, n i) + n active = ∑ i, n i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hhigh : guard < tail + (∑ i ∈ Finset.univ.erase active, n i) + n active + k := by
    change guard < ∑ i, n i at h
    omega
  simp only [readCore, overflow hhigh]
  exact Prod.ext (by simp [changeNumber]) (Prod.ext rfl (Fin.ext rfl))

private theorem readCore_cap {ι : Type} [Fintype ι] [DecidableEq ι] (active : ι)
    (freq cap guard tail : ℕ) (p : ReceiveCore ι cap) (h : (∑ i, p.1 i) ≤ guard) :
    (∑ i, (readCore active freq cap guard tail p).1 i) ≤ guard := by
  rcases p with ⟨n,k,m⟩
  let other := tail + ∑ i ∈ Finset.univ.erase active, n i
  have hn : (∑ i ∈ Finset.univ.erase active, n i) + n active = ∑ i, n i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  change (∑ i, changeNumber n active (receiveAll freq cap guard other (n active) k m.val).1 i)
    ≤ guard
  rw [occupation_sum_update]
  unfold receiveAll
  by_cases hg : other + n active + k ≤ guard
  · rw [ite_eq_left hg]
    change (∑ i ∈ Finset.univ.erase active, n i) +
      (if n active + k ≤ guard ∧ freq*k ≤ m.val+freq*n active ∧
        m.val+freq*n active ≤ cap+freq*k then (k,n active,m.val+freq*n active-freq*k)
        else (n active,k,m.val)).1 ≤ guard
    split
    · change (∑ i ∈ Finset.univ.erase active, n i) + k ≤ guard
      dsimp only [other] at hg
      omega
    · exact hn.trans_le h
  · rw [ite_eq_right hg]
    exact hn.trans_le h

section ReadGate

variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
variable {guide : ℕ → U.guides.E}
variable (J : Registers Z U counter digit) (G : Guide U u q guide)

private structure ReadStock where
  tag : StockOccupation t
  active : ℕ
  count : Fin (s₀+1)
  tail : ℕ
  restGuide : G.rem.E
  eigen : G.remainder tail restGuide = restGuide
  restStock : J.rest.E

private def readStock (p : ReadStock J G) : E.internal.E :=
  Z.sector p.tag.1 p.tag.2.1 p.tag.2.2
    (J.slots.V p.count (J.split.pair (G.V p.active p.restGuide) p.restStock))

private theorem guide_remainders_orthogonal (j k : ℕ) (hjk : j ≠ k)
    (v w : G.rem.E) (hv : G.remainder j v = v) (hw : G.remainder k w = w) :
    ⟪v,w⟫_ℂ = 0 := by
  let S := U.number u
  have hp : S.P {(j : ℝ)} (G.V 0 v) = G.V 0 v := by simpa only [zero_add, hv] using G.whole j 0 v
  have hq : S.P {(k : ℝ)} (G.V 0 w) = G.V 0 w := by simpa only [zero_add, hw] using G.whole k 0 w
  have hempty : S.P ∅ = 0 := by
    ext a
    have hmass := S.mass a ∅ MeasurableSet.empty
    simp only [Measure.real, measure_empty, ENNReal.toReal_zero] at hmass
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hmass.symm)
  have hij : ({(j : ℝ)} : Set ℝ) ∩ {(k : ℝ)} = ∅ :=
    (Set.disjoint_singleton.mpr (by exact_mod_cast hjk)).inter_eq
  have hproj : S.P {(j : ℝ)} * S.P {(k : ℝ)} = 0 := by
    rw [← S.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), hij, hempty]
  have hz : S.P {(j : ℝ)} (G.V 0 w) = 0 := by
    calc
      _ = (S.P {(j : ℝ)} * S.P {(k : ℝ)}) (G.V 0 w) := by rw [mul_apply_eq_comp, hq]
      _ = 0 := by rw [hproj, zero_apply]
  rw [← (G.V 0).inner_map_map, ← hp, ← ContinuousLinearMap.adjoint_inner_right,
    (S.symm _ (measurableSet_singleton _)).adjoint_eq, hz, inner_zero_right]

private def readExchange (A : Opening x H L u q 4 δ)
    (p : FlightOccupation A × ReadStock J G) : FlightOccupation A × ReadStock J G :=
  let r := readCore A.active (t.freq u) s₀ (guard d R) p.2.tail (p.1,p.2.active,p.2.count)
  (r.1,{p.2 with active := r.2.1, count := r.2.2})

private theorem readExchange_involutive (A : Opening x H L u q 4 δ) :
    Function.Involutive (readExchange J G A) := by
  rintro ⟨n,⟨tag,k,m,j,h,he,z⟩⟩
  exact congrArg (fun p => (p.1, (⟨tag,p.2.1,p.2.2,j,h,he,z⟩ : ReadStock J G)))
    (readCore_involutive A.active (t.freq u) s₀ (guard d R) j (n,k,m))

private abbrev readTag (p : ReadStock J G) := (p.tag,p.tail,p.active,p.count)

private theorem readStock_gram (p p' : ReadStock J G) :
    ⟪readStock J G p,readStock J G p'⟫_ℂ =
      if readTag J G p = readTag J G p' then
        ⟪p.restGuide,p'.restGuide⟫_ℂ * ⟪p.restStock,p'.restStock⟫_ℂ else 0 := by
  rcases p with ⟨a,k,m,j,v,hv,w⟩
  rcases p' with ⟨a',k',m',j',v',hv',w'⟩
  by_cases ha : a = a'
  · subst a'
    simp only [readStock, LinearIsometry.inner_map_map]
    by_cases hm : m = m'
    · subst m'
      rw [J.slots.V m |>.inner_map_map, J.split.inner]
      by_cases hk : k = k'
      · subst k'
        rw [LinearIsometry.inner_map_map]
        by_cases hj : j = j'
        · subst j'
          rw [ite_eq_left rfl]
        · rw [guide_remainders_orthogonal G j j' hj v v' hv hv', zero_mul,
            ite_eq_right (fun h => hj (congrArg (fun z => z.2.1) h))]
      · rw [G.orthogonal _ _ hk, zero_mul,
          ite_eq_right (fun h => hk (congrArg (fun z => z.2.2.1) h))]
    · rw [J.slots.orthogonal _ _ hm,
        ite_eq_right (fun h => hm (congrArg (fun z => z.2.2.2) h))]
  · rw [ite_eq_right (fun h => ha (congrArg Prod.fst h))]
    exact Z.separated _ _ _ _ _ _ _ _ ha

private theorem read_gram (A : Opening x H L u q 4 δ) (p p' : FlightOccupation A × ReadStock J G) :
    (if (readExchange J G A p).1 = (readExchange J G A p').1 then
      ⟪readStock J G (readExchange J G A p).2,readStock J G (readExchange J G A p').2⟫_ℂ
      else 0) =
    (if p.1 = p'.1 then ⟪readStock J G p.2,readStock J G p'.2⟫_ℂ else 0) := by
  let key (p : FlightOccupation A × ReadStock J G) :=
    (p.2.tag,p.2.tail,p.1,p.2.active,p.2.count)
  have he (p : FlightOccupation A × ReadStock J G) :
      key (readExchange J G A p) =
        (p.2.tag,p.2.tail,readCore A.active (t.freq u) s₀ (guard d R) p.2.tail
          (p.1,p.2.active,p.2.count)) := rfl
  have hkey : key (readExchange J G A p) = key (readExchange J G A p') ↔ key p = key p' := by
    rw [he, he]
    constructor
    · intro h
      have ha := congrArg Prod.fst h
      have hj := congrArg (fun z => z.2.1) h
      have hcore := congrArg (fun z => z.2.2) h
      change p.2.tail = p'.2.tail at hj
      dsimp only at hcore
      rw [← hj] at hcore
      have hc := (readCore_involutive A.active (t.freq u) s₀ (guard d R) p.2.tail).injective hcore
      exact Prod.ext ha (Prod.ext hj hc)
    · intro h
      change (p.2.tag,p.2.tail,p.1,p.2.active,p.2.count) =
        (p'.2.tag,p'.2.tail,p'.1,p'.2.active,p'.2.count) at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
      rw [h₁,h₂,h₃,h₄,h₅]
  have hform (p p' : FlightOccupation A × ReadStock J G) :
      (if p.1 = p'.1 then ⟪readStock J G p.2, readStock J G p'.2⟫_ℂ else 0) =
        if key p = key p' then ⟪p.2.restGuide,p'.2.restGuide⟫_ℂ *
          ⟪p.2.restStock,p'.2.restStock⟫_ℂ else 0 := by
    rw [readStock_gram]
    rw [← ite_and]
    exact if_congr (by simp only [key, readTag, Prod.mk.injEq]; tauto) rfl rfl
  rw [hform, hform]
  rw [if_congr hkey] <;> rfl

/-- Exact relative action of the active guide exchange with the counter,
including every orthogonal remainder sector used by the full guard. -/
def relativeReadGate (A : Opening x H L u q 4 δ) : Unitary E.unsituated E.unsituated :=
  relativeFlightGate E.localFrame A.frame (readStock J G) (readExchange J G A)

theorem relativeReadGate_apply (A : Opening x H L u q 4 δ)
    (a b : Bool) (r : PortOccupations t) (z : J.rest.E)
    (n : FlightOccupation A) (v : A.frame.rem.E) (k : ℕ) (m : Fin (s₀+1))
    (h : G.rem.E) (j : ℕ) (hj : G.remainder j h = h) :
    let put := fun e l p => E.localFrame.pair (A.frame.V e v)
      (Z.sector a b r (J.slots.V p (J.split.pair (G.V l h) z)))
    let s := receiveAll (t.freq u) s₀ (guard d R) (j + ∑ i ∈ Finset.univ.erase A.active, n i)
      (n A.active) k m.val
    ∃ p : Fin (s₀+1), p.val = s.2.2 ∧
      relativeReadGate J G A (put n k m) = put (changeNumber n A.active s.1) s.2.1 p := by
  let s := readCore A.active (t.freq u) s₀ (guard d R) j (n,k,m)
  refine ⟨s.2.2, rfl, ?_⟩
  exact relativeFlightGate_apply E.localFrame A.frame (readStock J G)
    (readExchange J G A) (readExchange_involutive J G A) (read_gram J G A)
    (n,⟨(a,b,r),k,m,j,h,hj,z⟩) v

private theorem launchStock_total (Z : PortBank T)
    (hZ : Dense (Submodule.span ℂ (⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r)) : Set E.internal.E)) :
    Total (launchStock Z) := by
  apply (totalSpan _).mpr
  have he : Set.range (launchStock Z) = ⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r) := by
    ext v
    simp only [launchStock, LaunchStock, StockOccupation, Set.mem_range, Set.mem_iUnion, Prod.exists]
  rw [he]
  exact hZ

open private iso_columns_total from QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses

private theorem map_mem_of_total {K M : Hilbert} {ι : Type*} {v : ι → K.E} (hv : Total v)
    (S : Submodule ℂ M.E) (hS : IsClosed (S : Set M.E)) (A : K.E →L[ℂ] M.E)
    (hA : ∀ i, A (v i) ∈ S) (w : K.E) : A w ∈ S := by
  have hspan : Submodule.span ℂ (Set.range v) ≤ S.comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hA i
  exact (closure_minimal hspan (hS.preimage A.continuous)) ((totalSpan _).mp hv w)

private theorem readStock_total : Total (readStock J G) := by
  apply (totalSpan _).mpr
  let S := Submodule.span ℂ (Set.range (readStock J G))
  let K := S.topologicalClosure
  change Dense (S : Set E.internal.E)
  apply Dense.of_closure
  apply ((totalSpan _).mp (launchStock_total Z J.total)).mono
  change _ ≤ K
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨a,b,r⟩,v⟩,rfl⟩
  let B := (Z.sector a b r).toContinuousLinearMap
  change B v ∈ K
  have hK : IsClosed (K : Set E.internal.E) := isClosed_closure
  apply map_mem_of_total (iso_columns_total J.slots.V J.slots.total) K hK B _ v
  rintro ⟨m,w⟩
  let B' := B.comp (J.slots.V m).toContinuousLinearMap
  change B' w ∈ K
  apply map_mem_of_total (pairTotal J.split) K hK B' _ w
  rintro ⟨g,z⟩
  let B'' := B'.comp (pairWith J.split z)
  change B'' g ∈ K
  apply map_mem_of_total (iso_columns_total G.V G.total) K hK B'' _ g
  rintro ⟨k,h⟩
  let A := B''.comp (G.V k).toContinuousLinearMap
  change A h ∈ K
  apply hK.mem_of_tendsto (A.hasSum (G.complete h))
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro j _
  have hj : G.remainder j (G.remainder j h) = G.remainder j h := by
    let P := (U.number u).P {((0 + j : ℕ) : ℝ)}
    have hP : P * P = P := by
      dsimp only [P]
      rw [← (U.number u).inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
    have hh := DFunLike.congr_fun hP (G.V 0 h)
    change P (P (G.V 0 h)) = P (G.V 0 h) at hh
    dsimp only [P] at hh
    rw [G.whole, G.whole] at hh
    exact (G.V 0).injective hh
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self (f := readStock J G) ⟨(a,b,r),k,m,j,G.remainder j h,hj,z⟩))

end ReadGate

private theorem installedRemainder_unit {ι : Type} [Fintype ι] {axis : ι → Amp}
    {region : Algebra x.H} {C : QG.Canonical.CompactModes.Control x δ}
    {A : ScalarModel.Columns x.H (ι → ℕ)} (hA : QG.Canonical.CompactModes.Installed C axis region A) :
    ∃ v : A.rem.E, ⟪v,v⟫_ℂ = 1 := by
  obtain ⟨v,hv⟩ := hA.vacuum
  refine ⟨v, ?_⟩
  have hn : ‖v‖ = 1 := by
    rw [← (A.V 0).norm_map, hv, C.put.norm_map, ← x.Q.vacuum]
    exact QG.Cutoffs.vacuumNorm x.D
  rw [inner_self_eq_norm_sq_to_K, hn]
  norm_num

private theorem launchExchange_cap (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (p : FlightOccupation A × LaunchStock Z) (h : (∑ i, p.1 i) ≤ guard d R) :
    (∑ i, (launchExchange A Z p).1 i) ≤ guard d R := by
  rcases p with ⟨n,⟨⟨a,b,r⟩,v⟩⟩
  by_cases hg : (∑ i, n i) + r u (Fin.last (relays d R)) ≤ guard d R
  · dsimp only [launchExchange, launchLabels]
    rw [ite_eq_left hg, occupation_sum_update]
    have hn := Finset.sum_erase_add Finset.univ n (Finset.mem_univ A.active)
    omega
  · dsimp only [launchExchange, launchLabels]
    rw [ite_eq_right hg]
    exact h

/-- The relative launch logarithm lies in the installed sending annulus
and the full internal stock algebra. -/
theorem relativeLaunchGate_local (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (hZ : Dense (Submodule.span ℂ (⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r)) : Set E.internal.E)) :
    1 - unitaryOp (relativeLaunchGate A Z) ∈ generated (E.localFrame.left.pull ''
      supportedLabels x {p | (1-0.3)*Lw d R*c.length ≤ ‖p‖ ∧ ‖p‖ ≤ (1+0.3)*Lw d R*c.length} ∪
        Set.range E.localFrame.right.pull) := by
  obtain ⟨v,hv⟩ := installedRemainder_unit A.installed
  refine relativeFlightGate_mem_generated E.localFrame A.frame (launchStock Z) (launchStock_total Z hZ)
    (launchExchange A Z) (launchExchange_involutive A Z) (launchStocks_gram A Z) v hv
    (guard d R) _ A.installed.localized ?_ (launchExchange_cap A Z)
  rintro ⟨n,⟨⟨a,b,r⟩,z⟩⟩ hn
  change (∑ i, n i) > guard d R at hn
  exact congrArg (fun p => (p.1,p.2,z)) (launchLabels_fixed A n a b r hn)

/-- The whole guarded receive logarithm lies in the installed receiving
annulus and the full internal stock algebra. -/
theorem relativeReadGate_local {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other}
    {digit : ℕ → U.other.E} {guide : ℕ → U.guides.E}
    (J : Registers Z U counter digit) (G : Guide U u q guide) (A : Opening x H L u q 4 δ) :
    1 - unitaryOp (relativeReadGate J G A) ∈ generated (E.localFrame.left.pull ''
      supportedLabels x {p | (4-0.3)*Lw d R*c.length ≤ ‖p‖ ∧ ‖p‖ ≤ (4+0.3)*Lw d R*c.length} ∪
        Set.range E.localFrame.right.pull) := by
  obtain ⟨v,hv⟩ := installedRemainder_unit A.installed
  refine relativeFlightGate_mem_generated E.localFrame A.frame (readStock J G) (readStock_total J G)
    (readExchange J G A) (readExchange_involutive J G A) (read_gram J G A) v hv
    (guard d R) _ A.installed.localized ?_ ?_
  · rintro ⟨n,⟨a,k,m,j,h,hj,z⟩⟩ hn
    exact congrArg (fun p => (p.1, (⟨a,p.2.1,p.2.2,j,h,hj,z⟩ : ReadStock J G)))
      (readCore_fixed A.active (t.freq u) s₀ (guard d R) j (n,k,m) hn)
  · intro p hp
    exact readCore_cap A.active (t.freq u) s₀ (guard d R) p.2.tail (p.1,p.2.active,p.2.count) hp

end QG.Scalar.Records
