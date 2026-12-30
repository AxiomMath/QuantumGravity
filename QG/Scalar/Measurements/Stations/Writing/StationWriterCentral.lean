import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow
import QG.Scalar.Measurements.Stations.Writing.StationMoveTransport
import QG.Scalar.Measurements.Stations.Readout.StationReturn

/-! Commutation on the single field at the simultaneous writer date. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Canonical.StationFlags
open private stationPull_commute from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I J : Finset ι} {i j : Key} {F G : Unitary lab.H lab.H}

private theorem stationSharpCut_commute (hF : Sharp lab T R I i F)
    (hG : Sharp lab T R J j G) (hIJ : Disjoint I J) (hij : i ≠ j)
    (cap : ℕ) (B : Op lab.H)
    (hB : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      B z = if (∑ l ∈ J, a l) ≤ cap ∧ (∑ l ∈ J, b l) ≤ cap then G z else 0) :
    Commute (unitaryOp F) (unitaryOp G) ∧ Commute (unitaryOp F) B := by
  have hMask (a b : ι → ℕ) :
      maskReplace (maskReplace a b J) (maskReplace b a J) I =
      maskReplace (maskReplace a b I) (maskReplace b a I) J := by
    funext k
    by_cases hk : k ∈ I
    · simp [maskReplace,hk,Finset.disjoint_left.mp hIJ hk]
    · by_cases hl : k ∈ J <;> simp [maskReplace,hk,hl]
  have hFlag (y : Key → Bool) :
      Function.update (Function.update y j (!y j)) i (!(Function.update y j (!y j)) i) =
      Function.update (Function.update y i (!y i)) j (!(Function.update y i (!y i)) j) := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [Function.update_of_ne,hij,hij.symm]
    · by_cases hj : k = j <;> simp [Function.update_of_ne,hi,hj,hij,hij.symm]
  have hSwap : Commute (unitaryOp F) (unitaryOp G) := by
    apply onTotal (stationPairColumn_total lab.split T.toColumns R)
    rintro ⟨⟨a,b,y⟩,u,v⟩
    let z := lab.split.pair (T.V a u) (R.V (b,y) v)
    change F (G z) = G (F z)
    dsimp only [z]
    rw [hG,hF,hF,hG,hMask,hMask b a,hFlag]
  refine ⟨hSwap,?_⟩
  have hSum (a b : ι → ℕ) :
      (∑ l ∈ J, maskReplace a b I l) = ∑ l ∈ J, a l :=
    Finset.sum_congr rfl fun l hl => ite_eq_right (Finset.disjoint_right.mp hIJ hl)
  apply onTotal (stationPairColumn_total lab.split T.toColumns R)
  rintro ⟨⟨a,b,y⟩,u,v⟩
  let z := lab.split.pair (T.V a u) (R.V (b,y) v)
  have hAfter : B (F z) = if (∑ l ∈ J, a l) ≤ cap ∧ (∑ l ∈ J, b l) ≤ cap then G (F z) else 0 := by
    rw [show F z = _ from hF a b y u v, hB,hSum,hSum]
  change F (B z) = B (F z)
  rw [hAfter, show B z = _ from hB a b y u v]
  split
  · exact DFunLike.congr_fun hSwap.eq z
  · exact F.map_zero

/-- The full and cut exchanges of a group have the same pullback for
every return matching its axes, including restrictions of a larger return. -/
private theorem stationReturn_same [Fintype ι] {g : ℝ → AxisIndex ↥I → Amp}
    (D D' : Return lab T I g) {A : Op lab.H}
    (h : StationMatrixOn lab.split (g 0) (pullOp D.identify A)) :
    pullOp D.identify A = pullOp D'.identify A := by
  let U := LinearIsometryEquiv.refl ℂ x.H.E
  let V := stationPrefixIdleLift lab.split U
  have hv : unitaryOp V = 1 := (stationPrefixIdleLift_op lab.split U).trans lab.split.left.total
  have hv' : unitaryOp V.symm = 1 := by
    rw [← show (unitaryOp V).adjoint = unitaryOp V.symm from V.adjoint_eq_symm,hv]
    exact ContinuousLinearMap.adjoint_one
  have hMove := stationMoveTransport D D' h U (fun _ _ _ => rfl)
  change _ = pullOp V.symm _ at hMove
  rw [hMove]
  simp only [pullOp,LinearIsometryEquiv.symm_symm,hv,hv',one_mul,mul_one]

/-- Both returned exchanges use the same physical word of field axes
before the common wait, even with unrelated complements in the two returns. -/
theorem stationWriterCentral [Fintype ι]
    (S : History → Tangent) (z : Label) {L : ℝ} (hL : 0 < L) (t : ℝ)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis)
    (e : lab.equipment.E) (he : ‖e‖ = 1)
    (D : Return lab T I (QG.Canonical.Stations.returnedGroup w S z L t T I))
    (E : Return lab T J (QG.Canonical.Stations.returnedGroup w S z L t T J))
    (hF : Sharp lab T R I i F) (hG : Sharp lab T R J j G) (hIJ : Disjoint I J) (hij : i ≠ j)
    (cap : ℕ) (B : Op lab.H)
    (hB : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      B z = if (∑ l ∈ J, a l) ≤ cap ∧ (∑ l ∈ J, b l) ≤ cap then G z else 0)
    {K Y : Hilbert} (Q : Split lab.H K Y) (start : ℝ) :
    let W := stationWaitedExchange Q D F L start t
    let V := stationWaitedExchange Q E G L start t
    Commute (unitaryOp W) (unitaryOp V) ∧
      Commute (unitaryOp W) (stationWaitedCut Q E B L start t) := by
  intro W V
  obtain ⟨P⟩ := stationReturn_exists a sectors basis hx lab S z hL t T Finset.univ
  let group (I : Finset ι) : Return lab T I (QG.Canonical.Stations.returnedGroup w S z L t T I) :=
    ⟨P.identify,P.equipment,fun k s => P.axes (⟨k.1.val,Finset.mem_univ _⟩,k.2) s⟩
  have h₁ := stationReturn_same D (group I) (A := unitaryOp F)
    (stationCopyUncut D (stationSharp_commutes_field hF) e he)
  have h₂ := stationReturn_same E (group J) (A := unitaryOp G)
    (stationCopyUncut E (stationSharp_commutes_field hG) e he)
  have h₃ := stationReturn_same E (group J) (A := B) (stationCopySharp E hG e he cap B hB)
  have hc := stationSharpCut_commute hF hG hIJ hij cap B hB
  dsimp only [W,V]
  rw [stationWaitedExchange_op,stationWaitedExchange_op]
  unfold stationWaitedCut
  rw [h₁,h₂,h₃]
  exact ⟨stationPrefixIdle_commute Q (stationPull_commute _ (stationPull_commute P.identify hc.1)),
    stationPrefixIdle_commute Q (stationPull_commute _ (stationPull_commute P.identify hc.2))⟩

end QG.Scalar.Measurements.Stations
