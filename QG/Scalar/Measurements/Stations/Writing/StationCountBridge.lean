import QG.Scalar.Measurements.Stations.Writing.StationCountMove
import QG.Scalar.Measurements.Stations.Writing.StationNumberLocal

/-! Bounded number moves and embedded port tests from weak ladder identities. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationRows
open QG.Scalar.Records (reassociateSplit_exists)
open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationLeft_commute_of_basis from QG.Scalar.Measurements.Stations.Writing.StationNumberLocal

set_option autoImplicit false

theorem stationCountBridge {ι Key : Type} {H K K' Y : Hilbert}
    (T : Columns H (StationNumberLabel ι Key)) (J : Split H K Y) (J' : Split H K' Y)
    (i : ι) (D : Op Y)
    (h : ∀ (s : Bool) (n m : ι → ℕ) (y z : Key → Bool) a b a' b',
      let f := fun p => J.pair (T.V (p,y) a) b
      let g := fun p => J'.pair (T.V (p,z) a') b'
      ⟪stationMomentStep s (m i) true • g (changeNumber m i (m i+1)) +
        stationMomentStep s (m i) false • g (changeNumber m i (m i-1)),D (f n)⟫_ℂ =
      ⟪g m,D (stationMomentStep s (n i) true • f (changeNumber n i (n i+1)) +
        stationMomentStep s (n i) false • f (changeNumber n i (n i-1)))⟫_ℂ) :
    ∀ n m, J'.left.pull (stationNumberMove T i n m) * D =
      D * J.left.pull (stationNumberMove T i n m) := by
  intro n m
  apply onTotal (pair_left_total (stationColumns_total T) J)
  rintro ⟨⟨⟨q,y⟩,a⟩,b⟩
  let f (t : ℕ) := J.pair (T.V (changeNumber q i t,y) a) b
  have hCount := stationCountMove T J' i (fun t => D (f t)) (fun t s p z u v => by
    have hEntry := h s (changeNumber q i t) p y z a b u v
    simpa only [f, map_add, map_smul, changeNumber, Function.update_self,
      Function.update_idem] using hEntry)
  have hBase : f (q i) = J.pair (T.V (q,y) a) b := by
    simp only [f, changeNumber, Function.update_eq_self]
  change J'.left.pull (stationNumberMove T i n m) (D (J.pair (T.V (q,y) a) b)) =
    D (J.left.pull (stationNumberMove T i n m) (J.pair (T.V (q,y) a) b))
  rw [J.first, stationNumberMove_apply]
  conv_lhs => rw [← hBase, hCount n m (q i)]
  by_cases hq : q i = n
  · rw [ite_eq_left hq, ite_eq_left hq]
  · rw [ite_eq_right hq, ite_eq_right hq]
    change 0 = D (pairWith J b 0)
    simp only [map_zero]

theorem stationPortBridge {N : ℕ} {k : Scale N} {A : Layout k} {H K Y : Hilbert}
    {ρ : Type} [Fintype ρ] (T : Columns H (RegisterIndex A))
    (J : Split H K Y) (e : ρ ↪ A.Ports) (F : StationColumnFactor T (stationPortIndex A e))
    (D : Op Y) (h : ∀ j n m, Commute D (J.left.pull (stationNumberMove T (e j) n m))) :
    ∀ X, Commute D (J.left.pull (F.split.left.pull X)) := by
  obtain ⟨R, ⟨P⟩⟩ := hasSplit F.rest K
  obtain ⟨G,_,hG,_,_⟩ := reassociateSplit_exists F.split J P
  let lift (X : Op H) := J.left.pull X
  let move (j : ρ) := stationNumberMove T (e j)
  have hMul (X Y : Op H) : lift (X * Y) = lift X * lift Y :=
    (stationLeft_mul J X Y).symm
  have hOne : lift 1 = 1 := J.left.total
  have hBlock (p q : ρ → ℕ) : Commute D (lift (stationNumberBlock move p q)) := by
    rw [← stationNumberBlock_map move p q lift hOne hMul]
    unfold stationNumberBlock
    apply Commute.list_prod_right
    intro X hX
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hX
    exact h j (p j) (q j)
  let B := stationCountBasis (ρ → ℕ)
  have hUnits (q : ρ → ℕ) : Commute D (G.left.pull (outer (B q) (B 0))) := by
    rw [hG]
    change Commute D (lift (F.split.left.pull (outer (B q) (B 0))))
    rw [← stationPortBlock T e F 0 q]
    exact hBlock 0 q
  intro X
  rw [← hG]
  exact stationLeft_commute_of_basis G B 0 D hUnits X

end QG.Scalar.Measurements.Stations
