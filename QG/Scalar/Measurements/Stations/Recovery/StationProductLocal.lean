import QG.Scalar.Measurements.Stations.Recovery.StationProductSplit
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! A single logical matrix unit acts on only its selected number band. -/

noncomputable section
open scoped Classical InnerProductSpace BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open QG.Scalar.Records (pairWith_adjoint)

set_option autoImplicit false

theorem stationProductLocal {α β γ ι δ : Type} [Fintype α] [Fintype ι]
    [Countable β] [Countable γ] [Countable δ] {n : ℕ}
    (e : ι ≃ (Fin n → α)) (f : γ ≃ (Fin n → β))
    (B : HilbertBasis (α × ℕ) ℂ (StationCountRegister β).E)
    (J : Split (Register ι) (StationCountRegister (Fin n → ℕ)) (StationCountRegister γ))
    (hJ : ∀ i m y, ⟪stationCountBasis γ y, J.pair (ket i) (stationCountBasis _ m)⟫_ℂ =
      ∏ j, ⟪stationCountBasis β (f y j), B (e i j, m j)⟫_ℂ)
    (j : Fin n) (s : γ ≃ β × δ) (hs : ∀ y, (s y).1 = f y j)
    (hs' : ∀ y z, (s y).2 = (s z).2 ↔ ∀ r, r ≠ j → f y r = f z r)
    (a b : α) (Y : Op (Register ι))
    (hY : ∀ i, Y (ket i) = if e i j = b then ket (e.symm (Function.update (e i) j a)) else 0)
    (X : Op (StationCountRegister β))
    (hX : ∀ i m, X (B (i,m)) = if i = b then B (a,m) else 0) :
    ∀ y z, ⟪stationCountBasis γ y, J.left.pull Y (stationCountBasis _ z)⟫_ℂ =
      if (s y).2 = (s z).2 then
        ⟪stationCountBasis β (f y j), X (stationCountBasis β (f z j))⟫_ℂ else 0 := by
  intro y z
  let A := stationCountBasis β
  let C := stationCountBasis δ
  let G := stationCountBasis γ
  let M := stationCountBasis (Fin n → ℕ)
  let P := stationBasisSplit A C G s.symm
  let W (i : ι) (m : Fin n → ℕ) := J.pair (ket i) (M m)
  let slice (d : δ) := (pairWith P (C d)).adjoint
  let other (i : ι) (m : Fin n → ℕ) (d : δ) :=
    ∏ r ∈ Finset.univ.erase j, ⟪A (f (s.symm ((s y).1,d)) r), B (e i r,m r)⟫_ℂ
  have hPair (q : γ) : P.pair (A (s q).1) (C (s q).2) = G q := by
    rw [stationBasisSplit_pair, Prod.eta, s.symm_apply_apply]
  have hSlice (i : ι) (m : Fin n → ℕ) (d : δ) :
      slice d (W i m) = other i m d • B (e i j,m j) := by
    apply eqByTotal (basisTotal A)
    intro t
    change ⟪A t,(pairWith P (C d)).adjoint (W i m)⟫_ℂ =
      ⟪A t,other i m d • B (e i j,m j)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪P.pair (A t) (C d),W i m⟫_ℂ = _
    rw [stationBasisSplit_pair, show W i m = J.pair (ket i) (stationCountBasis _ m) from rfl,
      hJ, inner_smul_right, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    have ht : f (s.symm (t,d)) j = t := by
      rw [← hs, s.apply_symm_apply]
    rw [ht]
    congr 1
    apply Finset.prod_congr rfl
    intro r hr
    have he : (s (s.symm (t,d))).2 = (s (s.symm ((s y).1,d))).2 := by
      simp only [s.apply_symm_apply]
    rw [(hs' _ _).mp he r (Finset.mem_erase.mp hr).1]
  have hPull (d : δ) : (slice d).comp (P.left.pull X) = X.comp (slice d) := by
    apply onTotal (pairTotal P)
    rintro ⟨u,v⟩
    change (pairWith P (C d)).adjoint (P.left.pull X (P.pair u v)) =
      X ((pairWith P (C d)).adjoint (P.pair u v))
    rw [P.first, pairWith_adjoint P (X u) v (C d), pairWith_adjoint P u v (C d), map_smul]
  have hOp : J.left.pull Y = P.left.pull X := by
    apply onTotal (pair_total_of_total J (basisTotal (stationRegisterBasis ι)) (basisTotal M))
    rintro ⟨i,m⟩
    change J.left.pull Y (J.pair (stationRegisterBasis ι i) (M m)) =
      P.left.pull X (J.pair (stationRegisterBasis ι i) (M m))
    rw [stationRegisterBasis_ket, J.first, hY]
    apply eqByTotal (basisTotal G)
    intro q
    let d := (s q).2
    have hTest (v : (StationCountRegister γ).E) :
        ⟪G q,v⟫_ℂ = ⟪A (s q).1,slice d v⟫_ℂ := by
      rw [← hPair q]
      exact ((pairWith P (C d)).adjoint_inner_right (A (s q).1) v).symm
    simp only [hTest]
    change ⟪A (s q).1,slice d (J.pair (if e i j = b then
      ket (e.symm (Function.update (e i) j a)) else 0) (M m))⟫_ℂ =
      ⟪A (s q).1,((slice d).comp (P.left.pull X)) (W i m)⟫_ℂ
    rw [hPull, ContinuousLinearMap.comp_apply, hSlice, map_smul, hX]
    by_cases hi : e i j = b
    · rw [ite_eq_left hi, ite_eq_left hi]
      let i' := e.symm (Function.update (e i) j a)
      change ⟪A (s q).1,slice d (W i' m)⟫_ℂ = _
      rw [hSlice]
      have hUpdate : e i' = Function.update (e i) j a := e.apply_symm_apply _
      have hj : e i' j = a := by rw [hUpdate, Function.update_self]
      have hOther : other i' m d = other i m d := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [hUpdate, Function.update_of_ne (Finset.mem_erase.mp hr).1]
      rw [hj, hOther]
    · rw [ite_eq_right hi, ite_eq_right hi, smul_zero]
      change ⟪A (s q).1,slice d (pairWith J (M m) 0)⟫_ℂ = _
      simp only [map_zero]
  change ⟪G y,J.left.pull Y (G z)⟫_ℂ = _
  rw [hOp, ← hPair y, ← hPair z, P.first, P.inner, stationBasis_inner, hs y, hs z]
  split <;> simp [A]

end QG.Scalar.Measurements.Stations
