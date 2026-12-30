import QG.Scalar.Measurements.Stations.Readout.StationPassiveWeakCountColumns
import QG.Scalar.Measurements.Stations.Pulses.StationArrayMix
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCounts

/-! The passive change of coordinates on the arbitrary weak number domain. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel hiding raise
open QG.ScalarModel.Shares QG.Canonical.StationRows QG.Recognition QG.Witness
open QG.Scalar.Integration (splitUnitary_pair)
open private passiveBlocks passiveBlocks_orthogonal
  from QG.Scalar.Measurements.Stations.Readout.StationPassiveRadial
open private ArrayFibre arrayRadialIndex
  from QG.Scalar.Measurements.Stations.Pulses.StationArrayMix
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private passiveWeakCreate passiveWeakAnnihilate passiveWeakCreate_inner passiveWeakCreate_transport
  from QG.Scalar.Measurements.Stations.Readout.StationPassiveWeakCountColumns
open private raise lower from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {N : ℕ} {k : Scale N} {H K Y : Hilbert} {A : Layout k}

private theorem passiveWeak_row_gram (Q : Mask) (i h : A.Ports) :
    (∑ j, (A.unmixCoeff Q i j : ℂ) * (A.unmixCoeff Q h j : ℂ)) =
      if i = h then 1 else 0 := by
  let F (p : ArrayFibre k) : Matrix (Fin A.rows) (Fin A.rows) ℝ :=
    if p.2.2 ∈ Q then (A.mixing p.2.1 p.2.2)ᵀ else 1
  let e := arrayRadialIndex A
  let B : Matrix A.Ports A.Ports ℝ := fun i j => A.unmixCoeff Q i j
  have hF (p : ArrayFibre k) : (F p)ᵀ * F p = 1 := by
    by_cases hp : p.2.2 ∈ Q
    · simpa only [F, ite_eq_left hp, Matrix.transpose_transpose] using
        mul_eq_one_comm.mp (A.orthogonal p.2.1 p.2.2)
    · simp only [F, ite_eq_right hp, Matrix.transpose_one, one_mul]
  have hB : B = (passiveBlocks F).submatrix e e := by
    ext p q
    change A.unmixCoeff Q p q = (passiveBlocks F).submatrix e e p q
    by_cases hp : p.2.2 ∈ Q
    · simp only [Layout.unmixCoeff, hp, ite_true, Matrix.submatrix_apply, passiveBlocks,
        e, arrayRadialIndex, Equiv.coe_fn_mk, Prod.mk.injEq]
      split_ifs with hf
      · have hq : q.2.2 ∈ Q := by rwa [← congrArg Prod.snd hf.2]
        have hband : p.2.1 = q.2.1 := congrArg Prod.fst hf.2
        have hdisk : p.2.2 = q.2.2 := congrArg Prod.snd hf.2
        simp only [F, hq, ite_true, Matrix.transpose_apply, hband, hdisk]
      · rfl
    · simp only [Layout.unmixCoeff, hp, ite_false, Matrix.submatrix_apply, passiveBlocks,
        e, arrayRadialIndex, Equiv.coe_fn_mk, Prod.mk.injEq]
      by_cases hf : p.1.2 = q.1.2 ∧ p.2 = q.2
      · have hq : q.2.2 ∉ Q := by rwa [← congrArg Prod.snd hf.2]
        have heq : p = q ↔ p.1.1 = q.1.1 :=
          ⟨congrArg (fun p : A.Ports => p.1.1), fun h => Prod.ext (Prod.ext h hf.1) hf.2⟩
        simp [F, hf, hq, Matrix.one_apply, heq]
      · have hne : p ≠ q := fun h => hf (h ▸ ⟨rfl,rfl⟩)
        simp [hf, hne]
  have hGram : B * Bᵀ = 1 := by
    apply mul_eq_one_comm.mp
    rw [hB]
    change (passiveBlocks F)ᵀ.submatrix e e * (passiveBlocks F).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, passiveBlocks_orthogonal F hF, Matrix.submatrix_one_equiv]
  have hEntry := congrArg (fun M : Matrix A.Ports A.Ports ℝ => M i h) hGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, B] at hEntry
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite, Complex.ofReal_one,
    Complex.ofReal_zero] using congrArg (fun t : ℝ => (t : ℂ)) hEntry

private theorem passiveWeak_unmix (Q : Mask) {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (w : A.Ports → V) (i : A.Ports) :
    (∑ j, (A.unmixCoeff Q i j : ℂ) • ∑ h, (A.unmixCoeff Q h j : ℂ) • w h) = w i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, passiveWeak_row_gram Q]
  simp

private def passiveWeakAxis (T : Columns H (RegisterIndex A)) (i : A.Ports) (s : Bool)
    (n : A.Ports → ℕ) (y : A.Keys → Bool) (a : T.rem.E) : H.E :=
  (if s then Complex.I else 1) • passiveWeakCreate T i n y a +
    (if s then -Complex.I else 1) • passiveWeakAnnihilate T i n y a

private theorem passiveWeakAxis_pair (T : Columns H (RegisterIndex A)) (J : Split H K Y)
    (i : A.Ports) (s : Bool) (n : A.Ports → ℕ) (y : A.Keys → Bool)
    (a : T.rem.E) (b : K.E) :
    J.pair (passiveWeakAxis T i s n y a) b =
      stationMomentStep s (n i) true • J.pair (T.V (changeNumber n i (n i+1),y) a) b +
        stationMomentStep s (n i) false • J.pair (T.V (changeNumber n i (n i-1),y) a) b := by
  change pairWith J b (passiveWeakAxis T i s n y a) = _
  simp only [passiveWeakAxis, passiveWeakCreate, passiveWeakAnnihilate, map_add, map_smul,
    smul_smul, raise, lower]
  rfl

private theorem passiveWeakAxis_inverse {Q : Mask} (T : Columns H (RegisterIndex A))
    (U : Unitary H H) (hu : PassiveUndo A T Q U)
    (n : A.Ports → ℕ) (y : A.Keys → Bool) (a : T.rem.E)
    (S : Finset (A.Ports → ℕ)) (e : (A.Ports → ℕ) → T.rem.E)
    (hS : U.symm (T.V (n,y) a) = ∑ m ∈ S, T.V (m,y) (e m))
    (i : A.Ports) (s : Bool) :
    U.symm (passiveWeakAxis T i s n y a) =
      ∑ j, (A.unmixCoeff Q i j : ℂ) • ∑ m ∈ S, passiveWeakAxis T j s m y (e m) := by
  let P j := ∑ m ∈ S, passiveWeakCreate T j m y (e m)
  let L j := ∑ m ∈ S, passiveWeakAnnihilate T j m y (e m)
  have hP (j : A.Ports) :
      P j = ∑ h, (A.unmixCoeff Q h j : ℂ) • U.symm (passiveWeakCreate T h n y a) := by
    apply U.injective
    simp only [P, map_sum, map_smul, U.apply_symm_apply]
    apply eqByTotal (stationColumns_total T)
    rintro ⟨⟨m,z⟩,b⟩
    change ⟪T.V (m,z) b,∑ p ∈ S, U (passiveWeakCreate T j p y (e p))⟫_ℂ =
      ⟪T.V (m,z) b,∑ h, (A.unmixCoeff Q h j : ℂ) • passiveWeakCreate T h n y a⟫_ℂ
    simp only [inner_sum, passiveWeakCreate_transport T U hu, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, ← inner_sum, ← map_sum, ← hS, U.apply_symm_apply,
      ← inner_conj_symm (passiveWeakAnnihilate T h m z b) (T.V (n,y) a),
      ← passiveWeakCreate_inner T h n m y z a b, inner_conj_symm]
  have hL (j : A.Ports) :
      L j = ∑ h, (A.unmixCoeff Q h j : ℂ) • U.symm (passiveWeakAnnihilate T h n y a) := by
    apply eqByTotal (stationColumns_total T)
    rintro ⟨⟨m,z⟩,b⟩
    change ⟪T.V (m,z) b,∑ p ∈ S, passiveWeakAnnihilate T j p y (e p)⟫_ℂ =
      ⟪T.V (m,z) b,∑ h, (A.unmixCoeff Q h j : ℂ) • U.symm (passiveWeakAnnihilate T h n y a)⟫_ℂ
    rw [inner_sum]
    simp_rw [← passiveWeakCreate_inner T j m _ z y b]
    rw [← inner_sum, ← hS, ← U.inner_map_eq_flip,
      ← inner_conj_symm (U (passiveWeakCreate T j m z b)) (T.V (n,y) a),
      passiveWeakCreate_transport T U hu, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm, U.inner_map_eq_flip, inner_smul_right]
  have hCreate : U.symm (passiveWeakCreate T i n y a) =
      ∑ j, (A.unmixCoeff Q i j : ℂ) • P j := by
    simp_rw [hP]
    exact (passiveWeak_unmix Q (fun h => U.symm (passiveWeakCreate T h n y a)) i).symm
  have hAnnihilate : U.symm (passiveWeakAnnihilate T i n y a) =
      ∑ j, (A.unmixCoeff Q i j : ℂ) • L j := by
    simp_rw [hL]
    exact (passiveWeak_unmix Q (fun h => U.symm (passiveWeakAnnihilate T h n y a)) i).symm
  simp only [passiveWeakAxis, map_add, map_smul, hCreate, hAnnihilate, P, L,
    smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm]

def StationWeakCount (T : Columns H (RegisterIndex A)) (J : Split H K Y)
    (i : A.Ports) (s : Bool) (v w : Y.E) : Prop :=
  ∀ (n : A.Ports → ℕ) (y : A.Keys → Bool) a b,
    let g := fun m => J.pair (T.V (m,y) a) b
    ⟪stationMomentStep s (n i) true • g (changeNumber n i (n i+1)) +
      stationMomentStep s (n i) false • g (changeNumber n i (n i-1)),v⟫_ℂ = ⟪g n,w⟫_ℂ

/-- Passive unmixing transports weak quadrature tests even on the full split idle. -/
theorem stationPassiveWeakCount {Q : Mask} (T : Columns H (RegisterIndex A)) (J : Split H K Y)
    (U : Unitary H H) (hu : PassiveUndo A T Q U)
    (i : A.Ports) (s : Bool) (v : Y.E) (w : A.Ports → Y.E)
    (hw : ∀ j, A.unmixCoeff Q i j ≠ 0 → StationWeakCount T J j s v (w j)) :
    StationWeakCount T J i s (stationPrefixIdleLift J U v)
      (stationPrefixIdleLift J U (∑ j, (A.unmixCoeff Q i j : ℂ) • w j)) := by
  intro n y a b
  obtain ⟨S,e,hS⟩ := stationPassiveInverseColumn T U hu n y a
  let V := stationPrefixIdleLift J U
  let f := pairWith J b
  have hInverse (q : H.E) : V.symm (f q) = f (U.symm q) := by
    apply V.injective
    rw [V.apply_symm_apply]
    change J.pair q b = stationPrefixIdleLift J U (J.pair (U.symm q) b)
    simp only [stationPrefixIdleLift, splitUnitary_pair, U.apply_symm_apply,
      LinearIsometryEquiv.coe_refl, id_eq]
  have hMove (p q : Y.E) : ⟪p,V q⟫_ℂ = ⟪V.symm p,q⟫_ℂ :=
    (V.symm.inner_map_eq_flip p q).symm
  change ⟪stationMomentStep s (n i) true • J.pair (T.V (changeNumber n i (n i+1),y) a) b +
      stationMomentStep s (n i) false • J.pair (T.V (changeNumber n i (n i-1),y) a) b,V v⟫_ℂ =
    ⟪J.pair (T.V (n,y) a) b,V (∑ j, (A.unmixCoeff Q i j : ℂ) • w j)⟫_ℂ
  rw [← passiveWeakAxis_pair T J i s n y a b, hMove, hMove]
  change ⟪V.symm (f (passiveWeakAxis T i s n y a)),v⟫_ℂ =
    ⟪V.symm (f (T.V (n,y) a)),∑ j, (A.unmixCoeff Q i j : ℂ) • w j⟫_ℂ
  rw [hInverse, hInverse, passiveWeakAxis_inverse T U hu n y a S e hS, hS]
  simp only [map_sum, map_smul]
  conv_rhs => rw [inner_sum]
  simp only [sum_inner, inner_smul_left, Complex.conj_ofReal, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : A.unmixCoeff Q i j = 0
  · simp [hj]
  · apply congrArg (fun t : ℂ => (A.unmixCoeff Q i j : ℂ) * t)
    refine Finset.sum_congr rfl fun m _ => ?_
    change ⟪J.pair (passiveWeakAxis T j s m y (e m)) b,v⟫_ℂ =
      ⟪J.pair (T.V (m,y) (e m)) b,w j⟫_ℂ
    rw [passiveWeakAxis_pair]
    exact hw j hj m y (e m) b

end QG.Scalar.Measurements.Stations
