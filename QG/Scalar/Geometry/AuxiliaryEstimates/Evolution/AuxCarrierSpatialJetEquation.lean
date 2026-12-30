import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree

/-! Joint regularity of a carrier with continuous spatial jets and a smooth time equation. -/

noncomputable section
open Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrier_hasDerivAt_affine_of_line from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeThree
open private carrierSpacetime_contDiffOn_of_partials from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity

private abbrev CarrierJetWord (k : ℕ) := Σ n : Fin (k+1), Fin n.val → Axis

private abbrev CarrierJet (k : ℕ) := CarrierJetWord k → ReducedState → ℝ

private def restrictJet (k : ℕ) : CarrierJet (k+1) →L[ℝ] CarrierJet k :=
  ContinuousLinearMap.pi fun w => ContinuousLinearMap.proj
    (⟨⟨w.1.val,by omega⟩,w.2⟩ : CarrierJetWord (k+1))

private def shiftJet (k : ℕ) (i : Axis) : CarrierJet (k+1) →L[ℝ] CarrierJet k :=
  ContinuousLinearMap.pi fun w => ContinuousLinearMap.proj
    (⟨⟨w.1.val+1,by omega⟩,Fin.cons i w.2⟩ : CarrierJetWord (k+1))

private def readJet (R : List Axis → Four → ReducedState → ℝ) (k : ℕ) (p : Four) : CarrierJet k :=
  fun w => R (List.ofFn w.2) p

private theorem restrictJet_readJet (R : List Axis → Four → ReducedState → ℝ) (k : ℕ) (p : Four) :
    restrictJet k (readJet R (k+1) p) = readJet R k p := rfl

private theorem shiftJet_readJet (R : List Axis → Four → ReducedState → ℝ) (k : ℕ) (i : Axis) (p : Four)
    (w : CarrierJetWord k) (b : ReducedState) :
    shiftJet k i (readJet R (k+1) p) w b = R (i :: List.ofFn w.2) p b := by
  change R (List.ofFn (Fin.cons i w.2)) p b = _
  simp [List.ofFn_succ]

private def jetConfiguration (k : ℕ) (z : CarrierJet k) : ReducedComponent → ℝ :=
  fun j => z ⟨0,Fin.elim0⟩ (.inl j)

private theorem jetConfiguration_continuous (k : ℕ) : Continuous (jetConfiguration k) :=
  continuous_pi fun j => (continuous_apply (Sum.inl j : ReducedState)).comp (continuous_apply (⟨0,Fin.elim0⟩ : CarrierJetWord k))

private theorem restrictJet_configuration (k : ℕ) (z : CarrierJet (k+1)) :
    jetConfiguration k (restrictJet k z) = jetConfiguration (k+1) z := rfl

private theorem readJet_configuration (R : List Axis → Four → ReducedState → ℝ) (k : ℕ) (p : Four) :
    jetConfiguration k (readJet R k p) = fun j => R [] p (.inl j) := rfl

private def jetTimeRate (G : CarrierJet 1 → ReducedState → ℝ) :
    (k : ℕ) → (Fin k → Axis) → CarrierJet (k+1) → ReducedState → ℝ
  | 0, _, z => G z
  | k+1, w, z =>
    fderiv ℝ (jetTimeRate G k (Fin.tail w)) (restrictJet (k+1) z) (shiftJet (k+1) (w 0) z)

private theorem jetTimeRate_contDiffOn {G : CarrierJet 1 → ReducedState → ℝ}
    {A : Set (ReducedComponent → ℝ)} (hA : IsOpen A)
    (hG : ∀ n : ℕ, ContDiffOn ℝ (n : ℕ∞ω) G (jetConfiguration 1 ⁻¹' A))
    (k : ℕ) (w : Fin k → Axis) (n : ℕ) :
    ContDiffOn ℝ (n : ℕ∞ω) (jetTimeRate G k w) (jetConfiguration (k+1) ⁻¹' A) := by
  induction k generalizing n with
  | zero => exact hG n
  | succ k ih =>
    let D := jetConfiguration (k+1) ⁻¹' A
    have hD : IsOpen D := hA.preimage (jetConfiguration_continuous _)
    have hDiff := (ih (Fin.tail w) (n+1)).fderiv_of_isOpen hD
      (m := (n : ℕ∞ω)) (by exact_mod_cast (le_refl (n+1)))
    have hRestrict : MapsTo (restrictJet (k+1)) (jetConfiguration (k+2) ⁻¹' A) D := by
      intro z hz
      rwa [mem_preimage,restrictJet_configuration]
    exact (hDiff.comp (restrictJet (k+1)).contDiff.contDiffOn hRestrict).clm_apply
      (shiftJet (k+1) (w 0)).contDiff.contDiffOn

private theorem hasLineDerivAt_readJet {R : List Axis → Four → ReducedState → ℝ}
    {N : ℕ} {t : ℝ} {x : Space3}
    (hSpace : ∀ L : List Axis, L.length < N → ∀ b : ReducedState,
      HasFDerivAt (fun y => R L (t,y) b)
        (∑ i : Axis, R (i::L) (t,x) b • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x)
    (k : ℕ) (hk : k < N) (i : Axis) :
    HasLineDerivAt ℝ (fun y => readJet R k (t,y)) (shiftJet k i (readJet R (k+1) (t,x))) x (axis i) := by
  apply hasDerivAt_pi.mpr
  intro w
  apply hasDerivAt_pi.mpr
  intro b
  rw [shiftJet_readJet]
  have hLen : (List.ofFn w.2).length < N := by
    have := w.1.isLt
    simp only [List.length_ofFn]
    omega
  have h := (hSpace (List.ofFn w.2) hLen b).hasLineDerivAt (axis i)
  simpa [HasLineDerivAt,readJet,axis,sum_apply] using h

/-- Continuous spatial jets, through a fixed order, give joint
spacetime regularity at that order under the smooth solved time row.
The proof commutes only spatial derivatives of the already attained
time equation. -/
theorem carrier_contDiffOn_of_spatialWords {I : Set ℝ} (hI : IsOpen I) (hConnected : OrdConnected I)
    (R : List Axis → Four → ReducedState → ℝ) (N : ℕ)
    {A : Set (ReducedComponent → ℝ)} (hA : IsOpen A)
    (hChart : ∀ t ∈ I, ∀ x, (fun j => R [] (t,x) (.inl j)) ∈ A)
    (G : CarrierJet 1 → ReducedState → ℝ)
    (hG : ∀ n : ℕ, ContDiffOn ℝ (n : ℕ∞ω) G (jetConfiguration 1 ⁻¹' A))
    (hContinuous : ∀ L : List Axis, L.length ≤ N →
      ContinuousOn (R L) (I ×ˢ (univ : Set Space3)))
    (hSpace : ∀ L : List Axis, L.length < N → ∀ t ∈ I, ∀ x, ∀ b : ReducedState,
      HasFDerivAt (fun y => R L (t,y) b)
        (∑ i : Axis, R (i::L) (t,x) b • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x)
    (hTime : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => R [] (s,x)) (G (readJet R 1 (t,x))) t) :
    ContDiffOn ℝ (N : ℕ∞ω) (R []) (I ×ˢ (univ : Set Space3)) := by
  let O := I ×ˢ (univ : Set Space3)
  have hMap (k : ℕ) : MapsTo (readJet R k) O (jetConfiguration k ⁻¹' A) := by
    rintro ⟨t,x⟩ hp
    exact hChart t hp.1 x
  have hJetC (k : ℕ) (hk : k ≤ N) : ContinuousOn (readJet R k) O :=
    continuousOn_pi.mpr fun w => hContinuous _ (by have := w.1.isLt; simp only [List.length_ofFn]; omega)
  have hSolvetime (k : ℕ) (w : Fin k → Axis) (hk : k < N) (t : ℝ) (ht : t ∈ I) (x : Space3) :
      HasDerivAt (fun s => R (List.ofFn w) (s,x))
        (jetTimeRate G k w (readJet R (k+1) (t,x))) t := by
    induction k generalizing t x with
    | zero => simpa [jetTimeRate] using hTime t ht x
    | succ k ih =>
      let L := List.ofFn (Fin.tail w)
      let i := w 0
      let F (p : Four) := R L p
      let B (p : Four) := R (i::L) p
      let T (p : Four) := jetTimeRate G k (Fin.tail w) (readJet R (k+1) p)
      let U (p : Four) := jetTimeRate G (k+1) w (readJet R (k+2) p)
      have hT : ContinuousOn T O :=
        ((jetTimeRate_contDiffOn hA hG k (Fin.tail w) 0).continuousOn.comp
          (hJetC (k+1) (by omega)) (hMap _))
      have hU : ContinuousOn U O :=
        ((jetTimeRate_contDiffOn hA hG (k+1) w 0).continuousOn.comp
          (hJetC (k+2) (by omega)) (hMap _))
      let pull (p : ℝ × ℝ) : Four := (p.1,x+p.2 • axis i)
      have hPull : Continuous pull := by fun_prop
      have hPullMap : MapsTo pull (I ×ˢ (univ : Set ℝ)) O := fun _ hp => ⟨hp.1,mem_univ _⟩
      have hSpaceF (t : ℝ) (ht : t ∈ I) (y : Space3) (b : ReducedState) :
          HasLineDerivAt ℝ (fun z => F (t,z) b) (B (t,y) b) y (axis i) := by
        simpa [F,B,axis,sum_apply] using
          (hSpace L (by simp [L]; omega) t ht y b).hasLineDerivAt (axis i)
      have hSpaceT (t : ℝ) (ht : t ∈ I) (y : Space3) (b : ReducedState) :
          HasLineDerivAt ℝ (fun z => T (t,z) b) (U (t,y) b) y (axis i) := by
        have hD := hasLineDerivAt_readJet (R := R) (N := N) (hSpace := fun L hL b => hSpace L hL t ht y b)
          (k+1) (by omega) i
        have hg := ((jetTimeRate_contDiffOn hA hG k (Fin.tail w) 1).contDiffAt
          ((hA.preimage (jetConfiguration_continuous _)).mem_nhds (hMap (k+1) (show (t,y) ∈ O from ⟨ht,mem_univ y⟩))))
        have h := (hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hD (by simp)
        have hComp := (hasDerivAt_pi.mp h) b
        simpa only [HasLineDerivAt,Function.comp_apply,T,U,jetTimeRate,restrictJet_readJet,i] using hComp
      apply hasDerivAt_pi.mpr
      intro b
      have h := hasDerivAt_spaceRate_of_timeRate hI hConnected
        (F := fun p => F (pull p) b) (A := fun p => T (pull p) b)
        (B := fun p => B (pull p) b) (C := fun p => U (pull p) b)
        (((continuous_apply b).comp_continuousOn hT).comp hPull.continuousOn hPullMap)
        (((continuous_apply b).comp_continuousOn hU).comp hPull.continuousOn hPullMap)
        (fun s hs r => (hasDerivAt_pi.mp (ih (Fin.tail w) (by omega) s hs (x+r • axis i))) b)
        (fun s hs r => carrier_hasDerivAt_affine_of_line (hSpaceF s hs (x+r • axis i) b))
        (fun s hs r => carrier_hasDerivAt_affine_of_line (hSpaceT s hs (x+r • axis i) b)) ht 0
      have hWord : List.ofFn w = i :: L := by rw [List.ofFn_succ]; rfl
      rw [hWord]
      simpa only [pull, B, U, zero_smul,add_zero] using h
  have hDiff (n : ℕ) (L : List Axis) (hL : L.length + n ≤ N) :
      ContDiffOn ℝ (n : ℕ∞ω) (R L) O := by
    induction n generalizing L with
    | zero => exact contDiffOn_zero.mpr (hContinuous L (by omega))
    | succ n ih =>
      let k := L.length
      let T (p : Four) := jetTimeRate G k L.get (readJet R (k+1) p)
      have hR (i : Axis) : ContDiffOn ℝ (n : ℕ∞ω) (R (i::L)) O := ih _
        (by simp only [List.length_cons]; omega)
      have hJet : ContDiffOn ℝ (n : ℕ∞ω) (readJet R (k+1)) O :=
        contDiffOn_pi.mpr fun w => ih _ (by have := w.1.isLt; simp only [List.length_ofFn]; omega)
      have hT : ContDiffOn ℝ (n : ℕ∞ω) T O :=
        (jetTimeRate_contDiffOn hA hG k L.get n).comp hJet (hMap _)
      have hTime' (t : ℝ) (ht : t ∈ I) (x : Space3) :
          HasDerivAt (fun s => R L (s,x)) (T (t,x)) t := by
        simpa only [T,List.ofFn_get] using hSolvetime k L.get (by omega) t ht x
      apply contDiffOn_pi.mpr
      intro b
      let D (i : Index) (p : Four) : ℝ := Fin.cases (T p b) (fun j => R (j::L) p b) i
      have hD (i : Index) : ContDiffOn ℝ (n : ℕ∞ω) (D i) O := Fin.cases
        ((contDiffOn_pi.mp hT) b) (fun j => (contDiffOn_pi.mp (hR j)) b) i
      have hFull := carrierSpacetime_contDiffOn_of_partials hI (n := (n : ℕ∞ω))
        (F := fun p => R L p b) (R := D)
        (by simp) hD (fun t ht x => (hasDerivAt_pi.mp (hTime' t ht x)) b)
        (fun t ht x => (hSpace L (by omega) t ht x b).differentiableAt)
        (fun t ht x i => by
          simpa [D,axis,sum_apply] using (hSpace L (by omega) t ht x b).hasLineDerivAt (axis i))
      simpa using hFull.1
  exact hDiff N [] (by simp)

end QG.Scalar.Geometry.AuxiliaryPrice
