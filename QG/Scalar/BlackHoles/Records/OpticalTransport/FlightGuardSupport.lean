import QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff
import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactFlightGates

/-! The literal receiving reflection is the identity above the joint bound. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}
variable {L : Route t} {P : Tape} {D : Receiver t L P} {Y : Engine E}
variable {H : Harmonics} {u : t.Port} {q δ : ℝ}
variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other} {digit : ℕ → U.other.E}
variable {guide : ℕ → U.guides.E}

/-- In the relative laboratory, count the entire receiving guide in the stock
leg and the entire receiving aperture in the field leg. -/
def relativeReadGuard (A : Opening x H L u q 4 δ) (U : Lines Y D) : Op E.unsituated :=
  jointCountProjection E.localFrame (apertureCountSector A.frame)
    (fun n => U.system.left.pull ((U.number u).P {(n : ℝ)})) (guard d R)

private theorem relativeGuideCount_disjoint (U : Lines Y D) (u : t.Port) :
    Pairwise fun i j : ℕ => U.system.left.pull ((U.number u).P {(i : ℝ)}) *
      U.system.left.pull ((U.number u).P {(j : ℝ)}) = 0 := by
  intro i j hij
  apply onTotal (pairTotal U.system)
  rintro ⟨v,w⟩
  simp only [mul_apply_eq_comp, U.system.first, zero_apply]
  rw [show (U.number u).P {(i : ℝ)} ((U.number u).P {(j : ℝ)} v) = 0 from
    DFunLike.congr_fun (wholeCountSector_disjoint (U.number u) hij) v]
  exact map_zero (pairWith U.system w)

theorem relativeReadGuard_star (A : Opening x H L u q 4 δ) (U : Lines Y D) :
    IsStarProjection (relativeReadGuard A U) :=
  jointCountProjection_star E.localFrame _ _ (apertureCountSector_star A.frame)
    (fun n => split_left_projection U.system (wholeCountSector_star (U.number u) n))
    (apertureCountSector_disjoint A.frame) (relativeGuideCount_disjoint U u) _

private theorem readGuideAtom (G : Guide U u q guide) (k j : ℕ) (v : G.rem.E)
    (hv : G.remainder j v = v) (n : ℕ) :
    (U.number u).P {(n : ℝ)} (G.V k v) = if n = k + j then G.V k v else 0 := by
  have he : (U.number u).P {((k + j : ℕ) : ℝ)} (G.V k v) = G.V k v := by rw [G.whole, hv]
  by_cases hn : n = k + j
  · rw [ite_eq_left hn, hn, he]
  · rw [ite_eq_right hn, ← he]
    exact DFunLike.congr_fun (wholeCountSector_disjoint (U.number u) hn) (G.V k v)

/-- Every read column is kept exactly when its field occupation plus both
its active and orthogonal guide occupations satisfy the budget. -/
theorem relativeReadGuard_apply (J : Registers Z U counter digit) (G : Guide U u q guide)
    (A : Opening x H L u q 4 δ) (a b : Bool) (r : PortOccupations t) (z : J.rest.E)
    (n : (↥d.list × Fin A.n) → ℕ) (v : A.frame.rem.E) (k : ℕ) (m : Fin (s₀+1))
    (w : G.rem.E) (j : ℕ) (hw : G.remainder j w = w) :
    let column := E.localFrame.pair (A.frame.V n v)
      (Z.sector a b r (J.slots.V m (J.split.pair (G.V k w) z)))
    relativeReadGuard A U column = if (∑ i, n i) + (k + j) ≤ guard d R then column else 0 := by
  apply jointCountProjection_apply E.localFrame _ _ (guard d R) (∑ i, n i) (k + j) _ _
  · exact fun i => apertureCountSector_apply A.frame i n v
  · intro i
    rw [J.same, U.system.first, readGuideAtom G k j w hw i]
    split <;> simp only [show U.system.pair 0 (J.other a b r m z) = 0 from
      map_zero (pairWith U.system (J.other a b r m z))]

open private readStock readStock_total readExchange from QG.Scalar.BlackHoles.Records.OpticalTransport.CompactFlightGates
open private occupationColumns_total from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift
open private pair_columns_total from QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses

private theorem onRelativeColumns {α β : Type} {f : α → x.H.E} {g : β → E.internal.E}
    (hf : Total f) (hg : Total g) {B C : Op E.unsituated}
    (he : ∀ i j, B (E.localFrame.pair (f i) (g j)) = C (E.localFrame.pair (f i) (g j))) : B = C := by
  apply onTotal (pair_columns_total hf E.localFrame)
  rintro ⟨i,w⟩
  let L := pairWith (swapLegs E.localFrame) (f i)
  have h : B.comp L = C.comp L := onTotal hg (he i)
  exact DFunLike.congr_fun h w

private theorem readGuard_right (J : Registers Z U counter digit) (G : Guide U u q guide)
    (A : Opening x H L u q 4 δ) :
    (1 - unitaryOp (relativeReadGate J G A)) * relativeReadGuard A U =
      1 - unitaryOp (relativeReadGate J G A) := by
  apply onRelativeColumns (occupationColumns_total A.frame) (readStock_total J G)
  rintro ⟨n,v⟩ ⟨⟨a,b,r⟩,k,m,j,w,hw,z⟩
  let put e l p := E.localFrame.pair (A.frame.V e v)
    (Z.sector a b r (J.slots.V p (J.split.pair (G.V l w) z)))
  change (1 - unitaryOp (relativeReadGate J G A)) (relativeReadGuard A U (put n k m)) =
    (1 - unitaryOp (relativeReadGate J G A)) (put n k m)
  have h := relativeReadGuard_apply J G A a b r z n v k m w j hw
  change relativeReadGuard A U (put n k m) = _ at h
  rw [h]
  by_cases hcap : (∑ i, n i) + (k + j) ≤ guard d R
  · rw [ite_eq_left hcap]
  · rw [ite_eq_right hcap, map_zero]
    obtain ⟨p,hp,hact⟩ := relativeReadGate_apply J G A a b r z n v k m w j hw
    have hs : (∑ i ∈ Finset.univ.erase A.active, n i) + n A.active = ∑ i, n i :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    have ho : guard d R < j + (∑ i ∈ Finset.univ.erase A.active, n i) + n A.active + k := by omega
    simp only [overflow ho] at hp hact
    have he : p = m := Fin.ext hp
    have hfix : relativeReadGate J G A (put n k m) = put n k m := by
      simpa only [he, changeNumber, Function.update_eq_self] using hact
    change 0 = put n k m - relativeReadGate J G A (put n k m)
    rw [hfix, sub_self]

private theorem reflection_supported {B₀ : Hilbert} (V : Unitary B₀ B₀) (hV : Function.Involutive V)
    (C : Op B₀) (hC : IsStarProjection C) (hr : (1 - unitaryOp V) * C = 1 - unitaryOp V) :
    C * (1 - unitaryOp V) = 1 - unitaryOp V := by
  have hs : (unitaryOp V).adjoint = unitaryOp V := by
    rw [show (unitaryOp V).adjoint = unitaryOp V.symm from V.adjoint_eq_symm]
    ext v
    change V.symm v = V v
    apply V.injective
    rw [V.apply_symm_apply, hV]
  have h := congrArg star hr
  simpa only [star_mul, star_sub, star_one, hC.isSelfAdjoint.star_eq,
    ContinuousLinearMap.star_eq_adjoint, hs] using h

/-- The installed read logarithm is supported on the exact count cutoff
on both sides. In particular even a superposition of fixed overflow
columns has zero read generator. -/
theorem relativeReadGate_guard (J : Registers Z U counter digit) (G : Guide U u q guide)
    (A : Opening x H L u q 4 δ) :
    let B := 1 - unitaryOp (relativeReadGate J G A)
    B * relativeReadGuard A U = B ∧ relativeReadGuard A U * B = B := by
  let V := relativeReadGate J G A
  have hinv : Function.Involutive V := relativeFlightGate_involutive E.localFrame A.frame
    (readStock J G) (readExchange J G A)
  have hr := readGuard_right J G A
  exact ⟨hr, reflection_supported V hinv _ (relativeReadGuard_star A U) hr⟩

open private LaunchStock launchStock launchStock_total launchExchange
  from QG.Scalar.BlackHoles.Records.OpticalTransport.CompactFlightGates

private def launchStockCountSpace (Z : PortBank T) (u : t.Port) (k : ℕ) : Submodule ℂ E.internal.E :=
  (Submodule.span ℂ (Set.range fun p : {p : LaunchStock Z // p.1.2.2 u (Fin.last (relays d R)) = k} =>
    launchStock Z p.val)).topologicalClosure

private instance (Z : PortBank T) (u : t.Port) (k : ℕ) :
    CompleteSpace (launchStockCountSpace Z u k) :=
  isClosed_closure.completeSpace_coe

/-- Spectral projection of the final stock relay's occupation, with the
other relays and the entire stock spectator retained. -/
def launchStockCountSector (Z : PortBank T) (u : t.Port) (k : ℕ) : Op E.internal :=
  (launchStockCountSpace Z u k).starProjection

private theorem launchStockCountSector_apply (Z : PortBank T) (u : t.Port) (k : ℕ)
    (p : LaunchStock Z) : launchStockCountSector Z u k (launchStock Z p) =
      if k = p.1.2.2 u (Fin.last (relays d R)) then launchStock Z p else 0 := by
  by_cases hk : k = p.1.2.2 u (Fin.last (relays d R))
  · rw [ite_eq_left hk]
    apply Submodule.starProjection_eq_self_iff.mpr
    let z : {p : LaunchStock Z // p.1.2.2 u (Fin.last (relays d R)) = k} := ⟨p, hk.symm⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_range_self (f := fun r => launchStock Z r.val) z))
  · rw [ite_eq_right hk]
    apply Submodule.eq_starProjection_of_mem_orthogonal' (Submodule.zero_mem _) _ (zero_add _).symm
    rw [launchStockCountSpace, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    let W : Submodule ℂ E.internal.E := ℂ ∙ launchStock Z p
    have hspan : Submodule.span ℂ (Set.range fun r :
        {r : LaunchStock Z // r.1.2.2 u (Fin.last (relays d R)) = k} => launchStock Z r.val) ≤ Wᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨r,hr⟩,rfl⟩
      rcases p with ⟨⟨a,b,v⟩,w⟩
      rcases r with ⟨⟨a',b',v'⟩,w'⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      exact Z.separated _ _ _ _ _ _ _ _ fun he => hk (hr.symm.trans
        (congrArg (fun t₀ : Bool × Bool × PortOccupations t => t₀.2.2 u (Fin.last (relays d R))) he).symm)
    intro z hz
    rw [inner_eq_zero_symm]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (hspan hz)

private theorem launchStockCountSector_disjoint (Z : PortBank T) (u : t.Port)
    (hZ : Dense (Submodule.span ℂ (⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r)) : Set E.internal.E)) :
    Pairwise fun i j => launchStockCountSector Z u i * launchStockCountSector Z u j = 0 := by
  intro i j hij
  apply onTotal (launchStock_total Z hZ)
  intro p
  simp only [mul_apply_eq_comp, launchStockCountSector_apply, apply_ite, map_zero, zero_apply]
  by_cases hp : j = p.1.2.2 u (Fin.last (relays d R))
  · have hn : i ≠ p.1.2.2 u (Fin.last (relays d R)) := fun h => hij (h.trans hp.symm)
    simp [hp, hn]
  · simp [hp]

/-- The field-aperture and stock-relay cutoff of the literal launch. -/
def relativeLaunchGuard (A : Opening x H L u q 1 δ) (Z : PortBank T) : Op E.unsituated :=
  jointCountProjection E.localFrame (apertureCountSector A.frame) (launchStockCountSector Z u) (guard d R)

theorem relativeLaunchGuard_star (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (hZ : Dense (Submodule.span ℂ (⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r)) : Set E.internal.E)) :
    IsStarProjection (relativeLaunchGuard A Z) :=
  jointCountProjection_star E.localFrame _ _ (apertureCountSector_star A.frame)
    (fun _ => isStarProjection_starProjection) (apertureCountSector_disjoint A.frame)
    (launchStockCountSector_disjoint Z u hZ) _

/-- The literal launch vanishes above the joint field and last-relay count. -/
theorem relativeLaunchGate_guard (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (hZ : Dense (Submodule.span ℂ (⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r)) : Set E.internal.E)) :
    let B := 1 - unitaryOp (relativeLaunchGate A Z)
    B * relativeLaunchGuard A Z = B ∧ relativeLaunchGuard A Z * B = B := by
  let V := relativeLaunchGate A Z
  have hinv : Function.Involutive V := relativeFlightGate_involutive E.localFrame A.frame
    (launchStock Z) (launchExchange A Z)
  have hr : (1 - unitaryOp V) * relativeLaunchGuard A Z = 1 - unitaryOp V := by
    apply onRelativeColumns (occupationColumns_total A.frame) (launchStock_total Z hZ)
    rintro ⟨n,v⟩ ⟨⟨a,b,r⟩,z⟩
    let p := E.localFrame.pair (A.frame.V n v) (Z.sector a b r z)
    change (1 - unitaryOp V) (relativeLaunchGuard A Z p) = (1 - unitaryOp V) p
    have hp : relativeLaunchGuard A Z p =
        if (∑ i, n i) + r u (Fin.last (relays d R)) ≤ guard d R then p else 0 :=
      jointCountProjection_apply E.localFrame _ _ (guard d R) (∑ i, n i) (r u (Fin.last (relays d R))) _ _
        (fun i => apertureCountSector_apply A.frame i n v) (fun i => launchStockCountSector_apply Z u i ((a,b,r),z))
    rw [hp]
    by_cases hcap : (∑ i, n i) + r u (Fin.last (relays d R)) ≤ guard d R
    · rw [ite_eq_left hcap]
    · rw [ite_eq_right hcap, map_zero]
      change 0 = p - relativeLaunchGate A Z p
      rw [show relativeLaunchGate A Z p = p by
        simpa only [ite_eq_right hcap] using relativeLaunchGate_apply A Z a b r z n v, sub_self]
  exact ⟨hr, reflection_supported V hinv _ (relativeLaunchGuard_star A Z hZ) hr⟩

/-- Jointly capped rotation in the actual read coordinates. The guide lift
is inserted through the original split of the whole internal stock. -/
def relativeReadRotation (A : Opening x H L u q 4 δ) (U : Lines Y D)
    (S : Op (Register (↥d.list × Fin A.n))) (G : ℕ → Op U.guides) : Op E.unsituated :=
  jointCountGenerator E.localFrame (apertureCountSector A.frame)
    (fun n => U.system.left.pull ((U.number u).P {(n : ℝ)}))
    (fun n => cappedOccupationLift A.frame n S) (fun n => U.system.left.pull (G n)) (guard d R)

theorem relativeReadRotation_norm (A : Opening x H L u q 4 δ) (U : Lines Y D)
    (S : Op (Register (↥d.list × Fin A.n))) (G : ℕ → Op U.guides) {g : ℝ} (hg : 0 ≤ g)
    (hG : ∀ n, ‖G n‖ ≤ n * g) : ‖relativeReadRotation A U S G‖ ≤ guard d R * max ‖S‖ g :=
  jointCountGenerator_norm E.localFrame _ _ (apertureCountSector_star A.frame)
    (fun n => split_left_projection U.system (wholeCountSector_star (U.number u) n))
    (apertureCountSector_disjoint A.frame) (relativeGuideCount_disjoint U u) _ _
    (norm_nonneg _) hg (fun n => cappedOccupationLift_norm A.frame n S)
    (fun n => (pullNorm U.system.left.toOperation (G n)).trans (hG n)) _

/-- Only the field axis turns during the launch. The fixed rail still
consumes its share of the same count budget. -/
def relativeLaunchRotation (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (S : Op (Register (↥d.list × Fin A.n))) : Op E.unsituated :=
  jointCountGenerator E.localFrame (apertureCountSector A.frame) (launchStockCountSector Z u)
    (fun n => cappedOccupationLift A.frame n S) (fun _ => 0) (guard d R)

theorem relativeLaunchRotation_norm (A : Opening x H L u q 1 δ) (Z : PortBank T)
    (hZ : Dense (Submodule.span ℂ (⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r)) : Set E.internal.E))
    (S : Op (Register (↥d.list × Fin A.n))) : ‖relativeLaunchRotation A Z S‖ ≤ guard d R * ‖S‖ := by
  have h := jointCountGenerator_norm E.localFrame (apertureCountSector A.frame) (launchStockCountSector Z u)
    (apertureCountSector_star A.frame) (fun _ => isStarProjection_starProjection)
    (apertureCountSector_disjoint A.frame) (launchStockCountSector_disjoint Z u hZ)
    (fun n => cappedOccupationLift A.frame n S) (fun _ => 0) (norm_nonneg S) (le_refl (0 : ℝ))
    (fun n => cappedOccupationLift_norm A.frame n S) (fun _ => by simp) (guard d R)
  simpa only [relativeLaunchRotation, max_eq_left (norm_nonneg S)] using h

end QG.Scalar.Records
