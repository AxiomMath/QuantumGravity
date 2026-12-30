import QG.Scalar.Scattering.Reserves.ReserveLargePatch
import QG.Scalar.Scattering.Reserves.ReserveLargeEndpoints
import QG.Scalar.Scattering.Reserves.ReserveMate

/-! The admissible large-count shapes form an open set jointly in spatial
momentum and rest shape. Its fibres are compatible with the physical mate. -/

noncomputable section
open Filter Set
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles

open private largeStrict largeStrict_open largeStrict_geometry largeGeometry_strict
  largeTotalEnergy largeLegEnergy from QG.Scalar.Scattering.Reserves.ReserveLargePatch

open private reverseFour reserve_total_neg reserve_boost_reverse reserve_unitShapes_neg
  from QG.Scalar.Scattering.Reserves.ReserveMate

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private theorem reserve_shell_joint_continuous :
    Continuous (fun z : (Space3 × Shell (m+4)) × ℝ =>
      shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)) := by
  let P (z : (Space3 × Shell (m+4)) × ℝ) := z.1.1
  let q (z : (Space3 × Shell (m+4)) × ℝ) := z.1.2
  let Q (z : (Space3 × Shell (m+4)) × ℝ) := momentumAt ϑ (P z) z.2
  let a (z : (Space3 × Shell (m+4)) × ℝ) := massAt ϑ z.2
  have hP : Continuous P := continuous_fst.fst
  have hq : Continuous q := continuous_fst.snd
  have hQ : Continuous Q := by unfold Q P momentumAt massAt; fun_prop
  have ha : Continuous a := by unfold a massAt; fun_prop
  have hpos (z) : 0 < a z := mul_pos ϑ.massUnit_pos (Real.exp_pos z.2)
  apply continuous_pi fun i => ?_
  have he (z : (Space3 × Shell (m+4)) × ℝ) :
      shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2) i =
        a z • q z i + ((a z * ‖q z i‖ + ⟪P z, a z • q z i⟫_ℝ /
          ((Q z).1 + a z)) / a z) • P z := by
    change (boostTo (Q z) (a z • nullVec (q z i))).2 = _
    unfold boostTo
    rw [show invariantMass (Q z) = a z from invariantMass_momentumAt ϑ (P z) z.2]
    rfl
  simp only [he]
  have hp : Continuous (fun z => (Q z).1 + a z) := hQ.fst.add ha
  have hpn (z) : (Q z).1 + a z ≠ 0 :=
    (add_pos ((norm_nonneg (P z)).trans_lt (momentumAt_future ϑ (P z) z.2)) (hpos z)).ne'
  have hx : Continuous (fun z => q z i) := (continuous_apply i).comp hq
  have hg : Continuous (fun z => a z • q z i) := ha.smul hx
  have hi := (ha.mul hx.norm).add ((hP.inner hg).div hp hpn)
  exact hg.add ((hi.div ha (fun z => (hpos z).ne')).smul hP)

/-- The joint open set of strict geometries on the whole closed profile interval. -/
def reserveLargeOpen (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) :
    Set (Space3 × Shell (m+4)) :=
  {z | eligible c M j z.1 ∧
    ∀ y ∈ Icc ((largeProfile c M ϑ j m).left z.1) ((largeProfile c M ϑ j m).right z.1),
      largeStrict c C j m (shellAt z.2 (massAt ϑ y) (momentumAt ϑ z.1 y))}

private theorem reserve_affine_Icc {a b : ℝ} (hab : a < b) :
    (fun t : ℝ => a + t * (b-a)) '' Icc 0 1 = Icc a b := by
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hab.le)),
      by linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hab.le)]⟩
  · intro hy
    refine ⟨(y-a)/(b-a),
      ⟨div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hab.le), ?_⟩, ?_⟩
    · apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
      linarith [hy.2]
    · rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
      ring

set_option maxHeartbeats 500000 in
theorem isOpen_reserveLargeOpen (C : Blocks M) :
    IsOpen (reserveLargeOpen (c := c) C ϑ j m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let p := largeProfile c M ϑ j m
  let r (P : Space3) (t : ℝ) := p.left P + t * (p.right P - p.left P)
  let f (u : (Space3 × Shell (m+4)) × ℝ) :=
    shellAt u.1.2 (massAt ϑ (r u.1.1 u.2)) (momentumAt ϑ u.1.1 (r u.1.1 u.2))
  have hz' := (show eligible c M j z.1 ∧ _ from hz)
  have hc := reserve_largeEndpoints_continuousAt (ϑ := ϑ) (m := m) hz'.1
  have hK : ∀ᶠ u in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, largeStrict c C j m (f (u,t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hp : ContinuousAt (fun u : (Space3 × Shell (m+4)) × ℝ => u.1.1) (z,t) :=
      continuous_fst.fst.continuousAt
    have hrc : ContinuousAt (fun u : (Space3 × Shell (m+4)) × ℝ => r u.1.1 u.2) (z,t) :=
      (hc.1.comp' (x := (z,t)) hp).add
        (continuous_snd.continuousAt.mul
          ((hc.2.sub hc.1).comp' (x := (z,t)) hp))
    let g (u : (Space3 × Shell (m+4)) × ℝ) := (u.1, r u.1.1 u.2)
    let b (w : (Space3 × Shell (m+4)) × ℝ) :=
      shellAt w.1.2 (massAt ϑ w.2) (momentumAt ϑ w.1.1 w.2)
    have hpair : ContinuousAt g (z,t) := continuous_fst.continuousAt.prodMk hrc
    have hb : ContinuousAt b (g (z,t)) :=
      (show Continuous b from reserve_shell_joint_continuous).continuousAt
    have hfc : ContinuousAt f (z,t) :=
      ContinuousAt.comp (f := g) (g := b) (x := (z,t)) hb hpair
    have hry : r z.1 t ∈ Icc (p.left z.1) (p.right z.1) := by
      rw [← reserve_affine_Icc (p.interior z.1 hz'.1).1]
      exact ⟨t,ht,rfl⟩
    have hmem : f (z,t) ∈ {k | largeStrict c C j m k} := hz'.2 _ hry
    exact hfc ((largeStrict_open C).mem_nhds hmem)
  have he : ∀ᶠ u : Space3 × Shell (m+4) in 𝓝 z, eligible c M j u.1 :=
    continuous_fst.continuousAt ((reserve_eligible_open c M j).mem_nhds hz'.1)
  filter_upwards [he, hK] with u hu hgeom
  refine ⟨hu, ?_⟩
  intro y hy
  rw [← reserve_affine_Icc (p.interior u.1 hu).1] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  exact hgeom t ht

def reserveLargeShapes (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (P : Space3) :
    Set (Shell (m+4)) :=
  unitShapes (m+4) ∩ (fun q => (P,q)) ⁻¹' reserveLargeOpen (c := c) C ϑ j m

theorem reserveLargeOpen_seed (C : Blocks M) (P : Space3) (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∃ q ∈ unitShapes (m+4), (P,q) ∈ reserveLargeOpen (c := c) C ϑ j m := by
  obtain ⟨q, hq, hs⟩ := reserve_large_seed c C ϑ j m P hP.1 hfloor
  refine ⟨q, hq, hP, ?_⟩
  intro y hy
  have hE := ((largeProfile c M ϑ j m).interior P hP).2 hy
  change physicalEnergy c ϑ P y ∈ Ioo (M.edge j) (M.edge (j+1)) at hE
  apply largeGeometry_strict C (hs y ⟨hE.1.le,hE.2⟩) _ hfloor
  change (total (shellAt q (massAt ϑ y) (momentumAt ϑ P y))).1 / c.mass ∈ _
  rw [total_shellAt_momentumAt ϑ q hq.2]
  exact hE

theorem reserveLargeShapes_patch (C : Blocks M) {P : Space3} (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    (reserveLargeShapes (c := c) C ϑ j m P).Nonempty ∧
      ∃ U : Set (Shell (m+4)), IsOpen U ∧
        reserveLargeShapes (c := c) C ϑ j m P = unitShapes (m+4) ∩ U := by
  obtain ⟨q,hq,hG⟩ := reserveLargeOpen_seed C P hP hfloor
  exact ⟨⟨q,hq,hG⟩, _, (isOpen_reserveLargeOpen C).preimage
    (continuous_const.prodMk continuous_id), rfl⟩

theorem reserveLargeShapes_geometry (C : Blocks M) {P : Space3} {q : Shell (m+4)}
    (hq : q ∈ reserveLargeShapes (c := c) C ϑ j m P) {y : ℝ}
    (hy : y ∈ Icc ((largeProfile c M ϑ j m).left P) ((largeProfile c M ϑ j m).right P)) :
    reserveGeometry c C j m (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) :=
  largeStrict_geometry C (hq.2.2 y hy)

private theorem reserve_largeStrict_neg (C : Blocks M) (q : Shell (m+4)) :
    largeStrict c C j m (-q) ↔ largeStrict c C j m q := by
  have hE : largeTotalEnergy c (-q) = largeTotalEnergy c q := by
    simp only [largeTotalEnergy, reserve_total_neg, reverseFour]
  have hL (i : Fin (m+4)) : largeLegEnergy c i (-q) = largeLegEnergy c i q := by
    simp [largeLegEnergy]
  simp only [largeStrict, hE, hL]

private theorem reserve_shellAt_neg (q : Shell (m+4)) (P : Space3) (y : ℝ) :
    shellAt (-q) (massAt ϑ y) (momentumAt ϑ (-P) y) =
      -shellAt q (massAt ϑ y) (momentumAt ϑ P y) := by
  funext i
  have hP : momentumAt ϑ (-P) y = reverseFour (momentumAt ϑ P y) := by
    simp [momentumAt, reverseFour]
  have hq : massAt ϑ y • nullVec ((-q) i) =
      reverseFour (massAt ϑ y • nullVec (q i)) := by
    simp [reverseFour, nullVec, smul_neg]
  change (boostTo (momentumAt ϑ (-P) y) (massAt ϑ y • nullVec ((-q) i))).2 =
    -(boostTo (momentumAt ϑ P y) (massAt ϑ y • nullVec (q i))).2
  rw [hP, hq, reserve_boost_reverse]
  rfl

theorem reserveLargeShapes_mate (C : Blocks M) (P : Space3) (q : Shell (m+4)) :
    -q ∈ reserveLargeShapes (c := c) C ϑ j m (-P) ↔
      q ∈ reserveLargeShapes (c := c) C ϑ j m P := by
  have he : eligible c M j (-P) ↔ eligible c M j P := by simp [eligible]
  obtain ⟨hL,hR⟩ := reserve_largeEndpoints_neg (c := c) (M := M) (ϑ := ϑ) (j := j) (m := m) P
  simp only [reserveLargeShapes, mem_inter_iff, mem_preimage, reserve_unitShapes_neg,
    reserveLargeOpen, mem_ofPred_eq, he, hL, hR, reserve_shellAt_neg, reserve_largeStrict_neg]

private theorem reserve_largeStrict_perm_forward (C : Blocks M) (q : Shell (m+4))
    (σ : Equiv.Perm (Fin (m+4))) (hq : largeStrict c C j m q) :
    largeStrict c C j m (q ∘ σ) := by
  obtain ⟨I, hI, hE, hsmall, hsum, hbig⟩ := hq
  let J := I.map σ.symm.toEmbedding
  have hj : ∀ i : Fin (m+4), i ∈ J ↔ σ i ∈ I := by
    intro i
    change i ∈ I.map σ.symm.toEmbedding ↔ σ i ∈ I
    constructor
    · rintro hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      simpa using ha
    · intro hi
      exact Finset.mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply i⟩
  have htotal : largeTotalEnergy c (q ∘ σ) = largeTotalEnergy c q := by
    unfold largeTotalEnergy
    rw [total_perm]
  refine ⟨J, (Finset.card_map _).trans hI, htotal ▸ hE, fun i hi => hsmall _ ((hj i).mp hi), ?_, ?_⟩
  · change (∑ i ∈ I.map σ.symm.toEmbedding, largeLegEnergy c i (q ∘ σ)) <
      largeTotalEnergy c (q ∘ σ) / 100
    rw [Finset.sum_map, htotal]
    simpa only [largeLegEnergy, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hsum
  · intro i hi
    change _ < largeLegEnergy c (σ i) q ∧ largeLegEnergy c (σ i) q ∈
      Ioo (largeTotalEnergy c (q ∘ σ) / 8) (3 * largeTotalEnergy c (q ∘ σ) / 8)
    rw [htotal]
    exact hbig _ (mt (hj i).mpr hi)

theorem reserveLargeOpen_perm (C : Blocks M) (P : Space3) (q : Shell (m+4))
    (σ : Equiv.Perm (Fin (m+4))) :
    (P,q ∘ σ) ∈ reserveLargeOpen (c := c) C ϑ j m ↔
      (P,q) ∈ reserveLargeOpen (c := c) C ϑ j m := by
  have hforward (q : Shell (m+4)) (τ : Equiv.Perm (Fin (m+4)))
      (hq : (P,q) ∈ reserveLargeOpen (c := c) C ϑ j m) :
      (P,q ∘ τ) ∈ reserveLargeOpen (c := c) C ϑ j m := by
    unfold reserveLargeOpen at hq ⊢
    simp only [mem_ofPred_eq] at hq ⊢
    refine ⟨hq.1, fun y hy => ?_⟩
    have hshell : shellAt (q ∘ τ) (massAt ϑ y) (momentumAt ϑ P y) =
        shellAt q (massAt ϑ y) (momentumAt ϑ P y) ∘ τ := rfl
    rw [hshell]
    exact reserve_largeStrict_perm_forward C _ τ (hq.2 y hy)
  refine ⟨fun hq => ?_, hforward q σ⟩
  have he : (q ∘ σ) ∘ σ.symm = q := by funext i; simp
  simpa only [he] using hforward (q ∘ σ) σ.symm hq

end QG.Scalar.Scattering
