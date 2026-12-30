import QG.Scalar.Scattering.Reserves.ReserveLargeSeed

/-! A relative-open patch of large-count shapes, uniform on the compact radial interval. -/

noncomputable section
open Filter Set
open scoped Classical Topology BigOperators InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m : ℕ}

private def largeLegEnergy (c : Constants) {n : ℕ} (i : Fin n) (k : Shell n) : ℝ :=
  ‖k i‖ / c.mass

private def largeTotalEnergy (c : Constants) {n : ℕ} (k : Shell n) : ℝ :=
  (total k).1 / c.mass

private def largeStrict (c : Constants) (C : Blocks M) (j m : ℕ) (k : Shell (m+4)) : Prop :=
  let E := largeTotalEnergy c k
  let h := fun i => largeLegEnergy c i k
  ∃ I : Finset (Fin (m+4)), I.card = m ∧
    E ∈ Ioo (M.edge j) (M.edge (j+1)) ∧
    (∀ i ∈ I, h i < (C.d j)^(-4 : ℤ) ∧ h i < ((1+M.edge (j+1))^(-64 : ℤ))/4) ∧
    (∑ i ∈ I, h i) < E/100 ∧
    ∀ i ∉ I, (C.d j)^(-4 : ℤ) < h i ∧ h i ∈ Ioo (E/8) (3*E/8)

private theorem largeStrict_geometry (C : Blocks M) {k : Shell (m+4)}
    (hk : largeStrict c C j m k) : reserveGeometry c C j m k := by
  obtain ⟨I, hI, hE, hsmall, hsum, hbig⟩ := hk
  have he : Finset.univ.filter (fun i => largeLegEnergy c i k < (C.d j)^(-4 : ℤ)) = I := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => by by_contra hc; exact hi.not_ge (hbig i hc).1.le, fun hi => (hsmall i hi).1⟩
  let E := largeTotalEnergy c k
  let h := fun i => largeLegEnergy c i k
  let T := Finset.univ.filter (fun i => h i < (C.d j)^(-4 : ℤ))
  change E ∈ M.cell j ∧ T.card = m ∧ (∑ i ∈ T, h i) < E/100 ∧
    (∀ i ∈ T, h i < ((1+M.edge (j+1))^(-64 : ℤ))/4) ∧
    ∀ i ∉ T, h i ∈ Ioo (E/8) (3*E/8)
  rw [show T = I from he]
  exact ⟨⟨hE.1.le, hE.2⟩, hI, hsum, fun i hi => (hsmall i hi).2, fun i hi => (hbig i hi).2⟩

private theorem largeGeometry_strict (C : Blocks M) {k : Shell (m+4)}
    (hk : reserveGeometry c C j m k)
    (hE : largeTotalEnergy c k ∈ Ioo (M.edge j) (M.edge (j+1)))
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    largeStrict c C j m k := by
  obtain ⟨_, hcard, hsum, hsmall, hbig⟩ := hk
  let I := Finset.univ.filter (fun i => largeLegEnergy c i k < (C.d j)^(-4 : ℤ))
  refine ⟨I, hcard, hE, fun i hi => ⟨(Finset.mem_filter.mp hi).2, hsmall i hi⟩,
    hsum, fun i hi => ⟨?_, hbig i hi⟩⟩
  exact hfloor.trans_lt ((div_lt_div_of_pos_right hE.1 (by norm_num)).trans (hbig i hi).1)

private theorem largeStrict_open (C : Blocks M) :
    IsOpen {k : Shell (m+4) | largeStrict c C j m k} := by
  let E := largeTotalEnergy c (n := m+4)
  let h := largeLegEnergy c (n := m+4)
  have hE : Continuous E := by unfold E largeTotalEnergy total nullVec; fun_prop
  have hh (i : Fin (m+4)) : Continuous (h i) := by unfold h largeLegEnergy; fun_prop
  have hfun (I : Finset (Fin (m+4))) :
      IsOpen {k | E k ∈ Ioo (M.edge j) (M.edge (j+1)) ∧
        (∀ i ∈ I, h i k < (C.d j)^(-4 : ℤ) ∧ h i k < ((1+M.edge (j+1))^(-64 : ℤ))/4) ∧
        (∑ i ∈ I, h i k) < E k / 100 ∧ ∀ i ∉ I,
        (C.d j)^(-4 : ℤ) < h i k ∧ h i k ∈ Ioo (E k/8) (3*E k/8)} := by
    have hsmall : IsOpen (⋂ i ∈ I, {k | h i k < (C.d j)^(-4 : ℤ)} ∩
        {k | h i k < ((1+M.edge (j+1))^(-64 : ℤ))/4}) :=
      isOpen_biInter_finset fun i _ =>
        (isOpen_lt (hh i) continuous_const).inter (isOpen_lt (hh i) continuous_const)
    have hsum : IsOpen {k | (∑ i ∈ I, h i k) < E k / 100} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => hh i) (hE.div_const _)
    have hbig : IsOpen (⋂ i ∈ Iᶜ, {k | (C.d j)^(-4 : ℤ) < h i k} ∩
        ({k | E k / 8 < h i k} ∩ {k | h i k < 3 * E k / 8})) :=
      isOpen_biInter_finset fun i _ => (isOpen_lt continuous_const (hh i)).inter
        ((isOpen_lt (hE.div_const _) (hh i)).inter
          (isOpen_lt (hh i) ((continuous_const.mul hE).div_const _)))
    have h := ((isOpen_Ioo (a := M.edge j) (b := M.edge (j+1))).preimage hE).inter (hsmall.inter (hsum.inter hbig))
    convert h using 1
    ext k
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_preimage, Finset.mem_compl, mem_Ioo]
  have heq :
      {k : Shell (m+4) | largeStrict c C j m k} =
      ⋃ I : Finset (Fin (m+4)), ⋃ _ : I.card = m,
        {k | E k ∈ Ioo (M.edge j) (M.edge (j+1)) ∧
          (∀ i ∈ I, h i k < (C.d j)^(-4 : ℤ) ∧ h i k < ((1+M.edge (j+1))^(-64 : ℤ))/4) ∧
          (∑ i ∈ I, h i k) < E k / 100 ∧ ∀ i ∉ I,
          (C.d j)^(-4 : ℤ) < h i k ∧ h i k ∈ Ioo (E k/8) (3*E k/8)} := by
    ext k
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rfl
  rw [heq]
  exact isOpen_iUnion fun I => isOpen_iUnion fun _ => hfun I

private theorem reserve_shellAt_continuous (P : Space3) :
    Continuous (fun z : Shell (m+4) × ℝ => shellAt z.1 (massAt ϑ z.2) (momentumAt ϑ P z.2)) := by
  let Q (y : ℝ) := momentumAt ϑ P y
  let a (y : ℝ) := massAt ϑ y
  have hQ : Continuous Q := by unfold Q momentumAt massAt; fun_prop
  have ha : Continuous a := by unfold a massAt; fun_prop
  have hpos (y : ℝ) : 0 < a y := mul_pos ϑ.massUnit_pos (Real.exp_pos y)
  apply continuous_pi fun i => ?_
  have he (z : Shell (m+4) × ℝ) :
      shellAt z.1 (massAt ϑ z.2) (momentumAt ϑ P z.2) i =
        a z.2 • z.1 i + ((a z.2 * ‖z.1 i‖ + ⟪P, a z.2 • z.1 i⟫_ℝ /
          ((Q z.2).1 + a z.2)) / a z.2) • P := by
    change (boostTo (Q z.2) (a z.2 • nullVec (z.1 i))).2 = _
    unfold boostTo
    rw [show invariantMass (Q z.2) = a z.2 from invariantMass_momentumAt ϑ P z.2]
    rfl
  simp only [he]
  have hp : Continuous (fun z : Shell (m+4) × ℝ => (Q z.2).1 + a z.2) :=
    hQ.fst.comp continuous_snd |>.add (ha.comp continuous_snd)
  have hpn (z : Shell (m+4) × ℝ) : (Q z.2).1 + a z.2 ≠ 0 :=
    (add_pos ((norm_nonneg P).trans_lt (momentumAt_future ϑ P z.2)) (hpos z.2)).ne'
  have hg : Continuous (fun z : Shell (m+4) × ℝ => a z.2 • z.1 i) :=
    (ha.comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  have hx : Continuous (fun z : Shell (m+4) × ℝ => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hi := ((ha.comp continuous_snd).mul hx.norm).add
    (((continuous_const (y := P)).inner hg).div hp hpn)
  exact hg.add ((hi.div (ha.comp continuous_snd) (fun z => (hpos z.2).ne')).smul continuous_const)

/-- One relative-open rest patch retains the geometry at every point of
the closed radial support interval. -/
theorem reserve_large_open_patch (C : Blocks M) (p : Profile c M ϑ j)
    (P : Space3) (hP : eligible c M j P)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∃ U : Set (Shell (m+4)), IsOpen U ∧ (unitShapes (m+4) ∩ U).Nonempty ∧
      ∀ q ∈ unitShapes (m+4) ∩ U, ∀ y ∈ Icc (p.left P) (p.right P),
        reserveGeometry c C j m (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) := by
  obtain ⟨q, hq, hs⟩ := reserve_large_seed c C ϑ j m P hP.1 hfloor
  let K := Icc (p.left P) (p.right P)
  let f (z : Shell (m+4) × ℝ) := shellAt z.1 (massAt ϑ z.2) (momentumAt ϑ P z.2)
  let A := {q | ∀ y ∈ K, largeStrict c C j m (f (q,y))}
  have hc : Continuous f := reserve_shellAt_continuous P
  have he (y : ℝ) (hy : y ∈ K) :
      (q,y) ∈ f ⁻¹' {k | largeStrict c C j m k} := by
    have hE : physicalEnergy c ϑ P y ∈ Ioo (M.edge j) (M.edge (j+1)) := (p.interior P hP).2 hy
    apply largeGeometry_strict C (hs y ⟨hE.1.le,hE.2⟩) _ hfloor
    change (total (shellAt q (massAt ϑ y) (momentumAt ϑ P y))).1 / c.mass ∈ _
    rw [total_shellAt_momentumAt ϑ q hq.2]
    exact hE
  have ho := (largeStrict_open (c := c) (j := j) (m := m) C).preimage hc
  have hA : A ∈ 𝓝 q := isCompact_Icc.eventually_forall_of_forall_eventually
    (fun y hy => ho.mem_nhds (he y hy))
  refine ⟨interior A, isOpen_interior, ⟨q,hq,mem_interior_iff_mem_nhds.mpr hA⟩, ?_⟩
  intro q hq y hy
  exact largeStrict_geometry C (interior_subset hq.2 y hy)

end QG.Scalar.Scattering
