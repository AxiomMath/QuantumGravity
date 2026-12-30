import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFourierRate
import QG.Scalar.Geometry.Radial.Evolution.RadialPlaneDirichletTrace

/-! Joint differentiability of the native ADM rows on the selected free plane. -/

noncomputable section
open Filter Metric Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Geometry.Hamiltonian QG.Canonical
open QG.Canonical.BH.RegularFlow
open private nativeAuxiliaryIncrement_add from QG.Scalar.Geometry.MassVariation.MassRayActionVariation

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true

private theorem jointSpatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × Space3 → ℝ} {I : Set E} {n : ℕ∞ω} (hI : IsOpen I)
    (hF : ContDiffOn ℝ (n+1) F (I ×ˢ univ)) (i : Axis) :
    ContDiffOn ℝ n (fun p : E × Space3 => partialD (fun x => F (p.1,x)) i p.2)
      (I ×ˢ univ) := by
  have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  apply ((hF.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
    (g := fun _ => (0,axis i))).congr
  rintro ⟨t,x⟩ ht
  have hA : HasFDerivAt (fun z : Space3 => (t,z))
      ((0 : Space3 →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Space3)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hB := ((hF.contDiffAt (hU.mem_nhds ht)).differentiableAt
    (by simp)).hasFDerivAt.comp x hA
  simpa only [partialD, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, _root_.zero_apply,
    ContinuousLinearMap.id_apply] using congrArg (fun l : Space3 →L[ℝ] ℝ => l (axis i)) hB.fderiv

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def planeFree (A : Canonical.BH.Continuation g J) (t : ℝ)
    (v w : Amp) (z : ℝ × ℝ) : Amp := (A.y t + z.1 • v) + z.2 • w

private def planeGenerator (A : Canonical.BH.Continuation g J) (t : ℝ)
    (v w : Amp) (p : (ℝ × ℝ) × Space3) : Hamiltonian.Direction :=
  let y := planeFree A t v w p.1
  let a := A.solve t y
  Hamiltonian.generator units (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 p.2

set_option backward.isDefEq.respectTransparency false in
private theorem radial_plane_graph (A : Canonical.BH.Continuation g J) (t : ℝ)
    (v w : smoothEnergies) :
    ∃ I : Set (ℝ × ℝ), IsOpen I ∧ 0 ∈ I ∧
      (∀ z ∈ I, let y := planeFree A t v w z
        Energy.Stationary units y 0 (A.solve t y)) ∧
      ∀ q : AuxiliarySlot, ContDiffOn ℝ 4
        (fun p : (ℝ × ℝ) × Space3 =>
          auxiliarySlot (A.solve t (planeFree A t v w p.1)) q p.2) (I ×ˢ univ) := by
  obtain ⟨r,hr,_,hG⟩ := continuation_selected_mixed_compact A
    (isCompact_singleton (x := t)) 4
  obtain ⟨Z,_,hZ,_,_,hR⟩ := hG ⟨t,mem_singleton t⟩
  let p (z : ℝ × ℝ) := z.1 • coordinates 6 v + z.2 • coordinates 6 w
  let Y := planeFree A t v w
  let f (z : ℝ × ℝ) := |z.1| * xNorm 6 v + |z.2| * xNorm 6 w
  let I := f ⁻¹' Iio r
  have hI : IsOpen I := isOpen_Iio.preimage (by dsimp [f]; fun_prop)
  have h₀ : 0 ∈ I := by simpa [I,f] using hr
  let hy := (A.lift t).2.1
  have hY (z : ℝ × ℝ) (m : ℕ) : X m (Y z) :=
    x_add (x_add (hy m) (x_smul _ (v.property m))) (x_smul _ (w.property m))
  have hCoord (z : ℝ × ℝ) : coordinates 6 (Y z) - coordinates 6 (A.y t) = p z := by
    dsimp [Y,planeFree,p]
    rw [coordinates_add (x_add (hy 6) (x_smul _ (v.property 6))) (x_smul _ (w.property 6)),
      coordinates_add (hy 6) (x_smul _ (v.property 6)),
      coordinates_smul _ (v.property 6), coordinates_smul _ (w.property 6)]
    abel
  have hSmall (z : ℝ × ℝ) (hz : z ∈ I) : xNorm 6 (Y z - A.y t) < r := by
    rw [show Y z - A.y t = z.1 • (v : Amp) + z.2 • (w : Amp) from by
      dsimp [Y,planeFree]; abel]
    have h := xNorm_add_le (x_smul z.1 (v.property 6)) (x_smul z.2 (w.property 6))
    rw [xNorm_smul _ (v.property 6), xNorm_smul _ (w.property 6)] at h
    exact h.trans_lt hz
  have hp : MapsTo p I (ball 0 r) := by
    intro z hz
    rw [mem_ball, dist_zero_right, ← hCoord, ← coordinates_sub (hY z 6) (hy 6)]
    exact (coordinates_norm_le_xNorm (x_sub (hY z 6) (hy 6))).trans_lt (hSmall z hz)
  have hpSmooth : ContDiff ℝ 4 p := by dsimp [p]; fun_prop
  refine ⟨I,hI,h₀,fun z hz => (hR (Y z) (hY z) (hSmall z hz)).2.1,fun q => ?_⟩
  let fZ (z : ℝ × ℝ) := Z (p z) q
  have hfZ : ContDiffOn ℝ 4 fZ I :=
    (ContinuousLinearMap.proj q : (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] ScalarCompletion 6).contDiff.comp_contDiffOn
      (hZ.comp hpSmooth.contDiffOn hp)
  have hCentre : ContDiff ℝ 4 (auxiliarySlot (A.a t) q) :=
    ((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1 4
  refine (((hCentre.comp contDiff_snd).contDiffOn.add
      (dirichletValue_contDiffOn_plane_space 4 hI le_rfl hfZ))).congr ?_
  intro z hz
  have hEq := (hR (Y z.1) (hY z.1) (hSmall z.1 hz.1)).1
  rw [hCoord] at hEq
  change auxiliarySlot (A.solve t (Y z.1)) q z.2 = _
  rw [← hEq, phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
  rfl

private theorem planeScalarMomentum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) (N Epsilon : E × Space3 → ℝ)
    (B : Axis → Axis → E × Space3 → ℝ) (D V : Axis → E × Space3 → ℝ)
    (Pi : E × Space3 → ℝ)
    (hN : ContDiffOn ℝ 2 N (I ×ˢ univ))
    (hE : ContDiffOn ℝ 2 Epsilon (I ×ˢ univ))
    (hB : ∀ i j, ContDiffOn ℝ 2 (B i j) (I ×ˢ univ))
    (hD : ∀ i, ContDiffOn ℝ 2 (D i) (I ×ˢ univ))
    (hV : ∀ i, ContDiffOn ℝ 2 (V i) (I ×ˢ univ))
    (hPi : ContDiffOn ℝ 2 Pi (I ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun p : E × Space3 => ∑ i : Axis,
      partialD (fun x => N (p.1,x) *
        (∑ j : Axis, (Epsilon (p.1,x) * B i j (p.1,x)) * D j (p.1,x))
        + V i (p.1,x) * Pi (p.1,x)) i p.2) (I ×ˢ univ) := by
  refine ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
    jointSpatial hI (n := 1) (F := fun p => N p *
      (∑ j : Axis, (Epsilon p * B i j p) * D j p) + V i p * Pi p) ?_ i
  exact (hN.mul (ContDiffOn.sum fun j _ => (hE.mul (hB i j)).mul (hD j))).add
    ((hV i).mul hPi)

private theorem planeADM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) (γ : ℝ) (H M : E → Metric3)
    (Φ PiField N : E → Function3) (V : E → ScalarModel.Vector3)
    (hH : ∀ i j, ContDiffOn ℝ 4 (fun p => H p.1 p.2 i j) (I ×ˢ univ))
    (hM : ∀ i j, ContDiffOn ℝ 3 (fun p => M p.1 p.2 i j) (I ×ˢ univ))
    (hΦ : ContDiffOn ℝ 4 (fun p => Φ p.1 p.2) (I ×ˢ univ))
    (hPiField : ContDiffOn ℝ 4 (fun p => PiField p.1 p.2) (I ×ˢ univ))
    (hN : ContDiffOn ℝ 4 (fun p => N p.1 p.2) (I ×ˢ univ))
    (hV : ∀ i, ContDiffOn ℝ 4 (fun p => V p.1 i p.2) (I ×ˢ univ))
    (hDetPos : ∀ p ∈ I ×ˢ univ, 0 < (H p.1 p.2).det) :
    (∀ i j, ContDiffOn ℝ 3 (fun p => N p.1 p.2 *
        Hamiltonian.speed γ (H p.1 p.2) (M p.1 p.2) i j +
          Hamiltonian.metricLie (H p.1) (V p.1) p.2 i j) (I ×ˢ univ)) ∧
    (∀ i j, ContDiffOn ℝ 1 (fun p =>
      (momentumLie (M p.1) (V p.1) p.2 -
        ((Real.sqrt (H p.1 p.2).det / γ) • CurvatureChange.load (H p.1) (N p.1) p.2 +
          N p.1 p.2 • pressure γ (H p.1 p.2) (M p.1 p.2) (PiField p.1 p.2)
            (fun k => partialD (Φ p.1) k p.2))) i j) (I ×ˢ univ)) ∧
    ContDiffOn ℝ 2 (fun p => N p.1 p.2 * (PiField p.1 p.2 / √(H p.1 p.2).det) +
      ∑ i, V p.1 i p.2 * partialD (Φ p.1) i p.2) (I ×ˢ univ) ∧
    ContDiffOn ℝ 1 (fun p : E × Space3 => ∑ i : Axis,
      partialD (fun x => N p.1 x * (∑ j : Axis, (√(H p.1 x).det * (H p.1 x)⁻¹ i j) *
        partialD (Φ p.1) j x) + V p.1 i x * PiField p.1 x) i p.2) (I ×ˢ univ) := by
  let U := I ×ˢ (univ : Set Space3)
  have hD (i j k : Axis) : ContDiffOn ℝ 3 (fun p => entryD (H p.1) k i j p.2) U :=
    jointSpatial hI (n := 3) (F := fun p => H p.1 p.2 i j) (hH i j) k
  have hVD (i k : Axis) : ContDiffOn ℝ 3 (fun p => partialD (V p.1 i) k p.2) U :=
    jointSpatial hI (n := 3) (F := fun p => V p.1 i p.2) (hV i) k
  have hND (k : Axis) : ContDiffOn ℝ 3 (fun p => partialD (N p.1) k p.2) U :=
    jointSpatial hI (n := 3) (F := fun p => N p.1 p.2) hN k
  have hDS (i : Axis) : ContDiffOn ℝ 3 (fun p => partialD (Φ p.1) i p.2) U :=
    jointSpatial hI (n := 3) (F := fun p => Φ p.1 p.2) hΦ i
  have hDet : ContDiffOn ℝ 4 (fun p => (H p.1 p.2).det) U := by
    simp only [Matrix.det_apply]
    exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ => hH (σ i) i).const_smul (Equiv.Perm.sign σ)
  have hRoot : ContDiffOn ℝ 4 (fun p => Real.sqrt (H p.1 p.2).det) U :=
    hDet.sqrt (fun p hp => (hDetPos p hp).ne')
  have hRoot₀ (p : E × Space3) (hp : p ∈ U) : Real.sqrt (H p.1 p.2).det ≠ 0 :=
    (Real.sqrt_pos.mpr (hDetPos p hp)).ne'
  have hB (i j : Axis) : ContDiffOn ℝ 4 (fun p => (H p.1 p.2)⁻¹ i j) U := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
    refine (hDet.inv (fun p hp => (hDetPos p hp).ne')).mul ?_
    simp only [Matrix.det_apply]
    refine ContDiffOn.sum fun σ _ => (contDiffOn_prod fun k _ => ?_).const_smul (Equiv.Perm.sign σ)
    by_cases he : σ k = j
    · simp only [he, Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_ne he] using hH (σ k) k
  have hΓ (k i j : Axis) : ContDiffOn ℝ 3 (fun p => gamma3 (H p.1) p.2 k i j) U := by
    simp only [gamma3]
    exact (ContDiffOn.sum fun l _ => ((hB k l).of_le (by decide)).mul
      (((hD l j i).add (hD l i j)).sub (hD i j l))).div_const 2
  have hRic (i j : Axis) : ContDiffOn ℝ 2 (fun p => ricci3 (H p.1) p.2 i j) U := by
    simp only [ricci3]
    refine ContDiffOn.sum fun k _ => (((jointSpatial hI (n := 2) (F := fun p => gamma3 (H p.1) p.2 k i j) (hΓ k i j) k).sub
      (jointSpatial hI (n := 2) (F := fun p => gamma3 (H p.1) p.2 k i k) (hΓ k i k) j)).add (ContDiffOn.sum fun l _ => ?_))
    exact (((hΓ k k l).of_le (by decide)).mul ((hΓ l i j).of_le (by decide))).sub
      (((hΓ k j l).of_le (by decide)).mul ((hΓ l i k).of_le (by decide)))
  have hHess (i j : Axis) : ContDiffOn ℝ 2
      (fun p => CurvatureChange.hessian (H p.1) (N p.1) p.2 i j) U := by
    simp only [CurvatureChange.hessian, Matrix.of_apply]
    exact (jointSpatial hI (n := 2) (F := fun p => partialD (N p.1) j p.2) (hND j) i).sub (ContDiffOn.sum fun k _ =>
      ((hΓ k i j).of_le (by decide)).mul ((hND k).of_le (by decide)))
  have hMetric (i j : Axis) : ContDiffOn ℝ 3
      (fun p => N p.1 p.2 * Hamiltonian.speed γ (H p.1 p.2) (M p.1 p.2) i j +
        Hamiltonian.metricLie (H p.1) (V p.1) p.2 i j) U := by
    have hH₃ (i j : Axis) := (hH i j).of_le (by decide : (3 : ℕ∞ω) ≤ 4)
    have hN₃ := hN.of_le (by decide : (3 : ℕ∞ω) ≤ 4)
    have hV₃ (i : Axis) := (hV i).of_le (by decide : (3 : ℕ∞ω) ≤ 4)
    have hR₃ := hRoot.of_le (by decide : (3 : ℕ∞ω) ≤ 4)
    have hmul : ContDiffOn ℝ 3 (fun p =>
        (∑ k : Axis, (∑ l : Axis, H p.1 p.2 i l * M p.1 p.2 l k) * H p.1 p.2 k j) -
          ((∑ k : Axis, ∑ l : Axis, H p.1 p.2 k l * M p.1 p.2 k l) / 2) * H p.1 p.2 i j) U := by
      refine ContDiffOn.sub ?_ ?_
      · exact ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ =>
          (hH₃ i l).mul (hM l k)).mul (hH₃ k j)
      · exact ((ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
          (hH₃ k l).mul (hM k l)).div_const 2).mul (hH₃ i j)
    have hLie := (ContDiffOn.sum fun k (_ : k ∈ Finset.univ) =>
      (((hV₃ k).mul (hD i j k)).add ((hH₃ k j).mul (hVD k i))).add
        ((hH₃ i k).mul (hVD k j)))
    have hSpeed := hN₃.mul (((contDiffOn_const (c := 2 * γ)).div hR₃ hRoot₀).mul hmul)
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Hamiltonian.speed,
      Matrix.sub_apply, Matrix.mul_apply, dot3, metricLie, lieMetric, Matrix.of_apply,
      entryD, Pi.div_apply] using hSpeed.add hLie
  have hPhi : ContDiffOn ℝ 2 (fun p => N p.1 p.2 * (PiField p.1 p.2 /
      Real.sqrt (H p.1 p.2).det) + ∑ i, V p.1 i p.2 * partialD (Φ p.1) i p.2) U := by
    exact ((hN.of_le (by decide)).mul ((hPiField.of_le (by decide)).div
      (hRoot.of_le (by decide)) hRoot₀)).add (ContDiffOn.sum fun i _ =>
      ((hV i).of_le (by decide)).mul ((hDS i).of_le (by decide)))
  have hPi := planeScalarMomentum hI (fun p => N p.1 p.2) (fun p => √(H p.1 p.2).det)
      (fun i j p => (H p.1 p.2)⁻¹ i j) (fun j p => partialD (Φ p.1) j p.2)
      (fun i p => V p.1 i p.2) (fun p => PiField p.1 p.2)
      (hN.of_le (by decide)) (hRoot.of_le (by decide)) (fun i j => (hB i j).of_le (by decide))
      (fun j => (hDS j).of_le (by decide)) (fun i => (hV i).of_le (by decide))
      (hPiField.of_le (by decide))
  refine ⟨hMetric, ?_,hPhi,hPi⟩
  intro i j
  let B (p : E × Space3) := (H p.1 p.2)⁻¹
  let R (p : E × Space3) := Matrix.of (ricci3 (H p.1) p.2)
  let L (p : E × Space3) := CurvatureChange.hessian (H p.1) (N p.1) p.2
  let D (p : E × Space3) := dyad (fun k => partialD (Φ p.1) k p.2)
    (fun k => partialD (Φ p.1) k p.2)
  have hB₂ (i j : Axis) : ContDiffOn ℝ 2 (fun p => B p i j) U := (hB i j).of_le (by decide)
  have hD₂ (i j : Axis) : ContDiffOn ℝ 2 (fun p => D p i j) U :=
    ((hDS i).of_le (by decide)).mul ((hDS j).of_le (by decide))
  have hRaise (G : (E × Space3) → Mat3)
      (hG : ∀ a b, ContDiffOn ℝ 2 (fun p => G p a b) U) :
      ContDiffOn ℝ 2 (fun p => raised (B p) (G p) i j) U := by
    simp only [Hamiltonian.raised, Matrix.of_apply]
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ((hB₂ i k).mul (hB₂ j l)).mul (hG k l)
  have hDot (G : (E × Space3) → Mat3)
      (hG : ∀ a b, ContDiffOn ℝ 2 (fun p => G p a b) U) :
      ContDiffOn ℝ 2 (fun p => dot3 (B p) (G p)) U := by
    simp only [dot3]
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => (hB₂ k l).mul (hG k l)
  have hScalar : ContDiffOn ℝ 2 (fun p => scalar3 (H p.1) p.2) U :=
    hDot R hRic
  have hLoad : ContDiffOn ℝ 2 (fun p => CurvatureChange.load
      (H p.1) (N p.1) p.2 i j) U := by
    simp only [CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact (((hN.of_le (by decide)).mul ((hRaise R hRic).sub
      ((hScalar.div_const 2).mul (hB₂ i j)))).add
      (((hDot L hHess).mul (hB₂ i j)).sub (hRaise L hHess)))
  have hH₂ (i j : Axis) : ContDiffOn ℝ 2 (fun p => H p.1 p.2 i j) U :=
    (hH i j).of_le (by decide)
  have hM₂ (i j : Axis) : ContDiffOn ℝ 2 (fun p => M p.1 p.2 i j) U :=
    (hM i j).of_le (by decide)
  have hTrace : ContDiffOn ℝ 2 (fun p => dot3 (H p.1 p.2) (M p.1 p.2)) U :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => (hH₂ k l).mul (hM₂ k l)
  have hSquare : ContDiffOn ℝ 2 (fun p => square (H p.1 p.2) (M p.1 p.2)) U := by
    simp only [square, dot3, Matrix.mul_apply]
    exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => (hM₂ k l).mul
      (ContDiffOn.sum fun b _ => (ContDiffOn.sum fun a _ =>
        (hH₂ k a).mul (hM₂ a b)).mul (hH₂ b l))).sub ((hTrace.pow 2).div_const 2)
  have hv₂ : ContDiffOn ℝ 2 (fun p => Real.sqrt (H p.1 p.2).det) U :=
    hRoot.of_le (by decide)
  have hPressure : ContDiffOn ℝ 2 (fun p => pressure γ
      (H p.1 p.2) (M p.1 p.2) (PiField p.1 p.2) (fun k => partialD (Φ p.1) k p.2) i j) U := by
    simp only [pressure, gradPair_eq, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    change ContDiffOn ℝ 2 (fun p => _ + Real.sqrt (H p.1 p.2).det *
      (((dot3 (B p) (D p) - (PiField p.1 p.2 / Real.sqrt (H p.1 p.2).det)^2) / 4)
        * B p i j - (1 / 2 : ℝ) * raised (B p) (D p) i j)) U
    have hPi₂ : ContDiffOn ℝ 2 (fun p => PiField p.1 p.2) U :=
      hPiField.of_le (by decide)
    have hMatter := (hDot D hD₂).sub ((hPi₂.div hv₂ hRoot₀).pow 2)
    exact ((((contDiffOn_const (c := γ)).div hv₂ hRoot₀).mul
      (((contDiffOn_const.mul (ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ =>
        (hM₂ i l).mul (hH₂ l k)).mul (hM₂ k j))).sub
      (hTrace.mul (hM₂ i j))).sub ((hSquare.div_const 2).mul (hB₂ i j)))).add
      (hv₂.mul (((hMatter.div_const 4).mul (hB₂ i j)).sub
        ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hRaise D hD₂)))))
  have hLie : ContDiffOn ℝ 2 (fun p => momentumLie (M p.1) (V p.1) p.2 i j) U := by
    simp only [momentumLie, Matrix.of_apply]
    exact ContDiffOn.sum fun k _ => (((((hV k).of_le (by decide)).mul
      (jointSpatial hI (n := 2) (F := fun p => M p.1 p.2 i j) (hM i j) k)).add
      (((hVD k k).of_le (by decide)).mul (hM₂ i j))).sub
      ((hM₂ k j).mul ((hVD i k).of_le (by decide)))).sub
      ((hM₂ i k).mul ((hVD j k).of_le (by decide)))
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h := hLie.sub (((hv₂.div_const γ).mul hLoad).add
    ((hN.of_le (by decide : (2 : ℕ∞ω) ≤ 4)).mul hPressure))
  exact h.of_le (by decide)

private theorem radial_plane_primitive_rows (A : Canonical.BH.Continuation g J) (t : ℝ)
    (v w : smoothEnergies) :
    ∃ I : Set (ℝ × ℝ), IsOpen I ∧ 0 ∈ I ∧
      (∀ i j, ContDiffOn ℝ 2 (fun p => units.kappa⁻¹ * (planeGenerator A t v w p).metric i j)
        (I ×ˢ univ)) ∧
      (∀ i j, ContDiffOn ℝ 1 (fun p => units.kappa * (planeGenerator A t v w p).momentum i j)
        (I ×ˢ univ)) ∧
      ContDiffOn ℝ 2 (fun p => (planeGenerator A t v w p).phi) (I ×ˢ univ) ∧
      ContDiffOn ℝ 1 (fun p => (planeGenerator A t v w p).pi) (I ×ˢ univ) := by
  obtain ⟨I,hI,h₀,hSta,hAux⟩ := radial_plane_graph A t v w
  let U : Set ((ℝ × ℝ) × Space3) := I ×ˢ univ
  let Y := planeFree A t v w
  let F (z : ℝ × ℝ) := Energy.data (Y z)
  let a (z : ℝ × ℝ) := A.solve t (Y z)
  let H (z : ℝ × ℝ) := (F z).metric units (Energy.potentials (a z))
  let M (z : ℝ × ℝ) := (F z).momentum units (Energy.potentials (a z))
  let N (z : ℝ × ℝ) : Function3 := 1 + (a z).2.1
  let V (z : ℝ × ℝ) := (a z).2.2
  let hy := (A.lift t).2.1
  have hY (z : ℝ × ℝ) : SmoothEnergy (Y z) :=
    fun m => x_add (x_add (hy m) (x_smul _ (v.property m))) (x_smul _ (w.property m))
  have hPos (c : Component) : ContDiffOn ℝ 4 (fun p => position (Y p.1) c p.2) U := by
    have he : (fun p : (ℝ × ℝ) × Space3 => position (Y p.1) c p.2) =
        fun p => (position (A.y t) c p.2 + p.1.1 * position v c p.2) +
          p.1.2 * position w c p.2 := by
      funext p
      rw [show Y p.1 = (A.y t + p.1.1 • (v : Amp)) + p.1.2 • (w : Amp) from rfl,
        (massRay_freeField_affine (x_add (hy 2) (x_smul _ (v.property 2)))
          (w.property 2) p.1.2).1 c, (massRay_freeField_affine (hy 2) (v.property 2) p.1.1).1 c]
      rfl
    rw [he]
    exact ((((position_smooth_order hy c 4).comp contDiff_snd).add
      ((contDiff_fst.comp contDiff_fst).mul ((position_smooth_order v.property c 4).comp
      contDiff_snd))).add ((contDiff_snd.comp contDiff_fst).mul
      ((position_smooth_order w.property c 4).comp contDiff_snd))).contDiffOn
  have hVel (c : Component) : ContDiffOn ℝ 4 (fun p => velocity (Y p.1) c p.2) U := by
    have he : (fun p : (ℝ × ℝ) × Space3 => velocity (Y p.1) c p.2) =
        fun p => (velocity (A.y t) c p.2 + p.1.1 * velocity v c p.2) +
          p.1.2 * velocity w c p.2 := by
      funext p
      rw [show Y p.1 = (A.y t + p.1.1 • (v : Amp)) + p.1.2 • (w : Amp) from rfl,
        (massRay_freeField_affine (x_add (hy 2) (x_smul _ (v.property 2)))
          (w.property 2) p.1.2).2 c, (massRay_freeField_affine (hy 2) (v.property 2) p.1.1).2 c]
      rfl
    rw [he]
    exact ((((velocity_smooth_order hy c 4).comp contDiff_snd).add
      ((contDiff_fst.comp contDiff_fst).mul ((velocity_smooth_order v.property c 4).comp
      contDiff_snd))).add ((contDiff_snd.comp contDiff_fst).mul
      ((velocity_smooth_order w.property c 4).comp contDiff_snd))).contDiffOn
  have hH (i j : Axis) : ContDiffOn ℝ 4 (fun p => H p.1 p.2 i j) U := by
    change ContDiffOn ℝ 4 (fun p => (1 + auxiliarySlot (a p.1) (false,none) p.2) * kr i j +
      units.kappa * position (Y p.1) (tt i j) p.2) U
    exact ((contDiffOn_const.add (hAux _)).mul contDiffOn_const).add
      (contDiffOn_const.mul (hPos _))
  have hA (q : AuxiliarySlot) (i : Axis) : ContDiffOn ℝ 3
      (fun p => partialD (auxiliarySlot (a p.1) q) i p.2) U :=
    jointSpatial hI (n := 3) (F := fun p => auxiliarySlot (a p.1) q p.2) (hAux q) i
  have hM (i j : Axis) : ContDiffOn ℝ 3 (fun p => M p.1 p.2 i j) U := by
    have hv : ContDiffOn ℝ 3 (fun p => velocity (Y p.1) (tt i j) p.2) U :=
      (hVel (tt i j)).of_le (by decide)
    have hs : ContDiffOn ℝ 3 (fun p => ∑ k : Axis,
        partialD (auxiliarySlot (a p.1) (false,some k)) k p.2) U :=
      ContDiffOn.sum fun k _ => hA (false,some k) k
    have hp := (((hv.div_const units.kappa).add (hA (false,some j) i)).add
      (hA (false,some i) j)).sub ((contDiffOn_const (c := (2 / 3 * kr i j))).mul hs)
    simpa only [M, F, Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials,
      auxiliarySlot] using hp
  have hN : ContDiffOn ℝ 4 (fun p => N p.1 p.2) U := by
    simpa only [N, a, Y, Pi.add_apply, Pi.one_apply, auxiliarySlot] using
      (contDiffOn_const (c := (1 : ℝ))).add (hAux (true,none))
  have hV (i : Axis) : ContDiffOn ℝ 4 (fun p => V p.1 i p.2) U :=
    hAux (true,some i)
  have hDetPos (p : (ℝ × ℝ) × Space3) (hp : p ∈ U) : 0 < (H p.1 p.2).det :=
    ((Energy.regularPoint_of_stationary (hSta p.1 hp.1) (hY p.1)).positive p.2).det_pos
  obtain ⟨Q,P,Phi,Pi⟩ := planeADM hI units.gamma H M (fun z => (F z).phi) (fun z => (F z).pi) N V
    hH hM (hPos sc) (hVel sc) hN hV hDetPos
  refine ⟨I,hI,h₀,fun i j => ?_,fun i j => ?_,Phi,?_⟩
  · simpa only [planeGenerator, Hamiltonian.generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      using (contDiffOn_const (c := units.kappa⁻¹)).mul ((Q i j).of_le (by decide : (2 : ℕ∞ω) ≤ 3))
  · exact (contDiffOn_const (c := units.kappa)).mul (P i j)
  · change ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × Space3 =>
      divergence (scalarFlow (H p.1) (F p.1) (N p.1) (V p.1)) p.2) U
    change ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × Space3 => ∑ i : Axis,
      partialD (fun x => N p.1 x * (∑ j : Axis, densInv (H p.1) x i j *
        partialD (F p.1).phi j x) + V p.1 i x * (F p.1).pi x) i p.2) U
    simpa only [densInv, Matrix.smul_apply, smul_eq_mul] using Pi

/-- One component of the four physical rows before TT projection. -/
def radialAffineRow (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (c : Component) (b : Option Axis) (s : ℝ) (x : Space3) : ℝ :=
  match c with
  | .inr _ => radialAffineScalarRate A t w b s x
  | .inl (i,j) => match b with
    | none => units.kappa * (radialAffineGenerator A t w s x).momentum i j
    | some a => partialD (fun y => units.kappa⁻¹ * (radialAffineGenerator A t w s y).metric i j) a x

private def planeRow (A : Canonical.BH.Continuation g J) (t : ℝ)
    (v w : Amp) (c : Component) (b : Option Axis) (p : (ℝ × ℝ) × Space3) : ℝ :=
  match c, b with
  | .inr _, none => (planeGenerator A t v w p).pi
  | .inr _, some a => partialD (fun x => (planeGenerator A t v w (p.1,x)).phi) a p.2
  | .inl (i,j), none => units.kappa * (planeGenerator A t v w p).momentum i j
  | .inl (i,j), some a =>
    partialD (fun x => units.kappa⁻¹ * (planeGenerator A t v w (p.1,x)).metric i j) a p.2

/-- The pointwise derivative of every physical row is a common linear
functional of the two coefficients on the literal selected stationary plane. -/
theorem radial_affine_plane_derivative (A : Canonical.BH.Continuation g J) (t : ℝ)
    (v w : smoothEnergies) (c : Component) (b : Option Axis) (x : Space3) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, ∀ q : ℝ × ℝ,
      HasDerivAt (fun s => radialAffineRow A t (q.1 • (v : Amp) + q.2 • (w : Amp)) c b s x)
        (L q) 0 := by
  obtain ⟨I,hI,h₀,hQ,hP,hPhi,hPi⟩ := radial_plane_primitive_rows A t v w
  have hRow : ContDiffOn ℝ 1 (planeRow A t v w c b) (I ×ˢ univ) := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · cases b with
      | none => exact hP i j
      | some a =>
        exact jointSpatial hI (n := 1)
          (F := fun p => units.kappa⁻¹ * (planeGenerator A t v w p).metric i j) (hQ i j) a
    · cases b with
      | none => exact hPi
      | some a =>
        exact jointSpatial hI (n := 1)
          (F := fun p => (planeGenerator A t v w p).phi) hPhi a
  have hD : DifferentiableAt ℝ (planeRow A t v w c b) (0,x) :=
    (hRow.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨h₀,mem_univ _⟩)).differentiableAt_one
  let D := fderiv ℝ (planeRow A t v w c b) (0,x)
  let incl : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × Space3 := ContinuousLinearMap.inl ℝ _ _
  refine ⟨D ∘L incl,fun q => ?_⟩
  have hLine : HasDerivAt (fun s : ℝ => (s • q,x)) (q,0) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const q).prodMk (hasDerivAt_const 0 x))
  have h := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  have he (y : Space3) :
      planeGenerator A t v w (s • q,y) =
        radialAffineGenerator A t (q.1 • (v : Amp) + q.2 • (w : Amp)) s y := by
    have hFree : planeFree A t v w (s • q) = A.y t + s • (q.1 • (v : Amp) + q.2 • (w : Amp)) := by
      simp only [planeFree, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, add_assoc]
      rfl
    unfold planeGenerator radialAffineGenerator
    rw [hFree]
  rcases c with ⟨i,j⟩ | ⟨⟩ <;> cases b <;>
    simp only [Function.comp_apply, planeRow, radialAffineRow, radialAffineScalarRate, he]

end QG.Scalar.Geometry.Dirichlet
