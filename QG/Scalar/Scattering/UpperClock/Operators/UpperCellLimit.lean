import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
import QG.Scalar.Scattering.Delay.DelayStrongExponential
import QG.Scalar.Scattering.Delay.DelayQuarticFree
import QG.Scalar.Scattering.Collision.Generators.CollisionRemainder

/-! Strong signed limits of the bounded count compressions of one upper cell. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition LogMass RadialDelay RadialGroup QG.Scalar.Scattering

open private cellCountP countP countCoreInput cellCountP_count cellCountP_contract
  cellCountP_cell upperCellCountCut_apply from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
open private collisionColumn collisionColumn_graph cellRadial_cell_left generator_cell_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private delayFreeConjugate_bound tendsto_apply_uniformly_bounded
  from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}
variable {p : Packets x} {A : CollisionData}

private theorem upperFree_graph (g : GeneratorLaw p A false) (t : ℝ) {v w : x.H.E}
    (h : Graph x.K.operator v w) : Graph x.K.operator (x.F.free t v) (x.F.free t w) := by
  have hU (s : ℝ) (z : x.H.E) : collisionUnitary x s z = x.K.bounded (wave s) z := rfl
  have hc (s : ℝ) (z : x.H.E) :
      collisionUnitary x s (x.F.free t z) = x.F.free t (collisionUnitary x s z) :=
    QG.Spectral.transportBounded (collision_energy g s) (forwardBB c.hbar t) z
  have hd := ((x.F.free t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((stoneOfGroup x.K hU).2 v w).mpr h)
  apply ((stoneOfGroup x.K hU).2 _ _).mp
  change HasDerivAt (fun s : ℝ => x.F.free t (collisionUnitary x s v))
    (x.F.free t (Complex.I • w)) 0 at hd
  simpa only [← hc, map_smul] using hd

private theorem upperCellCount_free (j N : ℕ) (t : ℝ) (v : x.H.E) :
    cellCountP x M j N (x.F.free t v) = x.F.free t (cellCountP x M j N v) := by
  change cellProjection x M j (countP x N (x.F.free t v)) = _
  rw [show countP x N (x.F.free t v) = x.F.free t (countP x N v) from
    delay_number_free_commute _ measurableSet_Iic t v]
  exact delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) t _

private def cellCollisionColumn (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) : Op x.H :=
  let C := collisionColumn g (1 : Op x.H) (fun _ h => by simpa only [one_apply_eq_self] using h)
  (C.comp (countCoreInput x M j N)).mkContinuous (hK.C * ((N : ℝ) + 1)) fun v => by
    have hv := collisionColumn_graph g (1 : Op x.H)
      (fun _ h => by simpa only [one_apply_eq_self] using h) (countCoreInput x M j N v)
    rw [one_apply_eq_self] at hv
    have hn := (hK.bound N (cellCountP_count x M j N v)
      (cellProjection_boundedEnergy x M j (countP x N v)) hv).2
    exact hn.trans (mul_le_mul_of_nonneg_left (cellCountP_contract x M j N v)
      (mul_nonneg hK.nonneg (by positivity)))

private theorem cellCollisionColumn_graph (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) (v : x.H.E) :
    Graph x.K.operator (cellCountP x M j N v) (cellCollisionColumn g j N hK v) := by
  have h := collisionColumn_graph g (1 : Op x.H)
    (fun _ h => by simpa only [one_apply_eq_self] using h) (countCoreInput x M j N v)
  rw [one_apply_eq_self] at h
  exact h

private theorem cellCollisionColumn_free (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) (t : ℝ) (v : x.H.E) :
    cellCollisionColumn g j N hK (x.F.free t v) = x.F.free t (cellCollisionColumn g j N hK v) := by
  have h := cellCollisionColumn_graph g j N hK (x.F.free t v)
  rw [upperCellCount_free j N t v] at h
  exact QG.Spectral.graphUnique h (upperFree_graph g t (cellCollisionColumn_graph g j N hK v))

private theorem cellCollisionColumn_inCell (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) (v : x.H.E) :
    cellProjection x M j (cellCollisionColumn g j N hK v) = cellCollisionColumn g j N hK v := by
  have h := cellCollisionColumn_graph g j N hK v
  have h' := generator_cell_graph (M := M) g j h
  rw [cellCountP_cell] at h'
  exact QG.Spectral.graphUnique h' h

theorem lowCount_complement (v : x.H.E) : finiteCount x 1 (v - fockHighCountProjection x.F v) := by
  apply (finiteCount_iff 1 _).mpr
  intro n hn
  filter_upwards [fock_wave_sub x.F n v (fockHighCountProjection x.F v), fockHighCountProjection_wave_high x.F (by omega : 2 ≤ n) v]
    with k hsub hhigh
  rw [hsub, Pi.sub_apply, hhigh, sub_self, Pi.zero_apply]

private theorem upperCellCount_fixes (j N : ℕ) {v : x.H.E}
    (hE : cellProjection x M j v = v) (hN : finiteCount x N v) :
    cellCountP x M j N v = v := by
  change cellProjection x M j (countP x N v) = v
  rw [show countP x N v = v from hN, hE]

private theorem cellCollisionColumn_high_right (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) (v : x.H.E) :
    cellCollisionColumn g j N hK (fockHighCountProjection x.F v) = cellCollisionColumn g j N hK v := by
  let z := v - fockHighCountProjection x.F v
  have hN : finiteCount x 1 (cellCountP x M j N z) := by
    have hc : Commute (countP x N) (countP x 1) := by
      unfold countP
      rw [Commute, SemiconjBy, ← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic,
        ← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_comm]
    apply cellProjection_count x M j 1
    change countP x 1 (countP x N z) = countP x N z
    rw [← mul_apply_eq_comp, hc.eq.symm, mul_apply_eq_comp,
      show countP x 1 z = z from lowCount_complement v]
  have hz := QG.Spectral.graphUnique (cellCollisionColumn_graph g j N hK z) (g.2.2.2 _ hN)
  change cellCollisionColumn g j N hK (v - fockHighCountProjection x.F v) = 0 at hz
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem cellCollisionColumn_high_left (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) (v : x.H.E) :
    fockHighCountProjection x.F (cellCollisionColumn g j N hK v) = cellCollisionColumn g j N hK v := by
  let y := cellCollisionColumn g j N hK v
  let L : Op x.H := 1 - fockHighCountProjection x.F
  have hA : L.adjoint = L := by
    change star (1 - fockHighCountProjection x.F) = 1 - fockHighCountProjection x.F
    rw [star_sub, star_one, (fockHighCountProjection_selfAdjoint x.F).star_eq]
  have hz : L y = 0 := by
    apply ext_inner_left ℂ
    intro z
    have he := ContinuousLinearMap.adjoint_inner_right L z y
    rw [hA] at he
    rw [he, inner_zero_right]
    have hlow : Graph x.K.operator (L z) 0 := g.2.2.2 _ (lowCount_complement z)
    have hhigh := cellCollisionColumn_graph g j N hK v
    have hsym := realSymmetric x.K measurable_id
      ⟨L z, hlow.choose⟩ ⟨cellCountP x M j N v, hhigh.choose⟩
    change ⟪x.K.operator ⟨L z, _⟩, cellCountP x M j N v⟫_ℂ =
      ⟪L z, x.K.operator ⟨cellCountP x M j N v, _⟩⟫_ℂ at hsym
    rw [hlow.choose_spec, hhigh.choose_spec, inner_zero_left] at hsym
    exact hsym.symm
  change y - fockHighCountProjection x.F y = 0 at hz
  exact (sub_eq_zero.mp hz).symm

private theorem cellCollisionColumn_eq (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) {v w : x.H.E}
    (hv : cellProjection x M j v = v) (hn : finiteCount x N v)
    (hw : Graph x.K.operator v w) : cellCollisionColumn g j N hK v = w := by
  have h := cellCollisionColumn_graph g j N hK v
  rw [upperCellCount_fixes j N hv hn] at h
  exact QG.Spectral.graphUnique h hw

private theorem upperCellCountCut_formula (g : GeneratorLaw p A false) (R : Data d V)
    (j N : ℕ) (hK : CollisionCellBound x M j) (v : x.H.E) :
    let D := compress d V R.frame j
    let B := cellRadial (M := M) R.total j
    let E := cellCountP x M j N
    let K := cellCollisionColumn g j N hK
    Complex.I • upperCellCountCut g R.frame (compressionCount_of_data R) R.total j hK N v =
      (-(1 / 4 : ℂ)) • E (D.adjoint (B (K (D (E v))) + K (B (D (E v))))) := by
  let hc := compressionCount_of_data R
  let D := compress d V R.frame j
  let B := cellRadial (M := M) R.total j
  let E := cellCountP x M j N
  let K := cellCollisionColumn g j N hK
  let u := countCoreInput x M j N v
  let hD (w : x.H.E) (hw : w ∈ collisionCore x) := compress_collisionCore R.frame hc j hw
  let hBD (w : x.H.E) (hw : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) R.total j (hD w hw)
  have hn := compress_finiteCount R.frame hc j N (cellCountP_count x M j N v)
  have h₁ := cellCollisionColumn_eq g j N hK
    (compress_cell_fixed R.frame j (cellCountP_cell x M j N v)) hn
    (collisionColumn_graph g D hD u)
  have h₂ := cellCollisionColumn_eq g j N hK (cellRadial_cell_left R.total j (D u))
    (cellRadial_finiteCount (M := M) R.total j N hn) (collisionColumn_graph g (B * D) hBD u)
  change Complex.I • upperCellCountCut g R.frame hc R.total j hK N v =
    (-(1 / 4 : ℂ)) • E (D.adjoint (B (K (D (E v))) + K (B (D (E v)))))
  rw [upperCellCountCut_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  change E ((-(1 / 4 : ℂ)) • D.adjoint
      (B (collisionColumn g D hD u) + collisionColumn g (B * D) hBD u)) = _
  rw [map_smul, ← h₁, ← h₂]
  rfl

open private cellCountP_right from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup

private theorem upperConjugate_mul (B C : Op x.H) (t : ℝ) (v : x.H.E) :
    delayFreeConjugate x (B * C) t v =
      delayFreeConjugate x B t (delayFreeConjugate x C t v) := by
  simp only [delayFreeConjugate_apply, mul_apply_eq_comp, delay_free_cancel]

private theorem upperConjugate_one_sub (out : Bool) {L : Op x.H}
    (hL : CellFrame.decaysOnFree x L) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (1 - L) t v) (times out) (𝓝 v) := by
  have hz : Tendsto (fun t => x.F.free (-t) (L (x.F.free t v))) (times out) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [free_norm, norm_zero, times] using (hL out v).norm
  have h := (tendsto_const_nhds (x := v)).sub hz
  rw [sub_zero] at h
  apply h.congr
  intro t
  have hinv : x.F.free (-t) (x.F.free t v) = v := by
    simpa only [neg_neg] using delay_free_cancel x (-t) v
  simp only [delayFreeConjugate_apply, sub_apply, one_apply_eq_self, map_sub, hinv]

private theorem upperCompress_tendsto (R : Data d V) (j : ℕ) (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (compress d V R.frame j) t v) (times out) (𝓝 v) ∧
      Tendsto (fun t => delayFreeConjugate x (compress d V R.frame j).adjoint t v)
        (times out) (𝓝 v) := by
  let P := protectedSpace V R.frame j
  let L := LI x d j
  have hP := upperConjugate_one_sub out (R.delay j).2.2.2.2.2.1 v
  have hL := upperConjugate_one_sub out (R.delay j).2.2.2.2.2.2 v
  have hPstar : P.adjoint = P := (R.delay j).1.1.star_eq
  have hLstar : L.adjoint = L := (IsSelfAdjoint.of_nonneg (R.delay j).2.1).star_eq
  constructor
  · apply (tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x (1 - L)) hP hL).congr
    exact fun t => (upperConjugate_mul (1 - L) (1 - P) t v).symm
  · change Tendsto (fun t => delayFreeConjugate x ((1 - L) * (1 - P)).adjoint t v) _ _
    have he : ((1 - L) * (1 - P)).adjoint = (1 - P) * (1 - L) := by
      change star ((1 - L) * (1 - P)) = _
      rw [star_mul, star_sub, star_sub, star_one, show star P = P from hPstar,
        show star L = L from hLstar]
    rw [he]
    apply (tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x (1 - P)) hL hP).congr
    exact fun t => (upperConjugate_mul (1 - P) (1 - L) t v).symm

private theorem upperRadial_tendsto (R : Data d V) (j : ℕ) (out : Bool) (v : x.H.E) :
    let s := if out then Complex.I else -Complex.I
    let P := cellProjection x M j
    Tendsto (fun t => delayFreeConjugate x (cellRadial (M := M) R.total j) t v) (times out)
      (𝓝 (s • P (fockHighCountProjection x.F (P v)))) := by
  let P := cellProjection x M j
  let T := occupationRadialCarrier x ϑ (fun n => some (d.d n)) R.total.widthValid
  have h := occupationRadialCarrier_free_conjugates T
    (occupationRadialCarrier_restScreen x ϑ _) out (P v)
  have h' := (P.continuous.tendsto _).comp h
  change Tendsto _ _ (𝓝 (P (_ • _))) at h'
  rw [map_smul] at h'
  apply h'.congr
  intro t
  change P (x.F.free (-t) (T.op (x.F.free t (P v)))) =
    x.F.free (-t) (P (R.total.op (P (x.F.free t v))))
  have hp (r : ℝ) (w : x.H.E) : P (x.F.free r w) = x.F.free r (P w) :=
    delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) r w
  rw [← hp t v, hp (-t), R.total.op_unique T]

private theorem cellCollisionColumn_cell_right (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) (v : x.H.E) :
    cellCollisionColumn g j N hK (cellProjection x M j v) = cellCollisionColumn g j N hK v := by
  have h := cellCollisionColumn_graph g j N hK (cellProjection x M j v)
  rw [show cellCountP x M j N (cellProjection x M j v) = cellCountP x M j N v from
    DFunLike.congr_fun (cellCountP_right x M j N) v] at h
  exact QG.Spectral.graphUnique h (cellCollisionColumn_graph g j N hK v)

private theorem cellCollisionColumn_cut_right (g : GeneratorLaw p A false) (j N : ℕ)
    (hK : CollisionCellBound x M j) (v : x.H.E) :
    cellCollisionColumn g j N hK (cellCountP x M j N v) = cellCollisionColumn g j N hK v := by
  exact cellCollisionColumn_eq g j N hK (cellCountP_cell x M j N v)
    (cellCountP_count x M j N v) (cellCollisionColumn_graph g j N hK v)

/-- At fixed cell and count cut the limit is the physical signed collision generator,
compressed with the same cut at input and output. -/
theorem upperCellCountCut_free_tendsto (g : GeneratorLaw p A false) (R : Data d V)
    (j N : ℕ) (hK : CollisionCellBound x M j) (out : Bool) (v : x.H.E) :
    let phase : ℂ := if out then -Complex.I / 2 else Complex.I / 2
    Tendsto (fun t => delayFreeConjugate x
      (Complex.I • upperCellCountCut g R.frame (compressionCount_of_data R) R.total j hK N) t v)
      (times out) (𝓝 (phase • cellCountP x M j N (cellCollisionColumn g j N hK v))) := by
  let s : ℂ := if out then Complex.I else -Complex.I
  let D := compress d V R.frame j
  let B := cellRadial (M := M) R.total j
  let P := cellProjection x M j
  let E := cellCountP x M j N
  let K := cellCollisionColumn g j N hK
  let F (L : Op x.H) (t : ℝ) := delayFreeConjugate x L t
  have hE t w : F E t w = E w := by
    have hinv : x.F.free (-t) (x.F.free t (E w)) = E w := by
      simpa only [neg_neg] using delay_free_cancel x (-t) (E w)
    change x.F.free (-t) (E (x.F.free t w)) = E w
    rw [upperCellCount_free j N, hinv]
  have hK' t w : F K t w = K w := by
    have hinv : x.F.free (-t) (x.F.free t (K w)) = K w := by
      simpa only [neg_neg] using delay_free_cancel x (-t) (K w)
    change x.F.free (-t) (K (x.F.free t w)) = K w
    rw [cellCollisionColumn_free, hinv]
  have hD := (upperCompress_tendsto R j out (E v)).1
  have hKD := ((K.continuous.tendsto _).comp hD).congr fun t =>
    (hK' t (F D t (E v))).symm
  have h₁ := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x B) hKD
    (upperRadial_tendsto R j out (K (E v)))
  have h₂ := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x B) hD
    (upperRadial_tendsto R j out (E v))
  have h₂' := ((K.continuous.tendsto _).comp h₂).congr fun t =>
    (hK' t (F B t (F D t (E v)))).symm
  have h₁lim : s • P (fockHighCountProjection x.F (P (K (E v)))) = s • K v := by
    rw [cellCollisionColumn_cut_right, cellCollisionColumn_inCell, cellCollisionColumn_high_left,
      cellCollisionColumn_inCell]
  have h₂lim : K (s • P (fockHighCountProjection x.F (P (E v)))) = s • K v := by
    rw [map_smul, cellCountP_cell, cellCollisionColumn_cell_right, cellCollisionColumn_high_right,
      cellCollisionColumn_cut_right]
  change Tendsto _ _ (𝓝 (s • P (fockHighCountProjection x.F (P (K (E v)))))) at h₁
  change Tendsto _ _ (𝓝 (K (s • P (fockHighCountProjection x.F (P (E v)))))) at h₂'
  rw [h₁lim] at h₁
  rw [h₂lim] at h₂'
  have hsum := h₁.add h₂'
  have hlast := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x D.adjoint) hsum
    (upperCompress_tendsto R j out (s • K v + s • K v)).2
  have hout := ((E.continuous.tendsto _).comp hlast).const_smul (-(1 / 4 : ℂ))
  have hphase : (-(1 / 4 : ℂ)) • E (s • K v + s • K v) =
      (if out then -Complex.I / 2 else Complex.I / 2) • E (K v) := by
    rw [map_add, map_smul, ← add_smul, smul_smul]
    congr 1
    cases out <;> simp [s] <;> ring
  rw [hphase] at hout
  refine hout.congr fun t => ?_
  change (-(1 / 4 : ℂ)) • E (F D.adjoint t
    (F B t (F K t (F D t (E v))) + F K t (F B t (F D t (E v))))) = _
  have he := upperCellCountCut_formula g R j N hK (x.F.free t v)
  change (Complex.I • upperCellCountCut g R.frame (compressionCount_of_data R) R.total j hK N)
      (x.F.free t v) =
    (-(1 / 4 : ℂ)) • E (D.adjoint
      (B (K (D (E (x.F.free t v)))) + K (B (D (E (x.F.free t v)))))) at he
  have hr (a b : x.H.E) : (x.F.free t) (x.F.free (-t) a + x.F.free (-t) b) = a + b := by
    rw [map_add, delay_free_cancel, delay_free_cancel]
  have hEt (r : ℝ) (w : x.H.E) : E (x.F.free r w) = x.F.free r (E w) :=
    upperCellCount_free j N r w
  change _ = x.F.free (-t)
    ((Complex.I • upperCellCountCut g R.frame (compressionCount_of_data R) R.total j hK N)
      (x.F.free t v))
  rw [he, map_smul, hEt t v]
  simp only [F, delayFreeConjugate_apply, delay_free_cancel, hr, hEt]

end QG.Canonical.UpperClock
