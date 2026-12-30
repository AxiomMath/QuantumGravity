import QG.Scalar.Laboratory.Paths.PathMemoryComplete
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Joining two ordinary coordinate Weyl representations in their true product. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Fields

open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete

variable {n m : ℕ}

/-- Concatenate two coordinate vectors in the order of the two oscillator factors. -/
def joinCoord (q : Coord n) (p : Coord m) : Coord (n+m) :=
  WithLp.toLp 2 (Fin.addCases q p)

theorem joinCoord_left (q : Coord n) (p : Coord m) (i : Fin n) :
    joinCoord q p (Fin.castAdd m i) = q i := by
  simp only [joinCoord, WithLp.ofLp_toLp, Fin.addCases_left]

theorem joinCoord_right (q : Coord n) (p : Coord m) (i : Fin m) :
    joinCoord q p (Fin.natAdd n i) = p i := by
  simp only [joinCoord, WithLp.ofLp_toLp, Fin.addCases_right]

theorem joinCoord_zero : joinCoord (0 : Coord n) (0 : Coord m) = 0 := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => joinCoord_left _ _ i, fun i => joinCoord_right _ _ i⟩

private theorem joinCoord_add (q u : Coord n) (p v : Coord m) :
    joinCoord (q+u) (p+v) = joinCoord q p + joinCoord u v := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => by simp only [joinCoord_left, PiLp.add_apply],
    fun i => by simp only [joinCoord_right, PiLp.add_apply]⟩

private theorem joinCoord_neg (q : Coord n) (p : Coord m) :
    joinCoord (-q) (-p) = -joinCoord q p := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => by simp only [joinCoord_left, PiLp.neg_apply],
    fun i => by simp only [joinCoord_right, PiLp.neg_apply]⟩

private theorem joinCoord_onto (x : Coord (n+m)) : ∃ q p, joinCoord q p = x := by
  refine ⟨WithLp.toLp 2 (fun i => x (Fin.castAdd m i)),
    WithLp.toLp 2 (fun i => x (Fin.natAdd n i)), ?_⟩
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => joinCoord_left _ _ i, fun i => joinCoord_right _ _ i⟩

private theorem joinCoord_inner (q : Coord n) (p : Coord m) (u : Coord n) (v : Coord m) :
    ⟪joinCoord q p, joinCoord u v⟫_ℝ = ⟪q,u⟫_ℝ + ⟪p,v⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, joinCoord_left, joinCoord_right]

private def joinPhase (a : PhaseSpace n) (b : PhaseSpace m) : PhaseSpace (n+m) :=
  WithLp.toLp 2 (joinCoord a.fst b.fst, joinCoord a.snd b.snd)

private theorem joinPhase_zero : joinPhase (0 : PhaseSpace n) (0 : PhaseSpace m) = 0 := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext joinCoord_zero joinCoord_zero

private theorem joinPhase_add (a : PhaseSpace n) (b : PhaseSpace m) (u : PhaseSpace n) (v : PhaseSpace m) :
    joinPhase (a+u) (b+v) = joinPhase a b + joinPhase u v := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> apply joinCoord_add

private theorem joinPhase_neg (a : PhaseSpace n) (b : PhaseSpace m) :
    joinPhase (-a) (-b) = -joinPhase a b := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> apply joinCoord_neg

private theorem joinPhase_onto (z : PhaseSpace (n+m)) : ∃ a b, joinPhase a b = z := by
  obtain ⟨q,p,hq⟩ := joinCoord_onto z.fst
  obtain ⟨u,v,hu⟩ := joinCoord_onto z.snd
  refine ⟨WithLp.toLp 2 (q,u), WithLp.toLp 2 (p,v), ?_⟩
  apply WithLp.ofLp_injective 2
  exact Prod.ext hq hu

private theorem joinPhase_inner (a : PhaseSpace n) (b : PhaseSpace m) (u : PhaseSpace n) (v : PhaseSpace m) :
    ⟪joinPhase a b, joinPhase u v⟫_ℝ = ⟪a,u⟫_ℝ + ⟪b,v⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, joinPhase, joinCoord_inner]
  change ⟪a.fst,u.fst⟫_ℝ + ⟪b.fst,v.fst⟫_ℝ + (⟪a.snd,u.snd⟫_ℝ + ⟪b.snd,v.snd⟫_ℝ) =
    ⟪a.fst,u.fst⟫_ℝ + ⟪a.snd,u.snd⟫_ℝ + (⟪b.fst,v.fst⟫_ℝ + ⟪b.snd,v.snd⟫_ℝ)
  ring

private theorem joinPhase_quarter (a : PhaseSpace n) (b : PhaseSpace m) :
    quarter (joinPhase a b) = joinPhase (quarter a) (quarter b) := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (joinCoord_neg _ _).symm rfl

private theorem joinPhase_weight (a : PhaseSpace n) (b : PhaseSpace m) :
    (weightG 1 (joinPhase a b) : ℂ) = (weightG 1 a : ℂ) * (weightG 1 b : ℂ) := by
  rw [← Complex.ofReal_mul, Complex.ofReal_inj]
  unfold weightG
  rw [← real_inner_self_eq_norm_sq, joinPhase_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← Real.exp_add]
  congr 1
  ring

private theorem joinPhase_phase (a : PhaseSpace n) (b : PhaseSpace m) (u : PhaseSpace n) (v : PhaseSpace m) :
    phase 1 ⟪quarter (joinPhase a b), joinPhase u v⟫_ℝ =
      phase 1 ⟪quarter a,u⟫_ℝ * phase 1 ⟪quarter b,v⟫_ℝ := by
  rw [joinPhase_quarter, joinPhase_inner]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The normalized zero-occupation vector in the ordinary Schrödinger coordinates. -/
def coordinateVacuum (n : ℕ) : (oscillatorSpace n).E :=
  occupationBasis (H := oscillatorSpace n) one_pos (LinearIsometryEquiv.refl ℂ (Osc n)) 0

private theorem coordinateVacuum_spec (n : ℕ) :
    (∀ a, ⟪coordinateVacuum n, (coordinateAction n).W a (coordinateVacuum n)⟫_ℂ =
      (weightG 1 a : ℂ)) ∧ Total (fun a => (coordinateAction n).W a (coordinateVacuum n)) := by
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm n 0
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc (n + 0) := LinearIsometryEquiv.refl ℂ _
  let A := coordinateAction n
  let g := coordinateVacuum n
  let coord (z : Label) : PhaseSpace n := WithLp.toLp 2 (B.project z.1, B.project z.2)
  have hcoord (z : Label) : A.W (coord z) g = Approximation.ket one_pos B U z := rfl
  have honto (a : PhaseSpace n) : ∃ z, coord z = a := by
    refine ⟨(writeSlice B a.fst, writeSlice B a.snd), ?_⟩
    simp only [coord, project_written]
    rfl
  refine ⟨?_, ?_⟩
  · intro a
    obtain ⟨z,rfl⟩ := honto a
    change ⟪g, A.W (coord z) g⟫_ℂ = _
    rw [hcoord]
    have hp := projection_zero one_pos B U z
    rw [projectionCoeff, HilbertBasis.repr_apply_apply] at hp
    change ⟪g, Approximation.ket one_pos B U z⟫_ℂ = _ at hp
    rw [hp, weightG_cast, siteForm, qForm_diag]
    have hn : ‖coord z‖ ^ 2 = ‖B.project z.1‖ ^ 2 + ‖B.project z.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [← Complex.ofReal_pow, hn]
    rfl
  · apply (totalSpan _).mpr
    refine ((totalSpan _).mp (hermiteKet_total one_pos B U)).mono (Submodule.span_mono ?_)
    rintro _ ⟨z, rfl⟩
    exact ⟨coord z, hcoord z⟩

private theorem coherent_inner {H : Hilbert} (A : PlaneAction H n) (g : H.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ)) (a b : PhaseSpace n) :
    ⟪A.W a g, A.W b g⟫_ℂ =
      phase 1 ⟪quarter (-a), b⟫_ℝ * (weightG 1 (-a + b) : ℂ) := by
  rw [A.undo, A.mul, inner_smul_right, hg]

private theorem join_coherent_inner {H L K : Hilbert}
    (A : PlaneAction H n) (C : PlaneAction L m) (B : PlaneAction K (n + m))
    (g : H.E) (k : L.E) (G : K.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (hk : ∀ a, ⟪k, C.W a k⟫_ℂ = (weightG 1 a : ℂ))
    (hG : ∀ a, ⟪G, B.W a G⟫_ℂ = (weightG 1 a : ℂ))
    (a : PhaseSpace n) (b : PhaseSpace m) (u : PhaseSpace n) (v : PhaseSpace m) :
    ⟪B.W (joinPhase a b) G, B.W (joinPhase u v) G⟫_ℂ =
      ⟪A.W a g, A.W u g⟫_ℂ * ⟪C.W b k, C.W v k⟫_ℂ := by
  rw [coherent_inner _ _ hG, coherent_inner _ _ hg, coherent_inner _ _ hk,
    ← joinPhase_neg, ← joinPhase_add, joinPhase_phase, joinPhase_weight]
  ring

private theorem pair_smul_both {H K L : Hilbert} (J : Split H K L)
    (s t : ℂ) (x : H.E) (y : K.E) :
    J.pair (s • x) (t • y) = (s * t) • J.pair x y := by
  change pairWith J (t • y) (s • x) = _
  rw [map_smul]
  change s • pairWith (Records.swapLegs J) x (t • y) = _
  rw [map_smul, smul_smul]
  rfl

private theorem pair_total_of_total {H K L : Hilbert} {ι κ : Type}
    (J : Split H K L) {u : ι → H.E} {v : κ → K.E}
    (hu : Total u) (hv : Total v) : Total (fun p : ι × κ => J.pair (u p.1) (v p.2)) := by
  apply (totalSpan _).mpr
  let S := Submodule.span ℂ (Set.range fun p : ι × κ => J.pair (u p.1) (v p.2))
  have extend {A : Hilbert} {α : Type} {d : α → A.E} (hd : Total d)
      (T : Between A L) (h : ∀ i, T (d i) ∈ S.topologicalClosure) (a : A.E) :
      T a ∈ S.topologicalClosure := by
    have hm : Submodule.span ℂ (Set.range d) ≤ S.topologicalClosure.comap T.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    exact closure_minimal hm (S.isClosed_topologicalClosure.preimage T.continuous)
      ((totalSpan _).mp hd a)
  apply Dense.of_closure
  apply J.full.mono
  change Submodule.span ℂ {z | ∃ a b, z = J.pair a b} ≤ S.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,rfl⟩
  refine extend hv (pairWith (Records.swapLegs J) a) (fun j => ?_) b
  exact extend hu (pairWith J (v j))
    (fun i => S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (i,j)))) a

private theorem split_of_pair_gram {H L K : Hilbert} {ι κ : Type}
    (c : ι → H.E) (d : κ → L.E) (f : ι × κ → K.E) (hc : Total c) (hd : Total d)
    (hf : Total f)
    (hinner : ∀ p q : ι × κ, ⟪f p, f q⟫_ℂ = ⟪c p.1, c q.1⟫_ℂ * ⟪d p.2, d q.2⟫_ℂ) :
    ∃ J : Split H L K, ∀ p : ι × κ, J.pair (c p.1) (d p.2) = f p := by
  obtain ⟨M, ⟨J⟩⟩ := hasSplit H L
  let k (p : ι × κ) : M.E := J.pair (c p.1) (d p.2)
  have hk : Total k := pair_total_of_total J (u := c) (v := d) hc hd
  have hgram : Matrix.gram ℂ f = Matrix.gram ℂ k := Matrix.ext fun p q => by
    rw [Matrix.gram_apply, Matrix.gram_apply]
    exact (hinner p q).trans (J.inner (c p.1) (d p.2) (c q.1) (d q.2)).symm
  obtain ⟨U, hU⟩ := totalEquiv (v := f) (w := k) hf hk hgram
  exact ⟨Records.transportSplit J U, fun p => U.symm_apply_eq.mpr (hU p).symm⟩

private theorem joined_coherent_total {K : Hilbert} {v : PhaseSpace (n + m) → K.E}
    (hv : Total v) : Total (fun p : PhaseSpace n × PhaseSpace m => v (joinPhase p.1 p.2)) := by
  apply (totalSpan _).mpr
  refine ((totalSpan _).mp hv).mono (Submodule.span_mono ?_)
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, b, rfl⟩ := joinPhase_onto z
  exact ⟨(a, b), rfl⟩

private theorem joined_coherent_pull {H L K : Hilbert}
    (A : PlaneAction H n) (C : PlaneAction L m) (B : PlaneAction K (n + m))
    (J : Split H L K) (g : H.E) (k : L.E) (G : K.E)
    (ht : Total (fun a => A.W a g)) (hT : Total (fun b => C.W b k))
    (hpair : ∀ a b, J.pair (A.W a g) (C.W b k) = B.W (joinPhase a b) G)
    (a : PhaseSpace n) (b : PhaseSpace m) :
    J.left.pull (unitaryOp (A.W a)) * J.right.pull (unitaryOp (C.W b)) =
      unitaryOp (B.W (joinPhase a b)) := by
  apply onTotal (pair_total_of_total J ht hT)
  rintro ⟨u, v⟩
  rw [mul_apply_eq_comp, J.second, J.first]
  change J.pair (A.W a (A.W u g)) (C.W b (C.W v k)) =
    B.W (joinPhase a b) (J.pair (A.W u g) (C.W v k))
  rw [A.mul a u, C.mul b v, pair_smul_both, hpair (a + u) (b + v), hpair u v,
    B.mul, ← joinPhase_add, joinPhase_phase]

/-- The product coordinate factor retains both ordinary vacua and all
Weyl directions, also when the two dimensions are different. -/
theorem joinWeyl_split_dims (n m : ℕ) :
    ∃ J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)),
      J.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n + m) ∧
      ∀ (q p : Coord n) (u v : Coord m),
        J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
          J.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 u v)) =
            unitaryOp (H := oscillatorSpace (n + m)) (weylCoord 1 (joinCoord q u) (joinCoord p v)) := by
  obtain ⟨hg, ht⟩ := coordinateVacuum_spec n
  obtain ⟨hk, hT⟩ := coordinateVacuum_spec m
  obtain ⟨hG, htG⟩ := coordinateVacuum_spec (n + m)
  let A := coordinateAction n
  let C := coordinateAction m
  let B := coordinateAction (n + m)
  let g := coordinateVacuum n
  let k := coordinateVacuum m
  let G := coordinateVacuum (n + m)
  let f (p : PhaseSpace n × PhaseSpace m) : (oscillatorSpace (n + m)).E :=
    B.W (joinPhase p.1 p.2) G
  have hf : Total f := joined_coherent_total (v := fun a => B.W a G) htG
  obtain ⟨J, hp⟩ := split_of_pair_gram
    (fun a => A.W a g) (fun b => C.W b k) f ht hT hf
    (fun p q => join_coherent_inner A C B g k G hg hk hG p.1 p.2 q.1 q.2)
  refine ⟨J, ?_, fun q p u v => ?_⟩
  · simpa only [f, A.zero, C.zero, joinPhase_zero, B.zero] using hp (0, 0)
  · exact joined_coherent_pull A C B J g k G ht hT (fun a b => hp (a, b))
      (WithLp.toLp 2 (q, p)) (WithLp.toLp 2 (u, v))

/-- The equal-dimensional product used by the two reset memories. -/
theorem joinWeyl_split (n : ℕ) :
    ∃ J : Split (oscillatorSpace n) (oscillatorSpace n) (oscillatorSpace (n + n)),
      J.pair (coordinateVacuum n) (coordinateVacuum n) = coordinateVacuum (n + n) ∧
      ∀ q p u v : Coord n,
        J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
          J.right.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 u v)) =
            unitaryOp (H := oscillatorSpace (n + n)) (weylCoord 1 (joinCoord q u) (joinCoord p v)) :=
  joinWeyl_split_dims n n

end QG.Scalar.Laboratory
