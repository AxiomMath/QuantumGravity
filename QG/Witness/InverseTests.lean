import QG.Witness.OneResolvent

/-! A single countable matrix of bounded complex numbers. Recover the
Gram matrix from its vacuum row, stationarity and the Weyl phases. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition Cutoffs Construction

variable {H : Hilbert} {hbar : ℝ} (D : Dynamics H hbar)

theorem displacedUnit (z : Label) : ‖D.displaced z‖ = 1 :=
  ((D.S.act _).norm_map _).trans (vacuumNorm D)

theorem inversePairDist (u v z w : Label) :
    dist (inversePair D u v) (inversePair D z w) ≤
      dist (D.displaced u) (D.displaced z) + dist (D.displaced v) (D.displaced w) := by
  refine (dist_triangle _ (inversePair D z v) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm,inversePair,inversePair,← inner_sub_left,dist_eq_norm]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((inverseContraction _ _).trans_eq (displacedUnit _ _)))
  rw [dist_eq_norm,inversePair,inversePair,← inner_sub_right,← map_sub,dist_eq_norm]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [displacedUnit,one_mul]
  exact inverseContraction _ _

theorem vacuumRow (z : Label) :
    ⟪D.S.vacuum,D.displaced z⟫_ℂ = -Complex.I * inversePair D 0 z := by
  have he := Spectral.symmetricPair (realSymmetric D.energy measurable_id) D.zero
    ((Spectral.inverseAtI D.energy).graph (D.displaced z))
  rw [inner_zero_left,inner_add_right,inner_smul_right] at he
  rw [inversePair,displacedZero,neg_mul]
  exact eq_neg_of_add_eq_zero_left he.symm

theorem gramFromRow (u v : Label) :
    ⟪D.displaced u,D.displaced v⟫_ℂ =
      phase hbar (D.S.sigma (-u) v) * (-Complex.I * inversePair D 0 (-u+v)) := by
  rw [← vacuumRow,← (D.S.act (.disp (-u))).inner_map_map]
  have he : D.S.act (.disp (-u)) (D.displaced u) = D.S.vacuum := by
    have hh := D.S.cancel (.disp (-u)) D.S.vacuum
    change D.S.act (.disp (-u)) (D.S.act (.disp (- -u)) _) = _ at hh
    rw [neg_neg] at hh
    exact hh
  rw [he]
  change ⟪D.S.vacuum,D.S.act (.disp (-u)) (D.S.act (.disp v) D.S.vacuum)⟫_ℂ = _
  rw [D.S.weyl,inner_smul_right]
  rfl

variable {A : Arrays hbar} {C : Continuum hbar} {f : ℕ → Label}
    {X : ∀ i, Values (A.H i)}

namespace InversePairs
variable (h : InversePairs A C f) (hf : DenseRange f) (hb : WordBounds A.grid.tail X)
    (hx : ∀ i, Runs (A.osc i).dyn (X i))
include h hf hb hx

theorem all (z w : Label) :
    Tendsto (fun i => inversePair (A.osc i).dyn z w) A.grid.tail (𝓝 (inversePair C.D z w)) := by
  let _ := gridCountable A.grid
  have hc : Continuous (Function.uncurry (inversePair C.D)) :=
    ((C.strong C.D.S.vacuum).comp continuous_fst).inner
      ((inverseEnergy C.D.energy).continuous.comp ((C.strong C.D.S.vacuum).comp continuous_snd))
  refine denseExtension (X := fun i => Function.uncurry (inversePair (A.osc i).dyn))
    (hf.prodMap hf) hc (fun j => h j.1 j.2) ?_ (z,w)
  intro v ε hε
  have near (u : Label) : ∀ᶠ p in A.grid.tail ×ˢ 𝓝 u,
      dist ((A.osc p.1).dyn.displaced p.2) ((A.osc p.1).dyn.displaced u) < ε/2 := by
    have hs := hb.displacedNear hx (fun _ => oscillatorHalfStep _) 0 u (half_pos hε)
    simp only [displacedZero] at hs
    exact hs
  filter_upwards [(tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually (near v.1),
    (tendsto_fst.prodMk tendsto_snd.snd_nhds).eventually (near v.2)] with p h₁ h₂
  exact (inversePairDist _ _ _ _ _).trans_lt
    (lt_of_lt_of_eq (add_lt_add h₁ h₂) (add_halves ε))

theorem gram (u v : Label) :
    Tendsto (fun i => ⟪(A.osc i).dyn.displaced u,(A.osc i).dyn.displaced v⟫_ℂ)
      A.grid.tail (𝓝 ⟪C.D.displaced u,C.D.displaced v⟫_ℂ) := by
  simp only [gramFromRow,C.skew]
  exact (((continuous_phase hbar).tendsto _).comp (A.pairing (-u) v)).mul
    ((h.all hf hb hx 0 (-u+v)).const_mul _)

end InversePairs

end QG.Witness
