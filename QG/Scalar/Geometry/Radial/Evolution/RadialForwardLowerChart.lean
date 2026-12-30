import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

/-! Lower-order stationary chart data at orders four and five. These
bounds apply to the literal physical affine ray of each chart. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

/-- After shifting the parameter to a point in the chart, each auxiliary
value is smooth in that one parameter at each spatial point. -/
theorem radial_chart_aux_value_contDiffAt {j : ℕ} {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a j d B solve)
    {v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    {t : ℝ} (hnear : xNorm j (y + t • v - y) < d)
    (i : AuxiliarySlot) (x : Space3) (k : ℕ) :
    ContDiffAt ℝ k (fun s : ℝ => auxiliarySlot (solve (y + s • v)) i x) t := by
  obtain ⟨p, rfl⟩ := coordinateSlot_surjective i
  let u := y + t • v
  have hu : SmoothEnergy u := fun m => x_add (hy m) (x_smul t (hv m))
  have hplane := (h.2 u hu hnear).2.1 1 (fun _ => v) (fun _ => hv) x k p.val
  have hs : ContDiffAt ℝ k (fun s : ℝ =>
      ((auxFields (solve (y + s • v)))[p.val]?.getD (0 : Function3)) x) t := by
    have hc : ContDiffAt ℝ k (fun s : ℝ => fun _ : Fin 1 => s - t) t :=
      (contDiff_pi.mpr fun _ => contDiff_id.sub contDiff_const).contDiffAt
    have he : (fun _ : Fin 1 => t - t) = 0 := funext fun _ => sub_self t
    have hcomp := ContDiffAt.comp t (he.symm ▸ hplane) hc
    have htime (s : ℝ) : t + (s - t) = s := by abel
    simpa only [Function.comp_def, Fin.sum_univ_one, u, add_assoc, ← add_smul,
      htime] using hcomp
  simpa only [auxiliarySlot_coordinateSlot] using hs

private theorem radial_chart_word_le_constraintsNorm {j : ℕ} {a : Aux} {f : Function3}
    (hf : f ∈ auxFields a) (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ j+1) :
    eLpNorm (spatialDerivative f l) 2 volume ≤ constraintsNorm j a := by
  induction l using List.reverseRecOn with
  | nil => simp at h₀
  | append_singleton l i _ =>
    let w : Fin l.length → Axis := l.get
    let term (n : ℕ) (b : Fin n → Axis) (j : Axis) : ℝ≥0∞ :=
      ((auxFields a).map (fun u => eLpNorm
        (spatialDerivative (partialD u j) (List.ofFn b)) 2 volume)).sum
    have he : spatialDerivative f (l ++ [i]) =
        spatialDerivative (partialD f i) (List.ofFn w) := by
      rw [List.ofFn_get]
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hlen : l.length ∈ Finset.range (j+1) := by
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at hl
      exact Finset.mem_range.mpr (by omega)
    rw [he]
    calc
      _ ≤ term l.length w i := List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)
      _ ≤ ∑ j, term l.length w j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
      _ ≤ ∑ b : Fin l.length → Axis, ∑ j, term l.length b j :=
        Finset.single_le_sum (f := fun b : Fin l.length → Axis => ∑ j, term l.length b j)
          (fun _ _ => zero_le) (Finset.mem_univ w)
      _ ≤ constraintsNorm j a :=
        Finset.single_le_sum (f := fun n => ∑ b : Fin n → Axis, ∑ j, term n b j)
          (fun _ _ => zero_le) hlen

/-- Each nonzero ordered spatial derivative of a pointwise parameter jet
is controlled in the L² norm at the actual order of its stationary chart. -/
theorem radial_chart_jet_word_bound {j : ℕ} {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a j d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm j v ≤ 1)
    {t : ℝ} (hnear : xNorm j (y + t • v - y) < d) (k : ℕ) (q : AuxiliarySlot)
    {l : List Axis} (h₀ : 0 < l.length) (hl : l.length ≤ j+1) :
    let J := auxiliarySlot (parameterJetAux (fun s => solve (y + s • v)) k t) q
    MemLp (spatialDerivative J l) 2 volume ∧ lpNorm (spatialDerivative J l) 2 volume ≤ max (B k) 0 := by
  intro J
  let u := y + t • v
  have hu : SmoothEnergy u := fun m => x_add (hy m) (x_smul t (hv m))
  have hb := (hbranch.2 u hu hnear).2.2 v hv hn k
  have hJ : parameterJetAux (fun s => solve (y + s • v)) k t =
      jetAux (fun s => solve (u + s • v)) k := by
    unfold parameterJetAux
    simp only [u, add_smul, add_assoc]
  have hcoord := radial_chart_word_le_constraintsNorm
    (auxiliarySlot_mem (parameterJetAux (fun s => solve (y + s • v)) k t) q) l h₀ hl
  dsimp only [J]
  rw [hJ] at hcoord ⊢
  have he := hcoord.trans hb.2
  have hm : MemLp (spatialDerivative (auxiliarySlot (jetAux (fun s => solve (u + s • v)) k) q) l) 2 volume :=
    he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm, ?_⟩
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Compact-date chart existence at an arbitrary available order.
The jet envelope is chosen before the date, direction and spatial word. -/
theorem radial_chart_on_compact (A : Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) {j : ℕ} (hj : 4 ≤ j) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ t ∈ K, ∃ solve,
      Canonical.BH.onBranch (A.y t) (A.a t) j d B solve := by
  obtain ⟨d, hd, B, hB⟩ := A.stationary K hK j
  exact ⟨d, hd, B, fun t ht => (hB t ht).2.2.2 hj⟩

/-- The zeroth envelope of a lower chart realizes its physical slots
in the corresponding completed Dirichlet space. -/
theorem radial_chart_auxiliary_representative
    {j s : ℕ} (hs : s+2 ≤ j) {y Y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a j d B solve) (hY : SmoothEnergy Y)
    (hNear : xNorm j (Y-y) < d) (q : AuxiliarySlot) :
    ∃ v : ScalarCompletion (s+2), ‖v‖ ≤ (Fintype.card (Orders (s+2)) : ℝ) *
        (Fintype.card (Axis × Axis) : ℝ) * max (B 0) 0 ∧
      ∀ x, dirichletValue s v x = auxiliarySlot (solve Y) q x := by
  have hAt := hbranch.2 Y hY hNear
  have hSlot := auxiliarySlot_mem (solve Y) q
  have hZero : jetAux (fun t : ℝ => solve (Y + t • (0 : Amp))) 0 = solve Y := by
    simp only [jetAux, iteratedDeriv_zero, smul_zero, add_zero]
  have hBound := (hAt.2.2 0 x_zero (by simp only [xNorm_zero, zero_le_one]) 0).2
  rw [hZero] at hBound
  apply exists_dirichletValue_of_spatial_jets s _ (hAt.1.regular _ hSlot).1
    (hAt.1.dirichlet _ hSlot) (le_max_right _ _)
  intro w hw hw'
  have h := (radial_chart_word_le_constraintsNorm hSlot w hw (by omega)).trans hBound
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end QG.Scalar.Geometry.Dirichlet
