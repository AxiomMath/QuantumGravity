import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

/-! Ordered spatial derivatives and pointwise ray smoothness on an arbitrary fixed branch order. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Approximation QG.Canonical

set_option synthInstance.maxSize 3072

private theorem ordered_spatialDerivative_le_high_constraintsNorm {m : ℕ} {a : Aux} {f : Function3}
      (hf : f ∈ auxFields a) (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ m + 1) :
    eLpNorm (spatialDerivative f l) 2 volume ≤ constraintsNorm m a := by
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
    have hlen : l.length ∈ Finset.range (m + 1) := by
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at hl
      exact Finset.mem_range.mpr (by omega)
    rw [he]
    calc
      _ ≤ term l.length w i := List.le_sum_of_mem (List.mem_map.mpr ⟨f, hf, rfl⟩)
      _ ≤ ∑ j, term l.length w j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
      _ ≤ ∑ b : Fin l.length → Axis, ∑ j, term l.length b j :=
        Finset.single_le_sum (f := fun b : Fin l.length → Axis => ∑ j, term l.length b j)
          (fun _ _ => zero_le) (Finset.mem_univ w)
      _ ≤ constraintsNorm m a :=
        Finset.single_le_sum (f := fun n => ∑ b : Fin n → Axis, ∑ j, term n b j)
          (fun _ _ => zero_le) hlen

theorem onBranch_high_spatial_jet_bound {m : ℕ} {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a m d B solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm m v ≤ 1)
    {t : ℝ} (hnear : xNorm m (y + t • v - y) < d) (k : ℕ) (q : AuxiliarySlot)
    {l : List Axis} (h₀ : 0 < l.length) (hl : l.length ≤ m + 1) :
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
  have hcoord := ordered_spatialDerivative_le_high_constraintsNorm
    (auxiliarySlot_mem (parameterJetAux (fun s => solve (y + s • v)) k t) q) l h₀ hl
  dsimp only [J]
  rw [hJ] at hcoord ⊢
  have he := hcoord.trans hb.2
  have hm : MemLp (spatialDerivative (auxiliarySlot (jetAux (fun s => solve (u + s • v)) k) q) l) 2 volume :=
    he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm, ?_⟩
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

theorem onBranch_high_aux_value_contDiffAt {m : ℕ} {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a m d B solve)
    {v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    {t : ℝ} (hnear : xNorm m (y + t • v - y) < d)
    (i : AuxiliarySlot) (x : Space3) (k : ℕ) :
    ContDiffAt ℝ k (fun s : ℝ => auxiliarySlot (solve (y + s • v)) i x) t := by
  obtain ⟨j, rfl⟩ := coordinateSlot_surjective i
  let u := y + t • v
  have hu : SmoothEnergy u := fun k => x_add (hy k) (x_smul t (hv k))
  have hplane := (h.2 u hu hnear).2.1 1 (fun _ => v) (fun _ => hv) x k j.val
  have hs : ContDiffAt ℝ k (fun s : ℝ =>
      ((auxFields (solve (y + s • v)))[j.val]?.getD (0 : Function3)) x) t := by
    have hc : ContDiffAt ℝ k (fun s : ℝ => fun _ : Fin 1 => s - t) t :=
      (contDiff_pi.mpr fun _ => contDiff_id.sub contDiff_const).contDiffAt
    have he : (fun _ : Fin 1 => t - t) = 0 := funext fun _ => sub_self t
    have hcomp := ContDiffAt.comp t (he.symm ▸ hplane) hc
    have htime (s : ℝ) : t + (s - t) = s := by abel
    simpa only [Function.comp_def, Fin.sum_univ_one, u, add_assoc, ← add_smul,
      htime] using hcomp
  simpa only [auxiliarySlot_coordinateSlot] using hs


end QG.Scalar.Geometry.Dirichlet
