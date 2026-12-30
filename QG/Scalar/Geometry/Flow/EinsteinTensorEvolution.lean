import QG.Scalar.Geometry.Dirichlet.StationaryTensorVelocity
import QG.Scalar.Geometry.Flow.GraphTensorRates
import QG.Scalar.Geometry.Flow.MetricTTPath
import QG.Scalar.Geometry.Flow.EinsteinFieldEquation
import QG.Scalar.Geometry.Flow.CanonicalEinsteinEvolution
import QG.Scalar.Geometry.Flow.EinsteinBackground

/-! Tensor ADM equations, metric reconstruction and the Einstein equation
on the actual untruncated signed Hamiltonian flow. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

variable {c : Constants} (F : EinsteinFlow c)

theorem tensor_equations :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {y : Amp} {δ : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        ∀ {t : ℝ}, t ∈ Ioo (-(4 * F.time / δ)) (4 * F.time / δ) →
          ∀ (x : Space3) (i j : Axis),
            let a := F.base.lift (F.flow y t)
            let G := Hamiltonian.generator c (Energy.data (F.flow y t)) (Energy.potentials a)
              (1 + a.2.1) a.2.2 x
            HasDerivAt (fun s => spatialMetric c (F.flow y s) (F.base.lift (F.flow y s)) x i j)
              (G.metric i j) t ∧
            HasDerivAt (fun s => spatialMomentum c (F.flow y s) (F.base.lift (F.flow y s)) x i j)
              (G.momentum i j) t := by
  obtain ⟨r, hr, h⟩ := F.gradient.tensor_graph_velocity
  obtain ⟨d, hd, hdF, hsmall⟩ := F.uniform_graph_entrance hr
  refine ⟨d, hd, hdF, ?_⟩
  intro y δ hy he hδ t ht x i j a G
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans hdF⟩
  have hf := (F.solved y hy δ he (F.public_size hδF)).1
  have hz := hf.2 t (Ioo_subset_Icc_self ht)
  obtain ⟨u, hu, hG⟩ := h ⟨hz.1.1, hz.1.2.trans_le F.subset⟩ hz.2.1
    (hsmall hy he hδ (abs_le.mpr (Ioo_subset_Icc_self ht)))
  obtain ⟨hm, hp⟩ := F.gradient.solves_tensor_graph_velocity F.subset hf ht hu x i j
  rw [(hG x i j).1, (hG x i j).2]
  exact ⟨hm,hp⟩

theorem geometric_evolution :
    ∃ d > 0, d ≤ F.size ∧
      (∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        RegularSlices.Reconstructs c F.base.lift (F.flow y) (F.time / δ)) ∧
      ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        ∀ t ∈ Ioo (-(4 * F.time / δ)) (4 * F.time / δ), ∀ x,
          fieldEq c (metricPath c F.base.lift (F.flow y)) (scalarPath (F.flow y)) (t,x) = 0 := by
  obtain ⟨d, hd, hdF, h⟩ := F.tensor_equations
  refine ⟨d, hd, hdF, ?_, ?_⟩
  · intro y δ hy he hδ
    have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1, hδ.2.trans hdF⟩
    apply (F.reconstructs_iff hy he hδF).2
    intro t ht x i j
    exact (h hy he hδ (abs_lt.mp (ht.trans_lt (F.public_time hδ.1))) x i j).1
  · intro y δ hy he hδ t ht x
    exact F.field_equation_of_tensor_rates hy he ⟨hδ.1,hδ.2.trans hdF⟩
      (fun s hs r i j => (h hy he hδ hs r i j).1) ht x
      (fun i j => (h hy he hδ ht x i j).2)

/-- The actual signed Einstein evolution and history tangents on a slab
whose entrance size can be capped by any positive radius. -/
theorem canonical_evolution_below {cap : ℝ} (hcap : 0 < cap) :
    ∃ e : Canonical.Evolution (einsteinChart c),
      e.flow = F.flow ∧ e.lift = F.base.lift ∧ e.small ≤ cap ∧ e.time ≤ F.time ∧
      ∃ K ≥ 1, ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ h, Canonical.Regular e h → TangentBound (K ^ h.length) (S h) := by
  obtain ⟨d, hd, _, hR, hE⟩ := F.geometric_evolution
  have hd' : 0 < min d cap := lt_min hd hcap
  obtain ⟨e, hf, hl, hsmall, htime, h⟩ := F.canonical_evolution_of_geometry hd'
    (fun y δ hy he hδ => hR y δ hy he ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩)
    (fun y δ hy he hδ t ht x => hE y δ hy he ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩ t
      (abs_lt.mp (ht.trans_lt (F.public_time hδ.1))) x)
  exact ⟨e,hf,hl,hsmall.trans (min_le_right _ _),htime,h⟩

/-- The canonical Einstein evolution and its direct and inverse history
tangents are constructed from the actual small Hamiltonian flow. -/
theorem canonical_evolution :
    ∃ e : Canonical.Evolution (einsteinChart c),
      e.flow = F.flow ∧ e.lift = F.base.lift ∧
      ∃ K ≥ 1, ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ h, Canonical.Regular e h → TangentBound (K ^ h.length) (S h) := by
  obtain ⟨e,hf,hl,_,_,h⟩ := F.canonical_evolution_below F.sizes.1
  exact ⟨e,hf,hl,h⟩

/-- The chart identification installs a background within the same cap
and with one two-sided tangent on every good family. -/
theorem canonical_background_below (x : Realized c)
    (hchart : x.Q.cutoff.chart = einsteinChart c) {cap : ℝ} (hcap : 0 < cap) :
    ∃ e : Canonical.Background x, e.flow = F.flow ∧ e.lift = F.base.lift ∧
      e.small ≤ cap ∧ e.time ≤ F.time ∧
      ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h) := by
  obtain ⟨e, hf, hl, hd, ht, K, hK, S, hS, hb⟩ := F.canonical_evolution_below hcap
  unfold Canonical.Background
  rw [hchart]
  exact ⟨e, hf, hl, hd, ht, S, hS, goodFamily_tangent_bound hK hb⟩

/-- Install the canonical development on the realization's selected chart,
using the same history tangent on every good family. -/
theorem canonical_background (x : Realized c)
    (hchart : x.Q.cutoff.chart = einsteinChart c) :
    ∃ e : Canonical.Background x, e.flow = F.flow ∧ e.lift = F.base.lift ∧
      ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h) := by
  obtain ⟨e, hf, hl, _, _, h⟩ := F.canonical_background_below x hchart F.sizes.1
  exact ⟨e, hf, hl, h⟩

end QG.Scalar.Geometry.EinsteinFlow
