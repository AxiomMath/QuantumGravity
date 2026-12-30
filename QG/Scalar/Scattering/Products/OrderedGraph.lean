import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Scattering.Products.OrderedCoefficient
import QG.Scalar.Fields.Operators.CutGraph

/-! Recover the actual derivative on a fixed finite occupation
interval from the coherent expansion. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields Spectral
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {S : Sectors H} {X : ℕ → Op H}
  {σ : realFrameSpace → realFrameSpace → ℂ}

theorem orderedAct_smul (a : ℂ) (X : ℕ → Op H) (N : ℕ) :
    orderedAct (a • X) N = a • orderedAct X N := by
  simp only [orderedAct, Pi.smul_apply, Finset.smul_sum]

theorem orderedAct_add (X Y : ℕ → Op H) (N : ℕ) :
    orderedAct (X+Y) N = orderedAct X N + orderedAct Y N := by
  simp only [orderedAct, Pi.add_apply, Finset.sum_add_distrib]

theorem OrderedExpansion.graph (h : OrderedExpansion S X σ) {G : Spectrum H}
    (hg : ∀ v : realFrameSpace, ∃ y, Graph G.operator (S.expVec (configuration v)) y ∧
      ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
        σ u v * Complex.exp (⟪u,v⟫_ℝ : ℂ)) {N : ℕ} {z : H.E} (hz : z ∈ orderedLow S N) :
    Graph G.operator z (orderedAct X N z) := by
  have hp (n : ℕ) (v : realFrameSpace) :
      Graph G.operator (orderedPower S n v) (X n (S.expVec (configuration v))) := by
    refine orderedCoefficient (fun k => orderedPower S k v)
      (fun k => X k (S.expVec (configuration v))) ?_ n
    intro t
    obtain ⟨a, ha, ea⟩ := h.series_scale v t
    obtain ⟨y, hy, ey⟩ := hg (t • v)
    have he : y = a := eqByTotal (config_total S) fun u => (ey u).trans (ea u).symm
    exact ⟨_, _, orderedPower_sum S t v, ha, he ▸ hy⟩
  apply (graphBandIff G freqMeas).mpr
  intro m
  let T := G.bounded (cut freq m)
  let U := (G.P (band freq m)).comp (orderedAct X N)
  refine orderedLow_ext S T U ?_ hz
  intro n hn v
  have he := (graphBandIff G freqMeas).mp (hp n v) m
  unfold U
  rw [ContinuousLinearMap.comp_apply, h.act_power hn]
  exact he

variable {c : Constants} {A : Shear c} {f : Amp}

theorem OrderedExpansion.derivative
    (h : OrderedExpansion S X (fun u v => Complex.I * A.symbol f u v))
    (B : WhiteBasis) (hf : Amplitude f) {N : ℕ} {z : H.E} (hz : z ∈ orderedLow S N) :
    HasDerivAt (fun t : ℝ => A.W S B (t • f) z) (orderedAct X N z) 0 := by
  have hG := (generators_spec A S B hf).1
  have hX : OrderedExpansion S ((-Complex.I) • X) (A.symbol f) := by
    simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using h.smul (-Complex.I)
  have hact := (hG.2 z _).mpr (hX.graph (fun v => by
    obtain ⟨y, hy, he⟩ := cut_graph A S B hf hG v
    exact ⟨y, hy, fun u => by rw [he, config_pair]⟩) hz)
  simpa only [orderedAct_smul, smul_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul] using hact

theorem OrderedExpansion.skew
    (h : OrderedExpansion S X (fun u v => Complex.I * A.symbol f u v))
    (B : WhiteBasis) (hf : Amplitude f) {N : ℕ} {y z : H.E}
    (hy : y ∈ orderedLow S N) (hz : z ∈ orderedLow S N) :
    ⟪orderedAct X N y,z⟫_ℂ = -⟪y, orderedAct X N z⟫_ℂ := by
  have h0 (v : H.E) : A.W S B ((0 : ℝ) • f) v = v := by
    rw [zero_smul, Shear.W_zero]
  have hd := (h.derivative B hf hy).inner ℂ (h.derivative B hf hz)
  simp only [h0, LinearIsometryEquiv.inner_map_map] at hd
  have he := hd.unique (hasDerivAt_const (0 : ℝ) ⟪y,z⟫_ℂ)
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using he)

end QG.Scalar.Scattering
