import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneSpare
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneMultiplicity
import QG.Scalar.Fields.Operators.PlaneAxes

/-! The spare complex amplitude supplies a commuting Weyl pair for each
physical or ordinary finite plane. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Approximation QG.Scalar.Fields
open private ampLp_finite_sum real_smul_amp from QG.Scalar.Fields.Operators.ShiftPlane

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem stationPlane_spare_pair {n : ℕ} {q p : Fin n → Amp} (h : Shift q p)
    {f : Amp} (hf : Amplitude f)
    (hq : ∀ i, pairAmp (q i) f = 0) (hp : ∀ i, pairAmp (p i) f = 0) (a : PhaseSpace n) :
    pairAmp (planeAmp q p a) f = 0 := by
  have hv (i : Fin n) : Amplitude (a.fst i • q i + a.snd i • p i) := by
    rw [real_smul_amp (a.fst i), real_smul_amp (a.snd i)]
    exact amplitude_add (amplitude_smul _ (h.1 i).1) (amplitude_smul _ (h.1 i).2)
  have hsum : ampLp (planeAmp q p a) = ∑ i, ampLp (a.fst i • q i + a.snd i • p i) :=
    (ampLp_finite_sum Finset.univ _ hv).2
  rw [← ampLp_inner (planeAmp_valid h a) hf, hsum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ampLp_inner (hv i) hf, real_smul_amp (a.fst i), real_smul_amp (a.snd i),
    pair_add_left (amplitude_smul _ (h.1 i).1) (amplitude_smul _ (h.1 i).2) hf,
    pair_smul_left, pair_smul_left, hq i, hp i, mul_zero, mul_zero, add_zero]

private theorem stationPlane_infinite_of_weyl {H : Hilbert} [Nontrivial H.E]
    {n : ℕ} {q p : Fin n → Amp} (h : Shift q p) (b : WhiteBasis)
    (W : Amp → Unitary H H) (A : PlaneAction H n)
    (hA : ∀ a, A.W a = W (planeAmp q p a))
    (hW : ∀ f g, Amplitude f → Amplitude g → ∀ v,
      W f (W g v) = ordinaryPhase f g • W (f+g) v) :
    ¬ FiniteDimensional ℂ A.spectator.E := by
  obtain ⟨f, hf, hfNorm, hSpare⟩ :=
    stationPlane_spare (Sum.elim q p) (fun j => by cases j with
      | inl i => exact (h.1 i).1 | inr i => exact (h.1 i).2) b
  let g (t : ℝ) := (((t : ℂ) * Complex.I) / 2) • f
  have hg (t : ℝ) : Amplitude (g t) := amplitude_smul _ hf
  have hSp (a : PhaseSpace n) : pairAmp (planeAmp q p a) f = 0 :=
    stationPlane_spare_pair h hf (fun i => hSpare (.inl i)) (fun i => hSpare (.inr i)) a
  have commuteW {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
      (hZero : pairAmp v u = 0) (x : H.E) : W u (W v x) = W v (W u x) := by
    have hz : pairAmp u v = 0 := by rw [← pair_conj, hZero, map_zero]
    rw [hW u v hu hv, hW v u hv hu, add_comm u v,
      ordinaryPhase, ordinaryPhase, hz, hZero]
  refine stationPlane_spectator_infinite A (W f) (fun t => W (g t)) ?_ ?_ ?_
  · intro a v
    rw [hA]
    exact commuteW hf (planeAmp_valid h a) (hSp a) v
  · intro t a v
    rw [hA]
    apply commuteW (hg t) (planeAmp_valid h a) _ v
    dsimp only [g]
    rw [pair_smul_right, hSp a, mul_zero]
  · intro t v
    have hfg : (pairAmp f (g t)).im = t / 2 := by
      simp [g, pair_smul_right, hfNorm, Complex.mul_im]
    have hgf : (pairAmp (g t) f).im = -(t / 2) := by
      rw [← pair_conj, Complex.conj_im, hfg]
    rw [hW (g t) f (hg t) hf, hW f (g t) hf (hg t), add_comm f (g t), smul_smul,
      ordinaryPhase, ordinaryPhase, hfg, hgf, ← Complex.exp_add]
    congr 2
    push_cast
    ring

variable {c : Constants} {x : Realized c} {n : ℕ} {q p : Fin n → Amp}

private theorem stationPlane_nontrivial (S : Sectors x.H) : Nontrivial x.H.E :=
  ⟨⟨S.vac, 0, by
    intro he
    have hn := S.vac_norm
    rw [he, norm_zero] at hn
    exact zero_ne_one hn⟩⟩

theorem stationPlane_ordinary_infinite (S : Sectors x.H) (b : WhiteBasis) (h : Shift q p) :
    ¬ FiniteDimensional ℂ (ordinaryPlane S h).spectator.E := by
  have := stationPlane_nontrivial S
  exact stationPlane_infinite_of_weyl h b S.displacement (ordinaryPlane S h) (fun _ => rfl)
    (fun _ _ hf hg v => S.displacement_mul hf hg v)

theorem stationPlane_physical_infinite (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (w : Field x) (h : Shift q p) :
    ¬ FiniteDimensional ℂ (physicalPlane a S b hx w h).spectator.E := by
  have := stationPlane_nontrivial S
  refine stationPlane_infinite_of_weyl h b w.W (physicalPlane a S b hx w h) (fun _ => rfl)
    (fun f g hf hg v => ?_)
  obtain ⟨v,rfl⟩ := x.J.surjective v
  rw [field_action x a S b hx w hg, field_action x a S b hx w hf,
    a.W_mul S b hf hg, map_smul, field_action x a S b hx w (amplitude_add hf hg)]

end QG.Scalar.Measurements.Stations
