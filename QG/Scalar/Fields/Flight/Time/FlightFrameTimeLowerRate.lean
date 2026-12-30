import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSumRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLower

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Measurements.Stations QG.Scalar.Geometry Set MeasureTheory
open scoped ContDiff Topology

set_option autoImplicit false

local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Slots" => Component → FourierLp
local notation "Symbol" => Space3 → Space3 → ℂ
variable {E R Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {b : ℝ} {n : ℕ}

theorem FlightFrameTimeRate.lower (hq : ∀ x, q x ∈ K) (hb : 0 < b) (hl : ∀ x, 1 ≤ l x)
    {I : Set R} (hI : IsOpen I) {F : R → Symbol} {c : Space3 → ℂ}
    (hF : FlightFrameSeparable I F c)
    {N : ℕ} {G : Component → Component → Fin (N+1) → R → Symbol}
    (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    {J : E × ℝ → R × Phase} (hJ : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ J t)
    (hJI : ∀ t ∈ K ×ˢ Icc 0 b, (J t).1 ∈ I)
    (Z : Ξ → ℝ → (Slots) →L[ℂ] ℂ)
    (h : ∀ (P : Poly) (a : Component), FlightFrameTimeRate K q l b n (fun x s =>
      Z x s (Pi.single a (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 P))))
    (k : ℕ) (P : Poly) (a : Component) :
    FlightFrameTimeRate K q l b n (fun x s =>
      let t := J (q x,s)
      Z x s (flightFrameTimeLower k (l x) t.2.1 t.2.2 P a (F t.1)
        (fun i j r => G i j r t.1))) := by
  let read (i : Component) (x : Ξ) (s : ℝ) : FourierLp →L[ℂ] ℂ :=
    (Z x s).comp (ContinuousLinearMap.single ℂ (fun _ : Component => FourierLp) i)
  let carrier (P' : Poly) (x : Ξ) (s : ℝ) :=
    flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 P'
  have hCarrier (i : Component) (P' : Poly) :
      FlightFrameTimeRate K q l b n (fun x s => read i x s (carrier P' x s)) :=
    h P' i
  have hPrincipal :=
    FlightFrameTimeRate.words hq hb hl hI hF hJ hJI (read a) (hCarrier a) k P
  let lower (i : Component) (r : Fin (N+1)) (t : R × Phase) :=
    flightFrameWindowAt (G i a r t.1) t.2
  let words (i : Component) (r : Fin (N+1)) (x : Ξ) (s : ℝ) :=
    let t := J (q x,s)
    flightFrameTimeWords k (l x) t.2.1 t.2.2 P (lower i r t)
  have hJet (i : Component) (r : Fin (N+1)) :
      ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ (fun t => lower i r (J t) 0) t := by
    intro t ht
    have hJt : J t ∈ I ×ˢ (univ : Set Phase) := ⟨hJI t ht, mem_univ _⟩
    have hOpen : IsOpen (I ×ˢ (univ : Set Phase)) := hI.prod isOpen_univ
    exact (((flight_frame_time_jet hI (hG i a r)).1 (J t) hJt).contDiffAt
      (hOpen.mem_nhds hJt)).comp t (hJ t ht)
  have hRow (i : Component) (r : Fin (N+1)) :
      FlightFrameTimeRate K q l b n (fun x s =>
        (((l x)⁻¹:ℝ):ℂ)^(2*r.val) *
          (lower i r (J (q x,s)) 0 * read i x s (carrier P x s) +
            (((l x)⁻¹:ℝ):ℂ) * read i x s (words i r x s))) := by
    have hConstant := (hCarrier i P).mul hq (hJet i r)
    have hWords : FlightFrameTimeRate K q l b n (fun x s => read i x s (words i r x s)) :=
      FlightFrameTimeRate.words hq hb hl hI (hG i a r) hJ hJI (read i) (hCarrier i) k P
    simpa only [pow_one] using ((hConstant.add (hWords.power hl 1) hq hb).power hl (2*r.val))
  have hSeries := FlightFrameTimeRate.sum Finset.univ _
    (fun i _ => FlightFrameTimeRate.sum Finset.univ _ (fun r _ => hRow i r) hq hb) hq hb
  simp only [flightFrameTimeLower, map_add, map_smul, smul_eq_mul]
  refine hPrincipal.add ?_ hq hb
  have hSplit (x : Ξ) (s : ℝ) (v : Slots) : Z x s v = ∑ i, read i x s (v i) :=
    (ContinuousLinearMap.sum_comp_single ℂ (fun _ : Component => FourierLp) (Z x s) v).symm
  simp only [hSplit, map_sum, map_add, map_smul, smul_eq_mul]
  simpa only [pow_one] using hSeries.power hl 1

end QG.Scalar.Fields
