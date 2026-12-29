import SynchronousBinary.Tsirelson.WeightedHornBlocks

/-! The set of triples of marginal laws (X,Y,X+Y) obtained in a
matrix limit with bounded lifts is closed and convex. Its coordinates
are all real power moments, with the topology of pointwise convergence. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis Filter Set
open scoped Topology Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

abbrev Triple := Fin 3 → ℕ → ℝ

def data {A : Type*} [Ring A] (f : A → ℂ) (x y : A) : Triple :=
  fun i k => (f ((![x,y,x+y] i)^k)).re

def trials (K : ℝ) : Set Triple :=
  {t | ∃ (d : ℕ) (_ : 0 < d) (x y : CMatrix d),
    IsSelfAdjoint x ∧ IsSelfAdjoint y ∧ matrixOpNorm x ≤ K ∧ matrixOpNorm y ≤ K ∧
    data normalizedTrace x y = t}

theorem trials_mix {K : ℝ} {x y : Triple} (hx : x ∈ trials K) (hy : y ∈ trials K)
    {m n : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    ((m:ℝ)/n) • x + (1-(m:ℝ)/n) • y ∈ trials K := by
  obtain ⟨d,hd,a,b,ha,hb,hA,hB,rfl⟩ := hx
  obtain ⟨e,he,c,f,hc,hf,hC,hF,rfl⟩ := hy
  obtain ⟨k,hk,F,ht⟩ := matrix_mixture hd he hn hm
  have hac : IsSelfAdjoint (a,c) := Prod.ext ha.star_eq hc.star_eq
  have hbf : IsSelfAdjoint (b,f) := Prod.ext hb.star_eq hf.star_eq
  refine ⟨k,hk,F (a,c),F (b,f),hac.map F,hbf.map F,
    (NonUnitalStarAlgHom.norm_apply_le F _).trans (max_le hA hC),
    (NonUnitalStarAlgHom.norm_apply_le F _).trans (max_le hB hF),?_⟩
  have eq (u : CMatrix d) (v : CMatrix e) (r : ℕ) :
      (normalizedTrace ((F (u,v))^r)).re =
        ((m:ℝ)/n) * (normalizedTrace (u^r)).re +
        (1-(m:ℝ)/n) * (normalizedTrace (v^r)).re := by
    rw [← map_pow]
    exact ht _ _
  funext i r
  fin_cases i
  · exact eq a c r
  · exact eq b f r
  · change (normalizedTrace ((F (a,c) + F (b,f))^r)).re = _
    rw [← map_add F]
    exact eq (a+b) (c+f) r

theorem trials_convex (K : ℝ) : Convex ℝ (closure (trials K)) := by
  intro x hx y hy a b ha hb hab
  let f := fun p : Triple × Triple => a • p.1 + b • p.2
  have hxy : (x,y) ∈ closure (trials K ×ˢ trials K) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  have hf : Continuous f := by unfold f; fun_prop
  apply (closure_minimal (t := f ⁻¹' closure (trials K)) _
    (isClosed_closure.preimage hf)) hxy
  rintro ⟨p,q⟩ ⟨hp,hq⟩
  let t (n : ℕ) := (⌊a*(2:ℝ)^n⌋₊:ℝ) / 2^n
  have ht : Tendsto t atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hm (n : ℕ) : ⌊a*(2:ℝ)^n⌋₊ ≤ 2^n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (by positivity : 0 ≤ (2:ℝ)^n)
  change a • p + b • q ∈ closure (trials K)
  rw [show b = 1-a by linarith]
  refine mem_closure_of_tendsto (f := fun n => t n • p + (1-t n) • q)
    ((ht.smul_const p).add ((tendsto_const_nhds.sub ht).smul_const q)) (.of_forall fun n => ?_)
  simpa only [t,Nat.cast_pow,Nat.cast_ofNat] using trials_mix hp hq (by positivity) (hm n)

theorem from_hull {K : ℝ} (hK : 0 ≤ K) {l : Triple} (hl : l ∈ closure (trials K)) :
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (x y : MQ d),
      IsSelfAdjoint x ∧ IsSelfAdjoint y ∧ data (utrace d hd) x y = l := by
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp hl
  choose d hd U V hU hV hb hc he using fun n =>
    (show ∃ (d : ℕ) (_ : 0 < d) (x y : CMatrix d),
      IsSelfAdjoint x ∧ IsSelfAdjoint y ∧ matrixOpNorm x ≤ K ∧ matrixOpNorm y ≤ K ∧
        data normalizedTrace x y = s n from hs n)
  let B : BoundedMatrixSequence d := ⟨U,K,hK,hb⟩
  let D : BoundedMatrixSequence d := ⟨V,K,hK,hc⟩
  have hb' : IsSelfAdjoint B := Subtype.ext (funext fun n => (hU n).star_eq)
  have hd' : IsSelfAdjoint D := Subtype.ext (funext fun n => (hV n).star_eq)
  refine ⟨d,hd,quot d B,quot d D,hb'.map (matrixQuotientStarAlgHom d (hyperfilter ℕ : Filter ℕ)),
    hd'.map (matrixQuotientStarAlgHom d (hyperfilter ℕ : Filter ℕ)),?_⟩
  funext i k
  have hi := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) k).mono_left
    Nat.hyperfilter_le_atTop
  let W : BoundedMatrixSequence d := ![B,D,B+D] i
  have eq : ![quot d B,quot d D,quot d B + quot d D] i = quot d W := by
    fin_cases i
    · rfl
    · rfl
    · exact (map_add (quot d) B D).symm
  unfold data
  rw [eq]
  apply tendsto_nhds_unique (powers_tendsto d hd W k)
  apply hi.congr
  intro m
  rw [← he m]
  fin_cases i <;> rfl

end SynchronousBinary.Tsirelson.Weighted.Horn
