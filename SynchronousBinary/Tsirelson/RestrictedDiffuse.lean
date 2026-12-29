import SynchronousBinary.Tsirelson.RestrictedClass
import SynchronousBinary.Tsirelson.RestrictedScalar
import SynchronousBinary.HyperfiniteNormalFactor

/-! Growing sizes give diffuse extensions in the restricted class, via
successive half-trace projections in the scalar matrix subalgebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter MatrixAnalysis VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000

theorem growing_diffuse (X : Space) (hx : IsFactor X.M)
    (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hg : Tendsto d (U : Filter ℕ) atTop) :
    Diffuse (product (fun i => X.amp (d i) (hd i)) U).M := by
  let Y := product (fun i => X.amp (d i) (hd i)) U
  apply Hyperfinite.factor_diffuse_of_small_projections Y.M Y.tr Y.cyc (faithful _ U)
    (amplification_product_factor X hx d hd U hU)
  intro ε hε
  obtain ⟨F,_,ht⟩ := scalar_embedding X d hd U hU
  have h (n : ℕ) : ∃ e : MatrixTracialQuotient d (U : Filter ℕ), IsStarProjection e ∧
      (matrixUltratrace d hd U e).re = (1/2:ℝ)^n := by
    induction n with
    | zero => exact ⟨1,IsStarProjection.one _,by rw [matrixUltratrace_one,Complex.one_re,pow_zero]⟩
    | succ n ih =>
      obtain ⟨p,hp,hpn⟩ := ih
      obtain ⟨e,he,_,het⟩ := matrixQuotient_projection_half_trace d hd U hg p hp
      exact ⟨e,he,by rw [het,hpn,pow_succ]; ring⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨p,hp,hpn⟩ := h n
  have ht' : (Y.tr (F p)).re = (1/2:ℝ)^n := (congrArg Complex.re (ht p)).trans hpn
  refine ⟨F p,hp.map F,?_,ht'.trans_lt hn⟩
  intro hz
  rw [hz,map_zero,Complex.zero_re] at ht'
  exact (show 0 < (1/2:ℝ)^n by positivity).ne ht'

theorem matrixLimit_mem (X : Space) (d : ℕ → ℕ) (hd : ∀ i, 0 < d i)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : InClass X (matrixLimit d hd U) :=
  ⟨d,hd,U,hU,scalar_limit X d hd U hU⟩

universe u
theorem InClass.diffuse_extension {X Y : Space.{u}} (h : InClass X Y) (hf : IsFactor X.M) :
    ∃ Z : Space.{u}, InClass X Z ∧ IsFactor Z.M ∧ Diffuse Z.M ∧
      (∀ a, Z.tr (star a*a) = 0 → a = 0) ∧ NormalOnPositive Z.M Z.tr ∧ Maps Y Z := by
  obtain ⟨T,hT,tf,_,_,g⟩ := h.factor_extension hf
  let U := hyperfilter ℕ
  have hu : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let A := fun n => T.amp (n+1) (Nat.succ_pos n)
  let Z := product A U
  have c : Maps T (product (fun _ => T) U) := ⟨(mk _ U).comp (constant T),constant_trace T _⟩
  have t : Tendsto (fun n => n+1) (U : Filter ℕ) atTop :=
    (tendsto_add_atTop_nat 1).mono_left hu
  exact ⟨Z,InClass.ultraproduct (fun i => hT.amp (i+1) (Nat.succ_pos i)) U hu,
    amplification_product_factor T tf _ Nat.succ_pos U hu,
    growing_diffuse T tf _ Nat.succ_pos U hu t,faithful A U,normal A U,
    (g.trans c).trans (maps_product (fun i => Maps.into_amp T (i+1) (Nat.succ_pos i)) U hu)⟩

end SynchronousBinary.Tsirelson.Restricted
