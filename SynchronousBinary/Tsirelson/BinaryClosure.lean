import SynchronousBinary.Tsirelson.BinarySpatial
import SynchronousBinary.TracialGNSRight
import Mathlib.Analysis.CStarAlgebra.lpSpace

/-! Closedness of the full commuting model. An ultralimit of vector states on
the bounded operator product is a state. Its GNS representation preserves both
sets of projections and their commutation. No synchrony or traciality is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
open Filter TracialGNS
open scoped ENNReal Topology
namespace Limit

structure Strategy (ι : Type) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  x : H
  unit : ‖x‖ = 1
  E : ι → H →L[ℂ] H
  F : ι → H →L[ℂ] H
  left : ∀ i, IsStarProjection (E i)
  right : ∀ j, IsStarProjection (F j)
  comm : ∀ i j, Commute (E i) (F j)

attribute [instance] Strategy.normed Strategy.inner Strategy.complete

abbrev Strategy.Op (s : Strategy ι) := s.H →L[ℂ] s.H
abbrev Strategy.prob (s : Strategy ι) := table s.E s.F s.x

lemma of_qc {p : Table ι} (hp : p ∈ Qc ι) : ∃ s : Strategy ι, s.prob = p := by
  obtain ⟨H,_,_,_,E,F,x,hx,hE,hF,hc,rfl⟩ := hp
  exact ⟨⟨H,x,hx,E,F,hE,hF,hc⟩,rfl⟩

variable (s : ℕ → Strategy ι)

instance (z : Strategy ι) : Nontrivial z.Op := by
  have h : z.x ≠ 0 := fun e => one_ne_zero (z.unit.symm.trans (by rw [e,norm_zero]))
  exact ⟨1,0,fun e => h (congrArg (fun f : z.Op => f z.x) e)⟩

def Product : Type := lp (fun n => (s n).Op) ∞

instance : CStarAlgebra (Product s) := by
  let : CStarAlgebra (lp (fun n => (s n).Op) ∞) := {}
  exact inferInstanceAs (CStarAlgebra (lp (fun n => (s n).Op) ∞))

instance : PartialOrder (Product s) := CStarAlgebra.spectralOrder _
instance : StarOrderedRing (Product s) := CStarAlgebra.spectralOrderedRing _

def ev (n : ℕ) : Product s →⋆ₐ[ℂ] (s n).Op where
  toFun a := (show lp (fun n => (s n).Op) ∞ from a) n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

lemma ext (a b : Product s) (h : ∀ n, ev s n a = ev s n b) : a = b :=
  Subtype.ext (funext h)

def pack (P : ∀ n, (s n).Op) (h : ∀ n, IsStarProjection (P n)) : Product s :=
  (show lp (fun n => (s n).Op) ∞ from ⟨P,memℓp_infty
    ⟨1,by rintro _ ⟨n,rfl⟩; exact (h n).norm_le⟩⟩)

lemma pack_projection (P : ∀ n, (s n).Op) (h : ∀ n, IsStarProjection (P n)) :
    IsStarProjection (pack s P h) := by
  refine isStarProjection_iff'.mpr ⟨ext s _ _ ?_,ext s _ _ ?_⟩
  · intro n
    rw [map_mul]
    exact (h n).isIdempotentElem.eq
  · intro n
    rw [map_star]
    exact (h n).isSelfAdjoint.star_eq

abbrev U := (hyperfilter ℕ : Filter ℕ)
def coord (n : ℕ) (a : Product s) := vectorState (s n).x (ev s n a)
def lim (a : Product s) := limUnder U (fun n => coord s n a)

theorem converges (a : Product s) :
    Tendsto (fun n => coord s n a) U (𝓝 (lim s a)) := by
  apply tendsto_nhds_limUnder
  let f n := coord s n a
  have hb (n : ℕ) : f n ∈ Metric.closedBall (0 : ℂ) ‖a‖ := by
    simp only [Metric.mem_closedBall,dist_zero_right]
    change ‖inner ℂ (s n).x (ev s n a (s n).x)‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(s n).unit,one_mul]
    refine ((ev s n a).le_opNorm _).trans ?_
    rw [(s n).unit,mul_one]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero
      (show lp (fun n => (s n).Op) ∞ from a) n
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) ‖a‖).ultrafilter_le_nhds
    ((hyperfilter ℕ).map f) (le_principal_iff.mpr (show ∀ᶠ n in U,
      f n ∈ Metric.closedBall (0 : ℂ) ‖a‖ from Eventually.of_forall hb))
  exact ⟨z,hz⟩

def linear : Product s →ₗ[ℂ] ℂ where
  toFun := lim s
  map_add' a b := by
    apply tendsto_nhds_unique (converges s (a+b))
    simpa only [coord,map_add] using (converges s a).add (converges s b)
  map_smul' z a := by
    apply tendsto_nhds_unique (converges s (z • a))
    simpa only [coord,map_smul,smul_eq_mul,RingHom.id_apply] using (converges s a).const_mul z

def state : Product s →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (linear s) (by
  intro a ha
  apply ge_of_tendsto' (converges s a)
  intro n
  apply (vectorState (s n).x).map_nonneg
  have h := star_mul_self_nonneg (ev s n (CFC.sqrt a))
  rwa [← map_star,← map_mul,(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self _ ha] at h)

lemma state_one : state s 1 = 1 := by
  apply tendsto_nhds_unique (converges s 1)
  simp [coord,fun n => vectorState_one _ (s n).unit]

lemma map_outcome {A B : Type} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) (x : A) (a : Bool) :
    φ (outcome x a) = outcome (φ x) a := by cases a <;> simp [outcome]

theorem closed {p : Table ι} (ht : Tendsto (fun n => (s n).prob) atTop (𝓝 p)) :
    p ∈ Qc ι := by
  let E i := pack s (fun n => (s n).E i) (fun n => (s n).left i)
  let F j := pack s (fun n => (s n).F j) (fun n => (s n).right j)
  let φ := (state s).gnsStarAlgHom
  let ξ := vacuum (state s)
  refine ⟨(state s).GNS,inferInstance,inferInstance,inferInstance,fun i => φ (E i),
    fun j => φ (F j),ξ,vacuum_norm _ (state_one s),
    fun i => (pack_projection s _ _).map φ,fun j => (pack_projection s _ _).map φ,?_,?_⟩
  · intro i j
    apply Commute.map _ φ
    apply ext s
    intro n
    rw [map_mul,map_mul]
    exact ((s n).comm i j).eq
  funext i j a b
  let z := outcome (E i) a * outcome (F j) b
  have hs : inner ℂ ξ (φ z ξ) = state s z := by
    simp [ξ,φ,vacuum,PositiveLinearMap.gnsStarAlgHom,PositiveLinearMap.preGNS_inner_def]
  have hc := Complex.continuous_re.continuousAt.tendsto.comp (converges s z)
  have he : Tendsto (fun n => (s n).prob i j a b) U (𝓝 (p i j a b)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp ht i) j) a) b).mono_left Nat.hyperfilter_le_atTop
  simp only [table,← map_outcome,← map_mul]
  change (inner ℂ ξ (φ z ξ)).re = _
  rw [hs]
  apply tendsto_nhds_unique hc
  refine he.congr (fun n => ?_)
  simp only [Function.comp_apply,coord,z,map_mul,map_outcome]
  rfl

end Limit

theorem qc_closed [Fintype ι] : IsClosed (Qc ι) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨p,h,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose s hs using fun n => Limit.of_qc (h n)
  apply Limit.closed s
  simpa only [hs] using ht

theorem qa_subset_qc [Fintype ι] : Qa ι ⊆ Qc ι :=
  closure_minimal (q_subset_qs.trans qs_subset_qc) qc_closed

end SynchronousBinary.Tsirelson.Binary
