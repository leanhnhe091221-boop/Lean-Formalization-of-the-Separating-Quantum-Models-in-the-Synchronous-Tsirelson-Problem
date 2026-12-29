import SynchronousBinary.Tsirelson.RigidLiftUnits
import SynchronousBinary.Tsirelson.RigidGeneric

/-! Operator norm stability of the four-symmetry relation, uniformly over
unital C⋆-algebras. The contradiction uses the ordinary norm reduced product. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter Reduction
open scoped Topology

universe u
variable {n : ℕ}

def Near {B : Type*} [CStarAlgebra B] (p : Weights n) (ε : ℝ) (S T U V : B) : Prop :=
  ∃ E : Site n → Site n → B, MatrixUnits E ∧
    ‖S-amplify E p.first.S‖ < ε ∧ ‖T-amplify E p.first.T‖ < ε ∧
    ‖U-amplify E p.second.S‖ < ε ∧ ‖V-amplify E p.second.T‖ < ε

def Defect {B : Type*} [CStarAlgebra B] (p : Weights n) (S T U V : B) : B :=
  (p.u • S + p.v • T) + (p.w • U + p.z • V) - p.b • (1 : B)

def Exact (p : Weights n) : Prop :=
  ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] (S T U V : B),
    IsSelfAdjoint S → IsSelfAdjoint T → IsSelfAdjoint U → IsSelfAdjoint V →
    S*S = 1 → T*T = 1 → U*U = 1 → V*V = 1 → Defect p S T U V = 0 →
    Amplification p S T U V

lemma exact_of_admissible (p : Weights n) (h : Admissible p) : Exact.{u} p := by
  intro B _ _ S T U V hs ht hu hv hS hT hU hV hd
  exact weighted_amplification p h.1 h.2.1 h.2.2.1 h.2.2.2 hs ht hu hv hS hT hU hV
    (sub_eq_zero.mp hd)

lemma exact_equal (n : ℕ) : Exact.{u} (caseII n) := by
  intro B _ _ S T U V hs ht hu hv hS hT hU hV hd
  apply equal_amplification n hs ht hu hv hS hT hU hV
  simpa only [Defect,caseII,one_smul,sub_eq_zero] using hd

lemma map_defect {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (p : Weights n) (φ : B →⋆ₐ[ℂ] C) (S T U V : B) :
    φ (Defect p S T U V) = Defect p (φ S) (φ T) (φ U) (φ V) := by
  simp only [Defect,map_add,map_sub,map_real,map_one]

section Sequence
variable (A : ℕ → Type u) [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]

lemma eventual_match {L : Site n → Site n → ProdAlg A} {E : Site n → Site n → Q A}
    (hL : ∀ i j, π A (L i j) = E i j) {S : ProdAlg A} (M : Mat n)
    (hs : π A S = amplify E M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ‖ev A k S - amplify (fun i j => ev A k (L i j)) M‖ < ε := by
  have hz : ‖mk A (S-amplify L M)‖ < ε := by
    change ‖π A (S-amplify L M)‖ < ε
    simp only [map_sub,map_amplify,hL,hs,sub_self,norm_zero]
    exact he
  filter_upwards [eventual_bound A _ hz] with k hk
  change ‖ev A k (S-amplify L M)‖ < ε at hk
  rwa [map_sub,map_amplify] at hk

lemma norm_stability_sequence (p : Weights n) (hex : Exact.{u} p)
    (S T U V : ProdAlg A) (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hS : S*S = 1) (hT : T*T = 1) (hU : U*U = 1) (hV : V*V = 1)
    (hd : Tendsto (fun i => ‖Defect p (S i) (T i) (U i) (V i)‖) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, Near p ε (S k) (T k) (U k) (V k) := by
  have hz : π A (Defect p S T U V) = 0 := by
    apply (show π A (Defect p S T U V) = 0 ↔ _ from
      (Ideal.Quotient.eq_zero_iff_mem (I := null A) (a := Defect p S T U V))).mpr
    exact hd
  rw [map_defect] at hz
  obtain ⟨E,hE,h₁,h₂,h₃,h₄⟩ := hex (Q A) (π A S) (π A T) (π A U) (π A V)
    (hs.map _) (ht.map _) (hu.map _) (hv.map _)
    (by rw [← map_mul,hS,map_one]) (by rw [← map_mul,hT,map_one])
    (by rw [← map_mul,hU,map_one]) (by rw [← map_mul,hV,map_one]) hz
  obtain ⟨L,hL,hh⟩ := lift_units A E hE
  filter_upwards [hh,eventual_match A hL _ h₁ he,eventual_match A hL _ h₂ he,
    eventual_match A hL _ h₃ he,eventual_match A hL _ h₄ he] with k hk a b c d
  exact ⟨_,hk,a,b,c,d⟩

lemma section_symmetry (S : ∀ i, A i) (hs : ∀ i, IsSelfAdjoint (S i)) (hS : ∀ i, S i*S i = 1) :
    ∃ a : ProdAlg A, IsSelfAdjoint a ∧ a*a=1 ∧ ∀ i, a i = S i := by
  have hb (i : ℕ) : ‖S i‖ ≤ 1 := by
    have he : ‖star (S i) * S i‖ = ‖S i‖ * ‖S i‖ := CStarRing.norm_star_mul_self
    rw [(hs i).star_eq,hS,norm_one] at he
    nlinarith
  let a : ProdAlg A := ⟨S,memℓp_infty ⟨1,by rintro _ ⟨i,rfl⟩; exact hb i⟩⟩
  exact ⟨a,Subtype.ext (funext fun i => (hs i).star_eq),Subtype.ext (funext hS),fun _ => rfl⟩

end Sequence

structure Counter (p : Weights n) (ε δ : ℝ) where
  B : Type u
  [algebra : CStarAlgebra B]
  [nonzero : Nontrivial B]
  S : B
  T : B
  U : B
  V : B
  hs : IsSelfAdjoint S
  ht : IsSelfAdjoint T
  hu : IsSelfAdjoint U
  hv : IsSelfAdjoint V
  hS : S*S=1
  hT : T*T=1
  hU : U*U=1
  hV : V*V=1
  small : ‖Defect p S T U V‖ < δ
  far : ¬ Near p ε S T U V

attribute [local instance] Counter.algebra Counter.nonzero

def Stable (p : Weights n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] (S T U V : B),
    IsSelfAdjoint S → IsSelfAdjoint T → IsSelfAdjoint U → IsSelfAdjoint V →
    S*S = 1 → T*T = 1 → U*U = 1 → V*V = 1 → ‖Defect p S T U V‖ < δ → Near p ε S T U V

theorem stable_of_exact (p : Weights n) (hex : Exact.{u} p) : Stable.{u} p := by
  intro ε he
  by_contra hno
  have bad (k : ℕ) : Nonempty (Counter.{u} p ε (1/((k:ℝ)+1))) := by
    by_contra hh
    apply hno
    refine ⟨1/((k:ℝ)+1),by positivity,?_⟩
    intro B _ _ S T U V hs ht hu hv hS hT hU hV hd
    by_contra h
    exact hh ⟨⟨B,S,T,U,V,hs,ht,hu,hv,hS,hT,hU,hV,hd,h⟩⟩
  let c k := Classical.choice (bad k)
  let A k := (c k).B
  let : ∀ k, CStarAlgebra (A k) := fun k => (c k).algebra
  let : ∀ k, Nontrivial (A k) := fun k => (c k).nonzero
  obtain ⟨S,hs,hS,s⟩ := section_symmetry A (fun i => (c i).S) (fun i => (c i).hs) (fun i => (c i).hS)
  obtain ⟨T,ht,hT,t⟩ := section_symmetry A (fun i => (c i).T) (fun i => (c i).ht) (fun i => (c i).hT)
  obtain ⟨U,hu,hU,u⟩ := section_symmetry A (fun i => (c i).U) (fun i => (c i).hu) (fun i => (c i).hU)
  obtain ⟨V,hv,hV,v⟩ := section_symmetry A (fun i => (c i).V) (fun i => (c i).hv) (fun i => (c i).hV)
  have hd : Tendsto (fun i => ‖Defect p (S i) (T i) (U i) (V i)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro i
    rw [s,t,u,v]
    exact (c i).small.le
  obtain ⟨k,hk⟩ := (norm_stability_sequence A p hex S T U V hs ht hu hv hS hT hU hV hd he).exists
  rw [s,t,u,v] at hk
  exact (c k).far hk

theorem weighted_stability (p : Weights n) (h : Admissible p) : Stable.{u} p :=
  stable_of_exact p (exact_of_admissible p h)

theorem equal_stability (n : ℕ) : Stable.{u} (caseII n) :=
  stable_of_exact _ (exact_equal n)

end SynchronousBinary.Tsirelson.Rigid
