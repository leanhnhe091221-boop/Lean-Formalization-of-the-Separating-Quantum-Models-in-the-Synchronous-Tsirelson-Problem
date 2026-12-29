import SynchronousBinary.Tsirelson.GlobalCriticalRepair

/-! Lemma 12.2. Quantitative comparison of the moving physical orbit
with the fixed orbit of the unperturbed minimum. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)

def act (u : unitary B) (x : B) := (u:B) * x * star (u:B)

def rotate (u : unitary B) (P : Fin 4 → B) (i : Fin 4) := act u (P i)

def dist₁ (P R : Fin 4 → B) := ∑ i, two τ (P i - R i)

def distSq (P R : Fin 4 → B) := ∑ i, two τ (P i - R i) ^ 2

def orbitSq (P R : Fin 4 → B) := sInf (Set.range fun u : unitary B => distSq τ P (rotate u R))

def Projections (P : Fin 4 → B) := ∀ i, IsStarProjection (P i)

def FixedBound (A : Fin 4 → B) (z C : ℝ) : Prop :=
  ∀ P : Fin 4 → B, Projections P → ∃ u : unitary B,
    dist₁ τ P (rotate u A) ≤ C * two τ ((∑ i, P i) - z • (1:B))

/-- The displacements from the fixed tuple almost commute with any
unitary that almost fixes the original physical block. -/
def SmallMotion (A R : Fin 4 → B) (δ : ℝ) : Prop :=
  (∀ i, ‖R i - A i‖ ≤ δ) ∧
    ∀ u : unitary B, dist₁ τ (R-A) (rotate u (R-A)) ≤ δ * dist₁ τ A (rotate u A)

omit [PartialOrder B] [StarOrderedRing B] in
lemma act_sub (u : unitary B) (x y : B) : act u (x-y) = act u x - act u y := by
  simp only [act,mul_sub,sub_mul]

omit [PartialOrder B] [StarOrderedRing B] in
lemma act_mul (u : unitary B) (x y : B) : act u (x*y) = act u x * act u y := by
  unfold act
  simp only [mul_assoc]
  rw [← mul_assoc (star (u:B)) (u:B),u.property.1,one_mul]

omit [PartialOrder B] [StarOrderedRing B] in
lemma rotate_proj (u : unitary B) {P : Fin 4 → B} (hp : Projections P) :
    Projections (rotate u P) := by
  intro i
  constructor
  · change act u _ * act u _ = act u _
    rw [← act_mul,(hp i).isIdempotentElem.eq]
  · simp only [IsSelfAdjoint,rotate,act,star_mul,star_star,(hp i).isSelfAdjoint.star_eq,mul_assoc]

lemma dist₁_nonneg (P R : Fin 4 → B) : 0 ≤ dist₁ τ P R :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma dist₁_tri (P R T : Fin 4 → B) : dist₁ τ P T ≤ dist₁ τ P R + dist₁ τ R T := by
  unfold dist₁
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => two_tri τ _ _ _

lemma dist₁_symm (P R : Fin 4 → B) : dist₁ τ P R = dist₁ τ R P :=
  Finset.sum_congr rfl fun _ _ => two_symm τ _ _

lemma dist₁_bounds (P R : Fin 4 → B) :
    distSq τ P R ≤ dist₁ τ P R ^ 2 ∧ dist₁ τ P R ^ 2 ≤ 4 * distSq τ P R := by
  let a (i : Fin 4) := two τ (P i - R i)
  have h (i j : Fin 4) := mul_nonneg (show 0 ≤ a i from norm_nonneg _)
    (show 0 ≤ a j from norm_nonneg _)
  change (∑ i, a i ^ 2) ≤ (∑ i, a i)^2 ∧ (∑ i, a i)^2 ≤ 4 * ∑ i, a i ^ 2
  simp only [Fin.sum_univ_four]
  constructor
  · linarith only [h 0 1,h 0 2,h 0 3,h 1 2,h 1 3,h 2 3]
  · linarith only [sq_nonneg (a 0-a 1),sq_nonneg (a 0-a 2),sq_nonneg (a 0-a 3),
      sq_nonneg (a 1-a 2),sq_nonneg (a 1-a 3),sq_nonneg (a 2-a 3)]

lemma orbit_le (P R : Fin 4 → B) (u : unitary B) :
    orbitSq τ P R ≤ distSq τ P (rotate u R) := by
  have h : BddBelow (Set.range fun w : unitary B => distSq τ P (rotate w R)) :=
    ⟨0,by rintro _ ⟨w,rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  exact csInf_le h (Set.mem_range_self u)

omit [StarOrderedRing B] in
lemma trace_act (cyc : ∀ a b, τ (a*b) = τ (b*a)) (u : unitary B) (x : B) :
    τ (act u x) = τ x := by
  rw [act,cyc,← mul_assoc,u.property.1,one_mul]

lemma two_act (cyc : ∀ a b, τ (a*b) = τ (b*a)) (u : unitary B) (x : B) :
    two τ (act u x) = two τ x := by
  have hs : star (act u x) = act u (star x) := by
    rw [act,star_mul,star_star,star_mul,act,mul_assoc]
  simp only [two,PositiveLinearMap.preGNS_norm_def,PositiveLinearMap.ofPreGNS_toPreGNS,
    hs,← act_mul,trace_act τ cyc]

lemma orbit_rotate_le (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P R : Fin 4 → B) (u w : unitary B) :
    orbitSq τ P R ≤ distSq τ (rotate (star u) P) (rotate w R) := by
  refine (orbit_le τ P R (u*w)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_act τ cyc u (rotate (star u) P i - rotate w R i),act_sub]
  have h (x : B) : act u (act (star u) x) = x := by
    change (u:B)*(star (u:B)*x*star (star (u:B)))*star (u:B) = x
    rw [star_star,← mul_assoc,← mul_assoc,u.property.2,one_mul,mul_assoc,u.property.2,mul_one]
  unfold rotate
  rw [h]
  simp only [act,show ((u*w : unitary B) : B) = (u:B)*(w:B) from rfl,star_mul,mul_assoc]

lemma distSq_rotate (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (P R : Fin 4 → B) (u : unitary B) :
    distSq τ (rotate (star u) P) R = distSq τ P (rotate u R) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_act τ cyc (star u) (P i - rotate u R i),act_sub]
  have h (x : B) : act (star u) (act u x) = x := by
    change star (u:B)*((u:B)*x*star (u:B))*star (star (u:B)) = x
    rw [star_star,← mul_assoc,← mul_assoc,u.property.1,one_mul,mul_assoc,u.property.1,mul_one]
  simp only [rotate,h]

end SynchronousBinary.Tsirelson.GlobalCritical
