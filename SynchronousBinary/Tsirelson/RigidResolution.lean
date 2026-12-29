import SynchronousBinary.Tsirelson.RigidClassification

/-! Spectral subspaces and the polar isometries on the edges of the path.
All constructions take place inside the given unital C⋆-algebra. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι]

structure Resolution (x : ι → ℝ) (D : A) (P : ι → A) : Prop where
  simple : Function.Injective x
  self : IsSelfAdjoint D
  proj : ∀ i, IsStarProjection (P i)
  sum : ∑ i, P i = 1
  eig : ∀ i, D * P i = x i • P i

theorem resolve {x : ι → ℝ} {D : A} (hs : IsSelfAdjoint D)
    (hx : Function.Injective x) (he : spectrum ℝ D = Set.range x) :
    ∃ P, Resolution x D P := by
  classical
  let S := spectrum ℝ D
  have hfinite : S.Finite := by dsimp only [S]; rw [he]; exact Set.finite_range x
  let : Fintype S := hfinite.fintype
  let F := cfcHom (R := ℝ) hs
  let e (i : ι) : C(S,ℝ) := ⟨fun t => if x i = t.val then 1 else 0,
    continuous_of_discreteTopology⟩
  have heproj (i : ι) : IsStarProjection (e i) := by
    constructor
    · change e i * e i = e i
      ext t; by_cases h : x i = t.val <;> simp [e,h]
    · ext t; simp
  have hsum : ∑ i, e i = 1 := by
    ext t
    have ht : t.val ∈ Set.range x := he ▸ t.property
    obtain ⟨j,hj⟩ := ht
    simp [ContinuousMap.sum_apply,e,← hj,hx.eq_iff]
  have heig (i : ι) : (ContinuousMap.id ℝ).restrict S * e i = x i • e i := by
    ext t
    by_cases h : x i = t.val <;> simp [e,h]
  refine ⟨fun i => F (e i),hx,hs,fun i => (heproj i).map F,?_,?_⟩
  · rw [← map_sum,hsum,map_one]
  · intro i
    have h : F ((ContinuousMap.id ℝ).restrict S) = D := cfcHom_id hs
    exact (congrArg (fun z => z * F (e i)) h.symm).trans
      (by rw [← map_mul,heig,map_smul])

namespace Resolution
variable {x : ι → ℝ} {D : A} {P : ι → A} (r : Resolution x D P)
include r

lemma right_eig (i : ι) : P i * D = x i • P i := by
  simpa only [star_mul,r.self.star_eq,(r.proj i).isSelfAdjoint.star_eq,star_smul,
    star_trivial] using congrArg star (r.eig i)

lemma annihilate {V : A} {a : ℝ} (he : D * V = a • V) (i : ι)
    (hn : x i ≠ a) : P i * V = 0 := by
  have h : x i • (P i * V) = a • (P i * V) := by
    rw [← smul_mul_assoc,← r.right_eig,mul_assoc,he,mul_smul_comm]
  apply smul_right_injective A (sub_ne_zero.mpr hn)
  simp only [sub_smul,h,sub_self,smul_zero]

lemma ortho {i j : ι} (hne : i ≠ j) : P i * P j = 0 :=
  r.annihilate (r.eig j) i (fun e => hne (r.simple e))

lemma support {V : A} {i : ι} (he : D * V = x i • V) : P i * V = V := by
  classical
  calc
    _ = ∑ j, P j * V := by
      symm
      apply Finset.sum_eq_single i
      · intro j _ hne
        exact r.annihilate he j (fun e => hne (r.simple e))
      · simp
    _ = V := by rw [← Finset.sum_mul,r.sum,one_mul]

lemma complement (b : ℝ) : Resolution (fun i => b-x i) (b • (1 : A) - D) P := by
  refine ⟨fun _ _ he => r.simple (sub_right_injective he),?_,r.proj,r.sum,?_⟩
  · simp only [IsSelfAdjoint,star_sub,star_smul,star_trivial,star_one,r.self.star_eq]
  · intro i
    rw [sub_mul,smul_mul_assoc,one_mul,r.eig,sub_smul]

end Resolution

structure Realizes (p : Pair ι) (S T : A) (P : ι → A) : Prop where
  spec : Resolution p.x (p.u • S + p.v • T) P
  adj : IsSelfAdjoint S
  sq : S*S = 1
  sq' : T*T = 1
  endpoint : p.x p.endpt ≠ 0

namespace Pair
variable [DecidableEq ι] (p : Pair ι) (S : A) (P : ι → A)

def W (i : ι) := S*P i - p.f i • P i
def U (i : ι) := (p.g i)⁻¹ • p.W S P i

end Pair

namespace Realizes
variable [DecidableEq ι] {p : Pair ι} {S T : A} {P : ι → A} (r : Realizes p S T P)
include r

lemma reflected (i : ι) :
    (p.u • S + p.v • T) * p.W S P i = (-p.x i) • p.W S P i := by
  let D := p.u • S + p.v • T
  have hd : D * P i = p.x i • P i := r.spec.eig i
  have h := congrArg (fun Z : A => Z * P i) (pair_anticommutator r.sq r.sq' p.u p.v D rfl)
  change p.u • (D*S + S*D) * P i = (D*D + (p.u^2-p.v^2) • (1:A)) * P i at h
  rw [smul_mul_assoc,add_mul,mul_assoc,mul_assoc S,hd,mul_smul_comm,add_mul (D*D),
    mul_assoc D D,hd,mul_smul_comm,hd,smul_mul_assoc,one_mul] at h
  change D * (S*P i - p.f i • P i) = (-p.x i) • (S*P i - p.f i • P i)
  rw [mul_sub,mul_smul_comm,hd]
  apply smul_right_injective A p.hu.ne'
  calc
    _ = p.u • (D*(S*P i) + p.x i • (S*P i)) -
      (p.u*p.x i*p.f i) • P i - (p.u*p.x i) • (S*P i) := by module
    _ = _ := by
      rw [h]
      have hi := p.diag_formula i
      calc
        _ = (-p.u*p.x i) • (S*P i) +
          ((p.x i ^ 2 + p.u ^ 2 - p.v ^ 2) - p.u*p.x i*p.f i) • P i := by module
        _ = _ := by rw [← hi]; module

lemma off (i : ι) : P i * p.W S P i = 0 := by
  have hn : p.x i ≠ 0 := by
    by_cases e : i = p.endpt
    · rw [e]; exact r.endpoint
    exact p.interior_ne_zero e
  exact r.spec.annihilate (r.reflected i) i (by intro e; apply hn; linarith)

lemma by_flip {i : ι} (hi : i ≠ p.endpt) :
    P (p.flip i) * p.W S P i = p.W S P i := by
  apply r.spec.support
  rw [p.reflect i hi]
  exact r.reflected i

lemma adjoint_sq (i : ι) : star (p.W S P i) * p.W S P i = p.g i ^ 2 • P i := by
  have hpp := (r.spec.proj i).isIdempotentElem.eq
  have hps : P i * (S * P i) = p.f i • P i := by
    have h := r.off i
    rw [Pair.W,mul_sub,mul_smul_comm,hpp,sub_eq_zero] at h
    exact h
  calc
    _ = P i * (S * p.W S P i) - p.f i • (P i * p.W S P i) := by
      rw [Pair.W,star_sub,star_mul,star_smul,star_trivial (p.f i),r.adj.star_eq,
        (r.spec.proj i).isSelfAdjoint.star_eq,sub_mul,smul_mul_assoc,mul_assoc]
    _ = _ := by
      rw [r.off,smul_zero,sub_zero,Pair.W,mul_sub,← mul_assoc,r.sq,one_mul,
        mul_smul_comm,mul_sub,hpp,mul_smul_comm,hps]
      have h : p.g i ^ 2 = 1 - p.f i ^ 2 := by linarith only [p.circle i]
      rw [h]; module

lemma endpoint_zero : p.W S P p.endpt = 0 := by
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [r.adjoint_sq,p.g_endpt]
  simp

lemma cross {i : ι} (hi : i ≠ p.endpt) :
    p.W S P i = P (p.flip i) * S * P i := by
  have hn : p.flip i ≠ i := fun h => hi ((p.fixed i).mp h)
  calc
    _ = P (p.flip i) * p.W S P i := (r.by_flip hi).symm
    _ = _ := by rw [Pair.W,mul_sub,mul_smul_comm,r.spec.ortho hn,smul_zero,
      sub_zero,mul_assoc]

lemma flip_adj {i : ι} (hi : i ≠ p.endpt) :
    star (p.W S P i) = p.W S P (p.flip i) := by
  have hn : p.flip i ≠ p.endpt := fun he => hi (by rw [← p.inv i,he,p.flip_endpt])
  rw [r.cross hi,r.cross hn,p.inv,star_mul,star_mul,r.adj.star_eq,
    (r.spec.proj i).isSelfAdjoint.star_eq,(r.spec.proj (p.flip i)).isSelfAdjoint.star_eq,
    mul_assoc]

lemma initial {i : ι} (hi : i ≠ p.endpt) :
    star (p.U S P i) * p.U S P i = P i := by
  rw [Pair.U,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,r.adjoint_sq,
    smul_smul,smul_smul,← pow_two,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (p.g_pos hi).ne'),one_smul]

lemma adjoint {i : ι} (hi : i ≠ p.endpt) :
    star (p.U S P i) = p.U S P (p.flip i) := by
  rw [Pair.U,star_smul,star_trivial,r.flip_adj hi,Pair.U,p.g_flip]

lemma final {i : ι} (hi : i ≠ p.endpt) :
    p.U S P i * star (p.U S P i) = P (p.flip i) := by
  have hn : p.flip i ≠ p.endpt := fun he => hi (by rw [← p.inv i,he,p.flip_endpt])
  have h := r.initial hn
  rwa [← r.adjoint hi,star_star] at h

lemma U_eq (i : ι) : p.g i • p.U S P i = p.W S P i := by
  by_cases e : i = p.endpt
  · rw [e,p.g_endpt,zero_smul,r.endpoint_zero]
  rw [Pair.U,smul_smul,mul_inv_cancel₀ (p.g_pos e).ne',one_smul]

end Realizes
end SynchronousBinary.Tsirelson.Rigid
