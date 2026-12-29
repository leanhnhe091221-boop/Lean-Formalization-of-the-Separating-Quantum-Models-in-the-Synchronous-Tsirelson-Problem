import SynchronousBinary.Tsirelson.HornRankTensor
import SynchronousBinary.Tsirelson.HornEuclidean
import SynchronousBinary.Tsirelson.HornSource

/-! A crossed projection for a family of subspaces supported in the
source flag. The sum of the ranks weighted by the spectral masses is
its unnormalized amplified trace. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Matrix
open scoped ComplexOrder

namespace FlagRank
variable {B : Type} [CStarAlgebra B] {D : ℕ} {G : Type} [Fintype G] [DecidableEq G]

abbrev Col (D : ℕ) (G : Type) := (Fin 3 × Fin D) × G
abbrev Atom (D : ℕ) := Fin 3 × Fin (D+1)
abbrev Sub (I : Type) [Fintype I] := Submodule ℂ (EuclideanSpace ℂ I)

def cuts (E : Fin 3 → Fin (D+1) → B) (q : Fin 3 × Fin D) : B :=
  ∑ a : Fin (D+1), if q.2.val < a.val then E q.1 a else 0

def dom (E : Fin 3 → Fin (D+1) → B) (G : Type) [DecidableEq G] :
    Matrix (Col D G) (Col D G) B := diagonal (fun i => cuts E i.1)

def part (E : Fin 3 → Fin (D+1) → B) (S : Atom D → Sub (Col D G))
    (a : Atom D) := lift (proj (S a)) (E a.1 a.2)

def packet (E : Fin 3 → Fin (D+1) → B) (S : Atom D → Sub (Col D G)) :=
  ∑ a, part E S a

variable (E : Fin 3 → Fin (D+1) → B) (hE : ∀ j a, IsStarProjection (E j a))
    (ho : ∀ j a b, a ≠ b → E j a * E j b = 0)
    (S : Atom D → Sub (Col D G)) (hs : ∀ a, S a ≤ source D G a.1 a.2.val)

include hs in
lemma cross {a b : Atom D} (hab : a.1 ≠ b.1) : proj (S a) * proj (S b) = 0 := by
  ext i j
  rw [mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.1.1 = a.1 ∧ k.1.2.val < a.2.val
  · have h : ¬ (k.1.1 = b.1 ∧ k.1.2.val < b.2.val) := fun h => hab (hk.1.symm.trans h.1)
    rw [proj_row (S b) k (fun x hx => source_zero h x (hs b hx)),mul_zero]
  · rw [proj_col (S a) k (fun x hx => source_zero hk x (hs a hx)),zero_mul]

include hE ho hs in
lemma packet_proj : IsStarProjection (packet E S) := by
  apply sum_proj
  · intro a
    exact lift_proj (proj_isProjection _) (hE _ _)
  · intro a b h
    rw [part,part,lift_mul]
    by_cases hab : a.1=b.1
    · rw [hab,ho _ _ _ (fun he => h (Prod.ext hab he)),lift_zero']
    · rw [cross S hs hab,lift_zero]

include hE ho in
lemma cuts_mul {a : Atom D} {q : Fin 3 × Fin D} (h : q.1=a.1 ∧ q.2.val<a.2.val) :
    cuts E q * E a.1 a.2 = E a.1 a.2 := by
  unfold cuts
  rw [Finset.sum_mul,Finset.sum_eq_single_of_mem a.2 (Finset.mem_univ _),if_pos h.2,h.1,
    (hE _ _).isIdempotentElem.eq]
  intro b _ hb
  split
  · rw [h.1,ho _ _ _ hb]
  · rw [zero_mul]

include hE ho hs in
lemma dom_packet : dom E G * packet E S = packet E S := by
  rw [packet,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ext i j
  rw [dom,diagonal_mul]
  change cuts E i.1 * (proj (S a) i j • E a.1 a.2) = proj (S a) i j • E a.1 a.2
  by_cases h : i.1.1 = a.1 ∧ i.1.2.val < a.2.val
  · rw [mul_smul_comm,cuts_mul E hE ho h]
  · rw [proj_row (S a) i (fun x hx => source_zero h x (hs a hx)),zero_smul,mul_zero]

include hE ho hs in
lemma packet_dom : packet E S * dom E G = packet E S := by
  have he : star (dom E G) = dom E G := by
    ext i j
    simp only [dom,star_eq_conjTranspose,conjTranspose_apply]
    by_cases h : i=j
    · subst i
      rw [diagonal_apply_eq]
      simp only [cuts,star_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split
      · exact (hE _ _).isSelfAdjoint.star_eq
      · exact star_zero _
    · rw [diagonal_apply_ne _ (Ne.symm h),diagonal_apply_ne _ h,star_zero]
  have h := congrArg star (dom_packet E hE ho S hs)
  rwa [star_mul,(packet_proj E hE ho S hs).isSelfAdjoint.star_eq,he] at h

lemma packet_mass [PartialOrder B] (τ : B →ₚ[ℂ] ℂ) :
    mass τ (packet E S) = ∑ a : Atom D, (τ (E a.1 a.2)).re * Module.finrank ℂ (S a) := by
  rw [packet,sum_mass]
  exact Finset.sum_congr rfl fun a _ => lift_mass τ _ _ (proj_trace _)

include hE ho hs in
lemma packet_image {R : Type} [Fintype R] [DecidableEq R] (U : Matrix R (Col D G) ℂ)
    (W : Sub R) (hw : ∀ a, ∀ x ∈ S a, Matrix.toEuclideanLin U x ∈ W) :
    let T := Matrix.of fun i j => U i j • cuts E j.1
    lift (proj W) (1:B) * (T * packet E S) = T * packet E S := by
  dsimp only
  rw [←lift_diag U (fun i => cuts E i.1),Matrix.mul_assoc,
    show diagonal (fun i : Col D G => cuts E i.1) = dom E G by rfl,dom_packet E hE ho S hs]
  rw [packet,Matrix.mul_sum,Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [part,lift_mul,lift_mul,proj_preserves U _ W (hw a),one_mul]

end FlagRank

end SynchronousBinary.Tsirelson.Weighted.Horn
