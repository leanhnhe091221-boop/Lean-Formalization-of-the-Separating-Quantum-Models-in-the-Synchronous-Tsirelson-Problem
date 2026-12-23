import SynchronousBinary.Six.Analysis.SixCommonRoot

/-! Glue the two spectral partitions separately in the two active intervals.
At their boundary all scalar levels agree, so no product of the two PVMs and
no cross-PVM commutation is required. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Polynomial Front
open scoped CStarAlgebra ComplexOrder Classical
variable {I J : Type} {A : Type*} [Fintype I] [Fintype J] [CStarAlgebra A]

/-- Spectral homomorphism for a PVM, including labels of trace zero. -/
def diagonal (F : Resolution I A) : (I → ℝ) →ₐ[ℝ] A where
  toFun a := ∑ i,a i • F.proj i
  map_one' := by simp [F.total]
  map_zero' := by simp
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_mul' a b := by
    rw [sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum,sum_eq_single i]
    · simp only [Pi.mul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,F.idem]; rw [mul_comm]
    · intro j _ ne; rw [smul_mul_assoc,mul_smul_comm,F.orth i j ne.symm,smul_zero,smul_zero]
    · simp
  commutes' t := by simp only [Algebra.algebraMap_eq_smul_one,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,←smul_sum,F.total]
lemma diagonal_const (F : Resolution I A) (c : ℝ) : diagonal F (fun _=>c)=c • 1 := by change (∑ i,c • F.proj i)=_; rw [←smul_sum,F.total]
lemma diagonal_bit (F : Resolution I A) (f : I → ℝ) (bit : ∀ i,f i=0 ∨ f i=1) : IsStarProjection (diagonal F f) := by
  refine ⟨?_,isSelfAdjoint_sum _ (fun i _=>(IsSelfAdjoint.all (f i)).smul (F.selfAdjoint i))⟩
  change diagonal F f*diagonal F f=diagonal F f; rw [←map_mul]; congr 1; funext i; rcases bit i with e|e <;> simp [e]
lemma diagonal_spectrum (F : Resolution I A) (f : I → ℝ) : spectrum ℝ (diagonal F f)⊆Set.range f := by
  intro x hx; have s := AlgHom.spectrum_apply_subset (diagonal F) f hx
  rw [Pi.spectrum_eq] at s; obtain ⟨i,hi⟩ := Set.mem_iUnion.mp s; exact ⟨i,by by_contra e; exact hi (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm e)))⟩

/-- Decomposition of a backward level at an arbitrary cut separating the
right and reversed left words. At the cut itself this is a scalar. -/
lemma seam {I J : Type*} (R : J → Finset ℕ) (L : I → Finset ℕ) (p mask : Finset ℕ) {z y : ℝ} (c : ℕ) (right : ∀ j,R j⊆range c) (left : ∀ i,∀ k∈L i,c≤k)
    (const : ∀ a b,packet (R a) (z^8)=packet (R b) (z^8)) (i i' : I) (j j' : J) :
    backwards (pack (eightRows (R j) (L i) p mask)) z y (8*c)=backwards (pack (eightRows (R j') (L i') p mask)) z y (8*c) := by
  unfold backwards; rw [round_packet,round_packet]; congr 2; apply sum_congr rfl; intro a _; apply congrArg (_*·)
  by_cases h : a=7
  · subst a; change packet (R j∩range c) _=packet (R j'∩range c) _; rw [inter_eq_left.mpr (right _),inter_eq_left.mpr (right _),const]
  by_cases v : a=6
  · subst a; have empty (i) : L i∩range c=∅ := by apply eq_empty_iff_forall_notMem.mpr; intro k hk; obtain ⟨m,n⟩ := mem_inter.mp hk; exact (Nat.not_lt_of_ge (left i k m)) (mem_range.mp n)
    change packet (L i∩range c) _=packet (L i'∩range c) _; rw [empty,empty]
  simp only [eightRows,if_neg h,if_neg v]

/-- Y is the unnormalized scalar level, b the digit on the step n+1 → n. -/
structure Gluing (I J : Type*) (γ M : ℝ) where
  Y : I → J → ℕ → ℝ
  b : I → J → ℕ → ℝ
  c : ℕ
  zeroOne : ∀ i j n,b i j n=0 ∨ b i j n=1
  step : ∀ i j n,Y i j n=γ*Y i j (n+1)-b i j n
  boundary : ∀ i j i' j',Y i j c=Y i' j' c

namespace Gluing
variable {γ M : ℝ} (g : Gluing I J γ M) (F : Resolution I A) (E : Resolution J A) (i₀ : I) (j₀ : J)
def X (n : ℕ) := if n≤g.c then diagonal E (fun j=>M⁻¹*g.Y i₀ j n) else diagonal F (fun i=>M⁻¹*g.Y i j₀ n)
def B (n : ℕ) := if n<g.c then diagonal E (fun j=>g.b i₀ j n) else diagonal F (fun i=>g.b i j₀ n)
lemma after {n : ℕ} (high : g.c≤n) : g.X F E i₀ j₀ n=diagonal F (fun i=>M⁻¹*g.Y i j₀ n) := by
  rcases high.eq_or_lt with rfl|lt
  · change (if g.c≤g.c then _ else _)=_; rw [if_pos le_rfl]
    have e : (fun j=>M⁻¹*g.Y i₀ j g.c)=fun _=>M⁻¹*g.Y i₀ j₀ g.c := funext (fun j=>congrArg _ (g.boundary i₀ j i₀ j₀))
    have f : (fun i=>M⁻¹*g.Y i j₀ g.c)=fun _=>M⁻¹*g.Y i₀ j₀ g.c := funext (fun i=>congrArg _ (g.boundary i j₀ i₀ j₀))
    rw [e,f,diagonal_const,diagonal_const]
  · rw [X,if_neg (Nat.not_le_of_gt lt)]

lemma step_field (n : ℕ) : g.X F E i₀ j₀ n=γ • g.X F E i₀ j₀ (n+1)-M⁻¹ • g.B F E i₀ j₀ n := by
  have equation {T : Type} [Fintype T] (H : Resolution T A) (a b c : T → ℝ) (eq : ∀ j,a j=γ*b j-c j) :
      diagonal H (fun j=>M⁻¹*a j)=γ • diagonal H (fun j=>M⁻¹*b j)-M⁻¹ • diagonal H c := by
    rw [←map_smul,←map_smul,←map_sub]; congr 1; funext j; change M⁻¹*a j=γ*(M⁻¹*b j)-M⁻¹*c j; rw [eq]; ring
  by_cases le : n<g.c
  · rw [X,X,B,if_pos (Nat.le_of_lt le),if_pos le,if_pos (show n+1≤g.c from le)]; exact equation E _ _ _ (fun j=>g.step i₀ j n)
  · rw [g.after F E i₀ j₀ (Nat.le_of_not_lt le),g.after F E i₀ j₀ (by omega : g.c≤n+1),B,if_neg le]; exact equation F _ _ _ (fun i=>g.step i j₀ n)
lemma compatible (n : ℕ) : Commute (g.X F E i₀ j₀ (n+1)) (g.B F E i₀ j₀ n) := by
  by_cases lt : n<g.c
  · rw [X,B,if_pos (show n+1≤g.c from lt),if_pos lt]; exact (Commute.all _ _).map (diagonal E)
  · rw [g.after F E i₀ j₀ (by omega : g.c≤n+1),B,if_neg lt]; exact (Commute.all _ _).map (diagonal F)
lemma projections (n : ℕ) : IsStarProjection (g.B F E i₀ j₀ n) := by rw [B]; split_ifs; exact diagonal_bit _ _ (fun j=>g.zeroOne i₀ j n); exact diagonal_bit _ _ (fun i=>g.zeroOne i j₀ n)
lemma constant {n : ℕ} {x : ℝ} (h : ∀ i j,g.Y i j n=x) : g.X F E i₀ j₀ n=(M⁻¹*x) • (1:A) := by rw [Gluing.X]; split_ifs <;> simp only [h,diagonal_const]
lemma spec {n : ℕ} {d : ℝ} (bound : ∀ i j,d≤M⁻¹*g.Y i j n ∧ M⁻¹*g.Y i j n≤1) : (spectrum ℝ (g.X F E i₀ j₀ n)).Finite ∧ ∀ s∈spectrum ℝ (g.X F E i₀ j₀ n),d≤s ∧ s≤1 := by
  have read {T : Type} [Fintype T] (H : Resolution T A) (a : T → ℝ) (ok : ∀ i,d≤a i ∧ a i≤1) : (spectrum ℝ (diagonal H a)).Finite ∧ ∀ s∈spectrum ℝ (diagonal H a),d≤s ∧ s≤1 :=
    ⟨(Set.finite_range a).subset (diagonal_spectrum H a),fun _ mem=>by obtain ⟨i,rfl⟩ := diagonal_spectrum H a mem; exact ok i⟩
  rw [Gluing.X]; split_ifs; exact read _ _ (fun j=>bound i₀ j); exact read _ _ (fun i=>bound i j₀)
lemma nonneg [PartialOrder A] [StarOrderedRing A] {n : ℕ} (pos : ∀ i j,0≤M⁻¹*g.Y i j n) : 0≤g.X F E i₀ j₀ n := by
  have pos' {T : Type} [Fintype T] (H : Resolution T A) (a : T → ℝ) (ok : ∀ i,0≤a i) : 0≤diagonal H a := sum_nonneg (fun i _=>smul_nonneg (ok i) (H.isProj i).nonneg)
  rw [Gluing.X]; split_ifs; exact pos' _ _ (fun j=>pos i₀ j); exact pos' _ _ (fun i=>pos i j₀)
end Gluing
end SynchronousBinary.Six.Word
