import SynchronousBinary.Six.Analysis.SixLabelPVM

/-! Discharge the graph decoder and the two checkpoint hypotheses for the
actual pair of reversed/direct clock families. The competitor is only given
as its root transition chain. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Flow Front
open scoped Classical

structure Atlas {m N : ℕ} (W : AlgebraicWord m N) (S T : Finset ℕ) where
  J : ℕ
  P : ℕ
  c : ℕ
  axis : ℕ
  u : ℕ
  H : ℕ
  roundIndex : ℕ
  holes : Finset ℕ
  hm : 2≤m
  bigD : (32*m^120)^2≤W.n
  leftLayout : Layout W.s S (m^120) J (2*W.n)
  rightLayout : Layout W.s T (m^120) P (2*W.n)
  sizeL : 2*S.card+2≤m
  sizeR : 2*T.card+2≤m
  rightBound : 2*W.n+P<c
  leftBound : 2*W.n+J+c≤axis
  clear : axis<u
  pulsePos : 0<H
  pulseShort : H≤W.n
  period : u+H≤W.rounds roundIndex
  omitSpan : ∃ t : ℕ,∀ v∈holes,t ≤ v ∧ v ≤ t+W.n
  omitEarly : holes⊆range u

namespace Atlas
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T)
abbrev D (_ : Atlas W S T) := 2*W.n
abbrev k := W.rounds A.roundIndex
abbrev K := 8*A.k
abbrev R (j : T) := allowed W.s T (m^120) A.P A.D j.val
abbrev L (i : S) := backwardsWord A.axis (allowed W.s S (m^120) A.J A.D i.val)
abbrev pulse := slide (range A.H) A.u
abbrev mask := range A.k\A.holes
abbrev sched (i : S) (j : T) := eightRows (A.R j) (A.L i) A.pulse A.mask
abbrev word (i : S) (j : T) := pack (A.sched i j)
abbrev start (i : S) (j : T) := W.start A.k (A.sched i j)

lemma shape : (∀ j,A.R j⊆range A.c) ∧ (∀ i,∀ v∈A.L i,A.c≤v ∧ v<A.u) := by
  have big := A.rightBound; have long := A.leftBound; have room := A.clear
  refine ⟨fun j v mem=>mem_range.mpr ((A.rightLayout.word_cap j.property mem).trans_lt big),?_⟩
  intro i v mem; obtain ⟨n,hn,eq⟩ := mem_image.mp mem; have cap := A.leftLayout.word_cap i.property hn; change A.axis-n=v at eq; omega
lemma same : (∀ j j',packet (A.R j) W.α=packet (A.R j') W.α) ∧ (∀ i i',packet (A.L i) W.α=packet (A.L i') W.α) := by
  have big := A.leftBound
  have v (j : T) := (W.classify A.hm A.rightLayout A.sizeR (integral (A.R j))).mpr ⟨j.val,j.property,rfl⟩
  have u (i : S) := (W.classify A.hm A.leftLayout A.sizeL (integral (allowed W.s S (m^120) A.J A.D i.val))).mpr ⟨i.val,i.property,rfl⟩
  constructor
  · intro j j'; rw [←laurent_integral,←laurent_integral]; exact (v j).trans (v j').symm
  · intro i i'; have h (p : S) := reverse_integral A.axis (allowed W.s S (m^120) A.J A.D p.val) (fun t ht=>(A.leftLayout.word_cap p.property ht).trans (by omega))
    rw [←laurent_integral,←laurent_integral,h,h,W.reflection_eq]; exact (u i).trans (u i').symm
lemma contained (i : S) (j : T) : (∀ v,A.sched i j v⊆range A.k) ∧ A.word i j⊆range A.K := by
  have big : A.u+A.H≤A.k := A.period
  have sep := A.clear; have ends := A.leftBound
  have all (v : Fin 8) : A.sched i j v⊆range A.k := by
    by_cases t : v=7; · subst v; exact (A.shape.1 j).trans (range_mono (by omega))
    by_cases l : v=6; · subst v; exact fun n mem=>mem_range.mpr ((A.shape.2 i n mem).2.trans_le (by omega))
    by_cases z : v=0; · subst v; exact sdiff_subset
    simp only [sched,eightRows,if_neg t,if_neg l,if_neg z]; intro n mem; obtain ⟨a,ha,h⟩ := mem_slide.mp mem; have := mem_range.mp ha; rw [mem_range]; omega
  exact ⟨all,fun e he=>by obtain ⟨v,_,hv⟩ := mem_biUnion.mp he; obtain ⟨r,hr,h⟩ := mem_image.mp hv; have t := mem_range.mp (all v hr); change 8*r+v.val=e at h; change e∈range (8*A.k); rw [mem_range]; omega⟩
lemma closing (i₀ : S) (j₀ : T) (i : S) (j : T) : (W.gamma^A.K-1)*A.start i₀ j₀=packet (A.word i j) W.gamma := by
  have p : 0<A.k := mul_pos W.redOrder_pos (pow_pos (by decide) _)
  have same : packet (A.word i₀ j₀) W.gamma=packet (A.word i j) W.gamma := by
    apply W.lane_values.mpr; intro t; by_cases r : t=7; · subst t; exact A.same.1 ..
    by_cases l : t=6; · subst t; exact A.same.2 ..
    simp only [sched,eightRows,if_neg r,if_neg l]
  rw [←same]; change (W.gamma^(8*A.k)-1)*W.start A.k _=_; rw [pow_mul,W.gamma_spec.2.1,AlgebraicWord.start,mul_comm (W.α^A.k-1),div_mul_cancel₀ _ (sub_ne_zero.mpr (one_lt_pow₀ W.gt_one p.ne').ne')]

/-- Simultaneous recovery from a root corner. Any original PVM pair is allowed;
this theorem makes no hypothesis that the competing digit belongs to a fixed
abelian algebra. Each output PVM consists of genuine projections summing to
the actual root. -/
theorem extract {V : Type*} [CStarAlgebra V] (i₀ : S) (j₀ : T) {a : ℕ} {M : ℝ} (ak : a≤A.K) (low : 8*A.u≤a) (m1 : 1<M)
    (root : ∀ i j,backwards (A.word i j) W.gamma (A.start i₀ j₀) a=M)
    (cap : ∀ n≤A.K,backwards (A.word i₀ j₀) W.gamma (A.start i₀ j₀) n≤M) (C : Chain V A.K W.gamma M⁻¹) :
    RootLabels C i₀ j₀ a A.c (A.start i₀ j₀) A.sched := by
  let z := W.gamma; let y := A.start i₀ j₀
  have z1 := W.gamma_spec.1; have zp := zero_lt_one.trans z1; have mp := zero_lt_one.trans m1
  have big : A.D+A.J+A.c≤A.axis := A.leftBound
  have high := A.clear; have rr : A.D+A.P<A.c := A.rightBound
  have per : A.u+A.H≤A.k := A.period
  have len := A.pulsePos
  have de : 2*W.n=A.D := rfl
  have kp : 0<A.k := by omega
  have Kp : 0<A.K := by change 0<8*A.k; omega
  have close (i j) : backwards (A.word i j) z y A.K=y := backwards_end _ _ _ _ zp.ne' (A.contained i j).2 (A.closing i₀ j₀ i j)
  have yp : 0<y := by
    have mem : A.u∈A.sched i₀ j₀ 1 := mem_slide.mpr ⟨0,mem_range.mpr len,by omega⟩
    have mark := (packed_bit (A.sched i₀ j₀) 1 A.u).mpr mem
    exact div_pos (Finset.sum_pos' (fun _ _=>pow_nonneg zp.le _) ⟨_,mark,pow_pos zp _⟩) (sub_pos.mpr (one_lt_pow₀ W.gt_one kp.ne'))
  have safe := pulse_behind_cut (A.R j₀) (A.L i₀) A.mask A.u A.H A.k a (by omega) len per (fun v h=>mem_range.mpr ((mem_range.mp (A.shape.1 j₀ h)).trans_le (by omega)))
    (fun v h=>mem_range.mpr (A.shape.2 i₀ v h).2) (fun v h=>by obtain ⟨t,ht,e⟩ := mem_slide.mp h; have tH := mem_range.mp ht; apply mem_sdiff.mpr; exact ⟨mem_range.mpr (by omega),fun q=>by have := mem_range.mp (A.omitEarly q); omega⟩) z1 (W.near_one A.hm).2 yp _ rfl (close i₀ j₀) (fun i hi=>by rw [root i₀ j₀]; exact cap i hi) low ak
  have clearCut : 8*(A.u+A.H-1)+6≤a := safe
  have early (i : S) (j : T) (t : Fin 8) (nz : t≠0) (v : ℕ) (mem : v∈A.sched i j t) : 8*v+t.val<a := by
    by_cases r : t=7; · subst t; have := mem_range.mp (A.shape.1 j (show v∈A.R j from mem)); omega
    by_cases l : t=6; · subst t; have := (A.shape.2 i v (show v∈A.L i from mem)).2; omega
    have m : v∈A.pulse := by simpa only [sched,eightRows,if_neg r,if_neg l,if_neg nz] using mem
    obtain ⟨k,hk,e⟩ := mem_slide.mp m; have := mem_range.mp hk; have lane : t.val≤5 := by by_contra! h; exact (show t=6 ∨ t=7 by omega).elim l r
    omega
  have shorts (Z : Finset ℕ) (hs : Z∈({A.pulse,A.holes}:Finset (Finset ℕ))) : ∃ b : ℕ,∀ i∈Z,b ≤ i ∧ i ≤ b+W.n := by
    rw [mem_insert,mem_singleton] at hs; rcases hs with rfl|rfl; · refine ⟨A.u,?_⟩; intro i h; obtain ⟨t,ht,e⟩ := mem_slide.mp h; have := mem_range.mp ht; have := A.pulseShort; omega
    · exact A.omitSpan
  have decode := W.decoded_at_cut A.hm A.bigD A.leftLayout A.rightLayout A.sizeL A.sizeR i₀ j₀ A.axis A.k a (by omega) ak A.pulse A.holes shorts
    (A.omitEarly.trans (range_mono (by omega))) (fun t mem=>by have := mem_range.mp (A.omitEarly mem); omega)
  have paths (f : ℕ → ℝ) (leg : C.Legal f) : ∃ (i : S) (j : T),∀ n<A.K,
      f n=M⁻¹*backwards (A.word i j) z y (position A.K a n+1) ∧ Chain.readBit z M⁻¹ (f n) (f (n+1))=if position A.K a n∈A.word i j then 1 else 0 := by
    have value := (C.word_readout mp.ne' rfl zp.ne' Kp leg).2
    have rot := rotated_root_value ak (A.contained i₀ j₀).2 zp.ne' (A.closing i₀ j₀ i₀ j₀); rw [root] at rot
    obtain ⟨i,j,bits⟩ := decode (C.bits f) (C.bits_range f) early (value.trans rot.symm)
    exact ⟨i,j,walk_profile ak Kp zp.ne' mp.ne' C leg (A.contained i j).2 bits y (close i j) (root i j)⟩
  have leftCut : A.c≤A.axis-A.J := by omega
  have bnds (i : S) := A.leftLayout.labels i.val i.property
  apply root_labels ak z1 mp.ne' C A.R A.L A.pulse A.mask A.c A.D (A.axis-A.J) i₀ j₀ (by omega) leftCut (by have b : 800*m^120<A.D := A.leftLayout.large; omega) (by omega) A.shape.1 (fun i v h=>(A.shape.2 i v h).1)
    (fun j=>A.D+j.val) (fun i=>A.axis-i.val) (fun i j e=>Subtype.ext (Nat.add_left_cancel e)) (fun i j e=>Subtype.ext (by change A.axis-i.val=A.axis-j.val at e; have := bnds i; have := bnds j; omega))
    (fun j=>A.rightLayout.right_high j.property) (fun i=>A.leftLayout.left_high i.property _ (by omega)) (by simpa only [W.gamma_spec.2.1] using A.same.1) (by simpa only [W.gamma_spec.2.1] using A.same.2)
  exact paths
end Atlas
end SynchronousBinary.Six.Word
