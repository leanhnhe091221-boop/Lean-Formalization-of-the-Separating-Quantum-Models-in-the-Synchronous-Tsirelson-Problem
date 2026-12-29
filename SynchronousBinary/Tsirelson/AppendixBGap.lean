import SynchronousBinary.Tsirelson.AppendixBBoundary
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The inertia difference one is used on a two-plane. This argument avoids
a compact-resolvent theorem. It also rules out an eigenvalue at an endpoint. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB.Lattice
open Band Inertia
set_option maxHeartbeats 1200000

structure Index (a : ℤ) : Prop where
  bound : |center a| ≤ 5
  count : ∃ k, Certified a (-1) k ∧ Certified a 1 (k+1)

abbrev Core := Fin 96 → ℝ
def pad (z : Core) (i : ℤ) := if h : -48 ≤ i ∧ i < 48 then
    z ⟨(i+48).toNat,by omega⟩ else 0

theorem pad_middle (z : Core) : middle (pad z) := by
  intro i hi
  simp [pad,show ¬ (-48 ≤ i ∧ i < 48) by omega]

theorem pad_zero {z : Core} (hz : pad z = 0) : z = 0 := by
  ext i
  have hi := congrFun hz ((i.val:ℤ) - 48)
  simpa [pad,show -48 ≤ (i.val:ℤ) - 48 ∧ (i.val:ℤ) - 48 < 48 by omega] using hi

def cut (x : Vec) (i : ℤ) := if -48 ≤ i ∧ i < 48 then x i else 0
def tail (σ : ℤ) (x : Vec) (i : ℤ) :=
  if (i < -48 ∨ 48 ≤ i) ∧ 0 ≤ (σ:ℝ) * zeta i then x i else 0

theorem tail_outer (σ : ℤ) (x : Vec) : outer σ (tail σ x) := by
  intro i hi
  by_contra he
  exact hi (by simp [tail,he])

theorem tail_domain {x : Vec} (hx : Domain x) (σ : ℤ) : Domain (tail σ x) := by
  apply hx.less
  intro i
  unfold tail
  split <;> simp

theorem split_tails (x : Vec) : cut x + tail 1 x + tail (-1) x = x := by
  ext i
  by_cases h : i < -48 ∨ 48 ≤ i
  · have hn := zeta_bound h
    simp only [Pi.add_apply,cut,tail,h,show ¬ (-48 ≤ i ∧ i < 48) by omega,
      if_false,true_and,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,neg_nonneg]
    rcases le_abs.mp hn with he|he
    · simp [show ¬ zeta i ≤ 0 by linarith, show 0 ≤ zeta i by linarith]
    · simp [show ¬ 0 ≤ zeta i by linarith, show zeta i ≤ 0 by linarith]
  · simp [cut,tail,h,show -48 ≤ i ∧ i < 48 by omega]

abbrev Unknown := ℝ × ℝ × Core

def posCore : Unknown →ₗ[ℝ] Vec where
  toFun w := pad w.2.2
  map_add' w v := by ext i; simp only [pad,Prod.snd_add,Pi.add_apply]; split <;> simp
  map_smul' c w := by ext i; simp only [pad,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply]
                      split <;> simp

def negCore (x y : Vec) : Unknown →ₗ[ℝ] Vec where
  toFun w := cut (w.1 • x + w.2.1 • y) - pad w.2.2
  map_add' w v := by
    ext i
    simp only [cut,pad,Prod.fst_add,Prod.snd_add,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    split <;> ring
  map_smul' c w := by
    ext i
    simp only [cut,pad,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      RingHom.id_apply,smul_eq_mul]
    split <;> ring

theorem Index.solve {a : ℤ} (ha : Index a) (x y : Vec) :
    ∃ (r t : ℝ) (z : Core), (r,t,z) ≠ (0 : Unknown) ∧
      constraints a 1 (pad z) = 0 ∧
      constraints a (-1) (cut (r • x + t • y) - pad z) = 0 := by
  let F := ((constraints a 1).comp posCore).prod ((constraints a (-1)).comp (negCore x y))
  have h : F.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    obtain ⟨k,hk,hk'⟩ := ha.count
    simp only [Unknown,Core,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,
      Fintype.card_fin,Fintype.card_coe,hk'.right_card]
    have he := hk.left_card
    omega
  obtain ⟨⟨r,t,z⟩,he,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [LinearMap.mem_ker] at he
  exact ⟨r,t,z,hne,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem strict_pair {s : ℝ} {p n : Vec} (hp : Domain p) (hn : Domain n)
    (h1 : p ≠ 0 → len p / 20 < q s p)
    (h2 : n ≠ 0 → len n / 20 < -q s n)
    (hne : p ≠ 0 ∨ n ≠ 0) :
    len (p+n)/400 < len (act s (p+n)) := by
  have he : (len p + len n)/20 < q s p - q s n := by
    by_cases h : p = 0
    · have h' := h2 (hne.resolve_left (not_not.mpr h))
      simpa [h,len,q,dot] using h'
    by_cases h' : n = 0
    · simpa [h',len,q,dot] using h1 h
    linarith only [h1 h,h2 h']
  have hb := len_nonneg ((1/20:ℝ) • (p-n) - act s (p+n))
  rw [len_sub ((hp.1.sub hn.1).sm _) ((hp.add hn).act_sq s),
    dot_sm,q_sub_add hp hn,len_sm,len_sub hp.1 hn.1] at hb
  rw [len_add hp.1 hn.1]
  linarith only [he,hb]

theorem Index.plane {a : ℤ} (ha : Index a) {x y : Vec}
    (hx : Domain x) (hy : Domain y) (hpos : 0 < len x) (hpos' : 0 < len y)
    (hort : dot x y = 0) :
    ∃ r t : ℝ, len (r • x + t • y) / 400 <
      len (act (center a) (r • x + t • y)) := by
  obtain ⟨r,t,z,hne,hz,hz'⟩ := ha.solve x y
  obtain ⟨_,hl,hr⟩ := ha.count
  let v := r • x + t • y
  let p := pad z + tail 1 v
  let n := (cut v - pad z) + tail (-1) v
  have hv : Domain v := (hx.sm r).add (hy.sm t)
  have hm : middle (cut v - pad z) := by
    intro i hi
    simp [cut,(pad_middle z) i hi,show ¬ (-48 ≤ i ∧ i < 48) by omega]
  have he : v = p+n := by
    unfold p n
    calc
      v = cut v + tail 1 v + tail (-1) v := (split_tails _).symm
      _ = _ := by abel
  refine ⟨r,t,?_⟩
  change len v / 400 < len (act _ v)
  rw [he]
  refine strict_pair ((pad_middle z).domain.add (tail_domain hv 1))
    (hm.domain.add (tail_domain hv (-1))) ?_ ?_ ?_
  · intro hp
    simpa using endpoint_strict hr (.inl rfl) ha.bound (pad_middle z) hz
      (tail_domain hv 1) (tail_outer _ _) hp
  · intro hn
    simpa using endpoint_strict hl (.inr rfl) ha.bound hm hz'
      (tail_domain hv (-1)) (tail_outer _ _) hn
  · change p ≠ 0 ∨ n ≠ 0
    by_contra! h
    have hv0 : v = 0 := by rw [he,h.1,h.2,zero_add]
    have hr0 : r = 0 := by
      have hh : dot v x = 0 := by simp [hv0,dot]
      unfold v at hh
      rw [dot_add (hx.1.sm _) (hy.1.sm _) hx.1,dot_sm,dot_self,dot_sm,
        dot_comm y x,hort,mul_zero,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right hpos.ne'
    have ht0 : t = 0 := by
      have hh : dot v y = 0 := by simp [hv0,dot]
      unfold v at hh
      rw [dot_add (hx.1.sm _) (hy.1.sm _) hy.1,dot_sm,dot_sm,dot_self,hort,
        mul_zero,zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_right hpos'.ne'
    have hz0 : z = 0 := by
      apply pad_zero
      have ht : tail 1 v = 0 := by ext i; simp [tail,hv0]
      simpa [p,ht] using h.1
    exact hne (by rw [hr0,ht0,hz0];rfl)

/-- On the orthogonal complement of an eigenline in the closed interval,
the shifted operator is strictly bounded below by 1/20. -/
theorem Index.gap {a : ℤ} (ha : Index a) {x y : Vec} {ω : ℝ}
    (hx : Domain x) (hy : Domain y) (hpos : 0 < len x)
    (he : ∀ i, infinite x i = ω * x i) (hw : |ω-center a| ≤ 1/20)
    (hort : dot x y = 0) (hne : y ≠ 0) :
    len y / 400 < len (act (center a) y) := by
  obtain ⟨r,t,h⟩ := ha.plane hx hy hpos (hy.1.len_pos hne) hort
  have h0 : dot x (act (center a) y) = 0 := by
    rw [symmetric hx hy,act_eigen he,dot_smr,dot_comm y x,hort,mul_zero]
  rw [act_add,act_sm,act_sm,act_eigen he,len_add (hx.1.sm _) (hy.1.sm _),
    len_add ((hx.1.sm _).sm _) ((hy.act_sq _).sm _)] at h
  simp only [dot_sm,dot_smr,len_sm,h0,hort] at h
  have hw' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr
      (hw.trans (le_abs_self _))) hpos.le) (sq_nonneg r)
  by_contra! h'
  have ht := mul_le_mul_of_nonneg_left h' (sq_nonneg t)
  linarith only [h,hw',ht]

end SynchronousBinary.Tsirelson.AppendixB.Lattice
