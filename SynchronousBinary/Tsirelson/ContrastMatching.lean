import SynchronousBinary.Tsirelson.ContrastScore

/-! Alternating matchings in the velocity lift. We use exact order-two
jets of the square roots. Singletons have zero velocity and acceleration. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Contrast
open Matrix Response
open Rigid (Site leftFlip rightFlip)
set_option maxHeartbeats 1200000

variable {n d : ℕ}

theorem chainQ_diag (X : Mat (2*n+1)) (i : Site n) :
    chainQ X i i = if i.val % 2 = 0 then ∑ k ∈ Finset.Iic i, X k k
      else -(∑ k ∈ Finset.Iio i, X k k) := by
  simp only [chainQ,chainP,Matrix.sub_apply,diagonal_apply_eq,diag_apply,
    ← Finset.Iio_insert,Finset.sum_insert Finset.notMem_Iio_self]
  split_ifs <;> first | omega | abel

theorem chainP_flip (X : Mat (2*n+1)) (i : Site n) :
    chainP X (leftFlip i) (leftFlip i) = -chainP X i i := by
  simp only [chainP,diagonal_apply_eq]
  have hv : (leftFlip i).val = if i.val % 2 = 0 then i.val-1 else i.val+1 := rfl
  by_cases hi : i.val = 0
  · have h : i = 0 := Fin.ext hi
    subst i
    have hz : Finset.Iio (0 : Site n) = ∅ := by
      ext k
      simp only [Finset.mem_Iio,Fin.lt_def,Finset.notMem_empty,iff_false]
      omega
    simp [leftFlip,hz]
  by_cases he : i.val % 2 = 0
  · rw [if_pos he] at hv
    have hs : Finset.Iic (leftFlip i) = Finset.Iio i := by
      ext k
      simp only [Finset.mem_Iic,Finset.mem_Iio,Fin.le_def,Fin.lt_def]
      omega
    rw [if_pos (by omega),if_neg (by omega),hs,neg_neg]
  · rw [if_neg he] at hv
    have hs : Finset.Iio (leftFlip i) = Finset.Iic i := by
      ext k
      simp only [Finset.mem_Iic,Finset.mem_Iio,Fin.le_def,Fin.lt_def]
      omega
    rw [if_neg (by omega),if_pos (by omega),hs]

theorem chainQ_flip (X : Mat (2*n+1)) (hx : trace X = 0) (i : Site n) :
    chainQ X (rightFlip i) (rightFlip i) = -chainQ X i i := by
  rw [chainQ_diag,chainQ_diag]
  have hv : (rightFlip i).val = if i.val % 2 = 1 then i.val-1 else min (i.val+1) (2*n) := rfl
  by_cases hi : i.val = 2*n
  · have h : i = Fin.last (2*n) := Fin.ext hi
    have hf := (Rigid.rightFlip_fixed i).mpr h
    have he : Finset.Iic i = Finset.univ := by
      ext k
      simp only [Finset.mem_Iic,Finset.mem_univ,iff_true,Fin.le_def]
      omega
    rw [hf,if_pos (by omega),he,show (∑ k, X k k) = 0 from hx,neg_zero]
  by_cases he : i.val % 2 = 1
  · rw [if_pos he] at hv
    have hs : Finset.Iic (rightFlip i) = Finset.Iio i := by
      ext k
      simp only [Finset.mem_Iic,Finset.mem_Iio,Fin.le_def,Fin.lt_def]
      omega
    rw [if_pos (by omega),if_neg (by omega),hs,neg_neg]
  · rw [if_neg he] at hv
    have hs : Finset.Iio (rightFlip i) = Finset.Iic i := by
      ext k
      simp only [Finset.mem_Iic,Finset.mem_Iio,Fin.le_def,Fin.lt_def]
      omega
    rw [if_neg (by omega),if_pos (by omega),hs]

def edge (φ : Fin d → Fin d) (a : Fin d → ℝ) : Mat d :=
  Matrix.of fun i j => if φ i = j then a i else 0

theorem edge_transpose {φ : Fin d → Fin d} (hinv : Function.Involutive φ)
    {a : Fin d → ℝ} (ha : ∀ i, a (φ i) = a i) :
    (edge φ a)ᵀ = edge φ a := by
  ext i j
  simp only [transpose_apply,edge,of_apply]
  by_cases h : φ i = j
  · subst j
    simp [hinv i,ha i]
  · have h' : φ j ≠ i := by intro e; exact h (by rw [← e,hinv j])
    simp [h,h']

theorem edge_mul {φ : Fin d → Fin d} (hinv : Function.Involutive φ)
    (a b : Fin d → ℝ) (hb : ∀ i, b (φ i) = b i) :
    edge φ a * edge φ b = diagonal (fun i => a i * b i) := by
  ext i j
  rw [mul_apply,Finset.sum_eq_single (φ i)]
  · simp [edge,hinv i,hb i,diagonal_apply]
  · intro k _ h
    simp [edge,Ne.symm h]
  · simp

theorem edge_anti {φ : Fin d → Fin d} (x a : Fin d → ℝ)
    (hx : ∀ i, φ i ≠ i → x (φ i) = -x i) (ha : ∀ i, φ i = i → a i = 0) :
    anti (diagonal x) (edge φ a) = 0 := by
  ext i j
  simp only [anti,Matrix.add_apply,diagonal_mul,mul_diagonal,edge,of_apply,Matrix.zero_apply]
  by_cases h : φ i = j
  · subst j
    by_cases e : φ i = i
    · simp [ha i e]
    · simp [hx i e]
      ring
  · simp [h]

/-- The two unrotated root derivatives and the nonzero acceleration
component are supported on the same matching. -/
structure Motion (D T P L A : Mat d) : Prop where
  Ps : Pᵀ = P
  Ls : Lᵀ = L
  trL : trace L = 0
  trA : trace A = 0
  orth : anti D L = 0
  orth' : anti P T = 0
  tangent : anti D P + anti T L = 0
  acc : anti D A = 0
  cross : anti P L = 0
  accel : anti T A + (P*P + P*P) + (L*L + L*L) = 0

def acceleration (T P L : Mat d) :=
  Matrix.of fun i j => -(P i i ^ 2 + L i j ^ 2) / T i j

theorem motion {φ : Fin d → Fin d} (hinv : Function.Involutive φ)
    (x t p : Fin d → ℝ) (hx : ∀ i, φ i ≠ i → x (φ i) = -x i)
    (ht : ∀ i, t (φ i) = t i) (hz : ∀ i, t i = 0 ↔ φ i = i)
    (hp : ∀ i, p (φ i) = - p i)
    (L : Mat d) (hl : ∀ i j, L i j = -(x i * p i) / edge φ t i j) :
    Motion (diagonal x) (edge φ t) (diagonal p) L (acceleration (edge φ t) (diagonal p) L) := by
  let l := fun i => -(x i * p i) / t i
  let a := fun i => -(p i ^ 2 + l i ^ 2) / t i
  have hle : L = edge φ l := by
    ext i j
    rw [hl]
    by_cases h : φ i = j <;> simp [edge,h,l]
  have hae : acceleration (edge φ t) (diagonal p) L = edge φ a := by
    ext i j
    rw [hle]
    by_cases h : φ i = j <;> simp [acceleration,edge,h,a]
  have hlz : ∀ i, φ i = i → l i = 0 := by
    intro i h
    simp [l,(hz i).mpr h]
  have haz : ∀ i, φ i = i → a i = 0 := by
    intro i h
    simp [a,(hz i).mpr h]
  have hli : ∀ i, l (φ i) = l i := by
    intro i
    by_cases h : φ i = i
    · rw [h]
    · simp [l,hx i h,hp i,ht i]
  have hai : ∀ i, a (φ i) = a i := by
    intro i
    simp [a,hp i,hli i,ht i]
  have tr0 (u : Fin d → ℝ) (h : ∀ i, φ i = i → u i = 0) : trace (edge φ u) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (if φ i = i then u i else 0) = 0
    split
    · exact h i ‹_›
    · rfl
  rw [hae,hle]
  refine ⟨by simp,edge_transpose hinv hli,tr0 _ hlz,tr0 _ haz,
    edge_anti _ _ hx hlz,edge_anti _ _ (fun i _ => hp i) (fun i => (hz i).mpr),?_,
    edge_anti _ _ hx haz,edge_anti _ _ (fun i _ => hp i) hlz,?_⟩
  · unfold anti
    rw [edge_mul hinv t l hli,edge_mul hinv l t ht,diagonal_mul_diagonal,diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.add_apply,diagonal_apply_eq,Matrix.zero_apply]
      by_cases e : t i = 0
      · have hp0 := hp i
        rw [(hz i).mp e] at hp0
        rw [show p i = 0 by linarith,e]
        ring
      · unfold l
        field_simp
        ring
    · simp [diagonal_apply_ne _ h]
  · unfold anti
    rw [edge_mul hinv t a hai,edge_mul hinv a t ht,edge_mul hinv l l hli,diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.add_apply,diagonal_apply_eq,Matrix.zero_apply]
      by_cases e : t i = 0
      · have hp0 := hp i
        rw [(hz i).mp e] at hp0
        rw [show p i = 0 by linarith,e,hlz i ((hz i).mp e)]
        ring
      · unfold a
        field_simp
        ring
    · simp [diagonal_apply_ne _ h]

theorem left_motion (X : Mat (2*n+1)) :
    let L := rootT (DPhys n) (TPhys n) X
    Motion (DPhys n) (TPhys n) (chainP X) L (acceleration (TPhys n) (chainP X) L) := by
  let t := fun i => TPhys n i (leftFlip i)
  have he : TPhys n = edge leftFlip t := by
    ext i j
    simp [edge,t,TPhys_apply]
  have hp : chainP X = diagonal (fun i => chainP X i i) := by
    simp [chainP]
  have hh := motion Rigid.leftFlip_inv xPhys t (fun i => chainP X i i)
    (fun i hi => Rigid.coord_left _ _ i (mt (Rigid.leftFlip_fixed i).mpr hi))
    (by
      intro i
      unfold t
      rw [Rigid.leftFlip_inv i]
      exact congrFun (congrFun (TPhys_symm n) i) (leftFlip i))
    (by
      intro i
      constructor
      · intro h
        by_contra hn
        exact (TPhys_pos (mt (Rigid.leftFlip_fixed i).mpr hn)).ne' h
      · intro h
        unfold t
        rw [h,TPhys_diag])
    (chainP_flip X) (rootT (DPhys n) (TPhys n) X)
    (by intro i j; rw [← he]; simp [rootT,DPhys])
  rw [← he,← hp] at hh
  exact hh

theorem right_motion (X : Mat (2*n+1)) (hx : trace X = 0) :
    let N := rootR (bPhys n) (DPhys n) (RPhys n) X
    Motion (BPhys n) (RPhys n) (chainQ X) N (acceleration (RPhys n) (chainQ X) N) := by
  let t := fun i => RPhys n i (rightFlip i)
  have he : RPhys n = edge rightFlip t := by
    ext i j
    simp [edge,t,RPhys_apply]
  have hp : chainQ X = diagonal (fun i => chainQ X i i) := by
    ext i j
    by_cases h : i = j <;> simp [chainQ,chainP,h]
  have hh := motion Rigid.rightFlip_inv (fun i => bPhys n - xPhys i) t (fun i => chainQ X i i)
    (fun i hi => Rigid.coord_right _ _ i (mt (Rigid.rightFlip_fixed i).mpr hi))
    (by
      intro i
      unfold t
      rw [Rigid.rightFlip_inv i]
      exact congrFun (congrFun (RPhys_symm n) i) (rightFlip i))
    (by
      intro i
      constructor
      · intro h
        by_contra hn
        exact (RPhys_pos (mt (Rigid.rightFlip_fixed i).mpr hn)).ne' h
      · intro h
        unfold t
        rw [h,RPhys_diag])
    (chainQ_flip X hx) (rootR (bPhys n) (DPhys n) (RPhys n) X)
    (by intro i j; rw [← he]; simp [rootR,DPhys])
  rw [← he,← hp,← BPhys_eq] at hh
  exact hh

end SynchronousBinary.Tsirelson.Band.Contrast
