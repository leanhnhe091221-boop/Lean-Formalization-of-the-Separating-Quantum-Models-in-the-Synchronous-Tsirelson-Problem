import SynchronousBinary.Six.Clocks.SixRotationCost

/-! Uniform completion of squares for the rotated two-partition score. The
parameters are fixed throughout this bound, but the scalar Gram data may come
from a different matrix algebra at every scale. -/
noncomputable section
namespace SynchronousBinary.Six.Rotation
variable {I : Type*} [Fintype I]

def total (a : Moments I) := ∑ i, ∑ j, a i j
private lemma total_swap (a : Moments I) : total (fun i j => a j i) = total a := Finset.sum_comm

/-- Scalar Gram data for off-diagonal rows. `A` is the squared norm of the
rescaled overlap, `L` its pairing with the tester, `C` the tester-block norm. -/
structure Gram (I : Type*) where
  A : Moments I
  L : Moments I
  C : Moments I
  aPos : ∀ i j, 0 ≤ A i j
  aDiag : ∀ i, A i i = 0
  cPos : ∀ i j, 0 ≤ C i j
  cLe : ∀ i j, C i j ≤ 1
  square : ∀ i j u, 0 ≤ A i j - 2*u*L i j + u^2*C i j

def raw (c g : Moments I) (G : Gram I) := total fun i j => -c i j*G.A i j + 2*g i j*G.L i j

/-- Coercivity for any competitor beating the stated lower bound. -/
theorem bounded_overlaps (c g : Moments I) (diag : ∀ i,c i i=0) (dg : ∀ i,g i i=0)
    (pos : ∀ i j, i ≠ j → 0 < c i j) (H B : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ G : Gram I, B ≤ raw c g G + H → ∀ i j, G.A i j ≤ L := by
  classical
  have nc (i j) : 0 ≤ c i j := by rcases eq_or_ne i j with rfl|ne; simp [diag]; exact (pos _ _ ne).le
  let err (i j : I) := 2*(g i j)^2/c i j
  let S := max 0 (2*(total err+H-B))
  have s0 : 0 ≤ S := le_max_left ..
  refine ⟨S*total (fun i j => (c i j)⁻¹), mul_nonneg s0 (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => inv_nonneg.mpr (nc i j)), ?_⟩
  intro G lower i j
  have bnd (p q) : -c p q*G.A p q + 2*g p q*G.L p q ≤ -(c p q*G.A p q)/2 + err p q := by
    by_cases e : p=q
    · subst q; simp [dg,diag,err]
    · have hc := pos _ _ e
      have sq := G.square p q (2*g p q/c p q)
      have H₁ : (2*g p q/c p q)^2*G.C p q ≤ (2*g p q/c p q)^2 :=
        by simpa using mul_le_mul_of_nonneg_left (G.cLe p q) (sq_nonneg (2*g p q/c p q))
      have hstep := mul_nonneg (show 0 ≤ G.A p q-2*(2*g p q/c p q)*G.L p q+(2*g p q/c p q)^2 by linarith) (le_of_lt hc)
      dsimp [err]; field_simp [hc.ne'] at hstep ⊢; nlinarith only [hstep]
  let V (p q) := c p q*G.A p q
  have v0 (p q) : 0 ≤ V p q := mul_nonneg (nc _ _) (G.aPos _ _)
  have hs : raw c g G ≤ -(total V)/2+total err := by
    calc _ ≤ ∑ p,∑ q,(-(V p q)/2+err p q) := Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => bnd p q
         _ = _ := by simp [total,Finset.sum_add_distrib,← Finset.sum_div]
  have one {p q} : V p q ≤ total V := (Finset.single_le_sum (fun k _ => v0 p k) (Finset.mem_univ q)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => v0 k l)) (Finset.mem_univ p))
  have vs : V i j ≤ S := one.trans (le_trans (by linarith only [lower,hs]) (le_max_right ..))
  by_cases eq : i=j
  · subst j; rw [G.aDiag]; exact mul_nonneg s0 (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => inv_nonneg.mpr (nc k l))
  · have hc := pos _ _ eq
    have invle : (c i j)⁻¹ ≤ total (fun p q => (c p q)⁻¹) :=
      (Finset.single_le_sum (fun k _ => inv_nonneg.mpr (nc i k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => inv_nonneg.mpr (nc k l))) (Finset.mem_univ i))
    have e : G.A i j ≤ S / c i j := (le_div_iff₀ hc).mpr (by simpa only [mul_comm (G.A i j)] using vs)
    exact e.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left invle s0)

lemma total_pair {a b : Moments I} (h : ∀ i j, a i j+a j i = b i j+b j i) : total a = total b := by
  have he : total (fun i j => a i j+a j i) = total (fun i j => b i j+b j i) := congrArg total (funext fun i => funext (h i))
  have ex (w : Moments I) : total (fun i j => w i j+w j i) = total w+total w := by
    simp only [total, Finset.sum_add_distrib]; rw [Finset.sum_comm (f := fun (j i : I) => w i j)]
  rw [ex,ex] at he; linarith

/-- Reduction of the asymmetric costs to their symmetrization, with errors
expressed by the antisymmetry and tester-block defects. -/
theorem completed_upper (c q g : Moments I) (sym : ∀ i j, c i j+c j i = 2*q i j)
    (qs : ∀ i j, q j i=q i j) (ga : ∀ i j, g j i = -g i j)
    (dg : ∀ i,g i i=0) (diag : ∀ i,c i i=0) (pos : ∀ i j, i≠j → 0<c i j)
    (hq : ∀ i j,i≠j → q i j≠0) (G : Gram I) (N : Moments I) (ns : ∀ i j,N j i=N i j)
    (a b : ℝ) (errA : ∀ i j, i≠j → |G.L i j+G.L j i| ≤ a) (_a0 : 0 ≤ a)
    (errB : ∀ i j, |G.C i j-N i j| ≤ b) :
    raw c g G ≤ total (fun i j => g i j^2/q i j*N i j) +
      a*total (fun i j => |g i j*(1-c i j/q i j)|) + b*total (fun i j => c i j*(g i j/q i j)^2) := by
  let D (i j) := g i j*(1-c i j/q i j)
  let K (i j) := c i j*(g i j/q i j)^2
  have ds (i j) : D j i = D i j := by
    by_cases eq : i=j
    · subst j; rfl
    · dsimp [D]; rw [ga i j, qs i j]; field_simp [hq _ _ eq]; nlinarith only [sym i j, congrArg (· * g i j) (sym i j)]
  have nc (i j) : 0 ≤ c i j := by rcases eq_or_ne i j with rfl|ne; simp [diag]; exact (pos _ _ ne).le
  have kn (i j) : 0 ≤ K i j := mul_nonneg (nc _ _) (sq_nonneg _)
  have antis : total (fun i j => 2*D i j*G.L i j) = total (fun i j => D i j*(G.L i j+G.L j i)) := by
    apply total_pair; intro i j; rw [ds i j]; ring
  have average : total (fun i j => K i j*N i j) = total (fun i j => g i j^2/q i j*N i j) := by
    apply total_pair; intro i j
    by_cases eq : i=j
    · subst j; simp [K,dg]
    · dsimp [K]; rw [ns i j,qs i j,ga i j,neg_sq,neg_div,neg_sq]
      rw [← add_mul, ← add_mul, ← add_mul, sym]
      field_simp [hq i j eq]; ring
  have upper (i j) : -c i j*G.A i j+2*g i j*G.L i j ≤
      K i j*N i j + b*K i j + 2*D i j*G.L i j := by
    have hsq := mul_nonneg (nc i j) (G.square i j (g i j/q i j))
    have herr := mul_le_mul_of_nonneg_left ((abs_le.mp (errB i j)).2) (kn i j)
    dsimp only [K,D] at herr ⊢
    simp only [div_eq_mul_inv] at hsq herr ⊢
    linarith only [hsq,herr]
  have comb := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => upper i j
  have sums : raw c g G ≤ total (fun i j => K i j*N i j)+ b*total K+total (fun i j => 2*D i j*G.L i j) := by
    simpa only [raw,total,Finset.sum_add_distrib,Finset.mul_sum] using comb
  have errors : total (fun i j => D i j*(G.L i j+G.L j i)) ≤ a*total (fun i j => |D i j|) := by
    simp only [total, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
    by_cases e : i=j
    · subst j; simp [D,dg]
    · exact (le_abs_self _).trans (by rw [abs_mul,mul_comm a]; gcongr; exact errA _ _ e)
  rw [average,antis] at sums
  linarith only [sums,errors]

end SynchronousBinary.Six.Rotation
