import SynchronousBinary.Eight.Kernels.KernelInertiaDefinitions
import SynchronousBinary.Eight.Kernels.PeriodicKernelLimit

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open Filter
open scoped Topology

def weighted (l : ℕ) : AtomicFunctional := Real.sqrt (level l) • lambda l

def blockVector (s : ℝ) (N L r : ℕ) : AtomicFunctional :=
  weighted (N+L*r)+s • weighted (N+(L*r+8))

def blockLimit (s : ℝ) (L r t : ℕ) : ℝ := s *
  (dyadicKernelLimit (Nat.dist (L*r) (L*t))+
    s*dyadicKernelLimit (Nat.dist (L*r) (L*t+8))+
    s*dyadicKernelLimit (Nat.dist (L*r+8) (L*t))+
    s*s*dyadicKernelLimit (Nat.dist (L*r+8) (L*t+8)))

theorem weighted_pairing (l h : ℕ) :
    kernelForm (weighted l) (weighted h)=Real.sqrt (level l*level h)*pairing l h := by
  rw [weighted, weighted, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  change Real.sqrt (level l)*(Real.sqrt (level h)*pairing l h)=_
  rw [Real.sqrt_mul (by unfold level u; positivity)]
  ring

theorem block_pairing (s : ℝ) (N L r t : ℕ) :
    kernelForm (blockVector s N L r) (blockVector s N L t)=
      kernelForm (weighted (N+L*r)) (weighted (N+L*t))+
      s*kernelForm (weighted (N+L*r)) (weighted (N+(L*t+8)))+
      s*kernelForm (weighted (N+(L*r+8))) (weighted (N+L*t))+
      s*s*kernelForm (weighted (N+(L*r+8))) (weighted (N+(L*t+8))) := by
  simp only [blockVector, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  ring

theorem block_pairing_limit (s : ℝ) (L r t : ℕ) :
    Tendsto (fun N : ℕ => s*kernelForm (blockVector s N L r) (blockVector s N L t))
      atTop (𝓝 (blockLimit s L r t)) := by
  have h := (((period_pairings (L*r) (L*t)).add
    ((period_pairings (L*r) (L*t+8)).const_mul s)).add
    ((period_pairings (L*r+8) (L*t)).const_mul s)).add
    ((period_pairings (L*r+8) (L*t+8)).const_mul (s*s))
  simpa only [blockLimit, block_pairing, weighted_pairing] using h.const_mul s

theorem blockLimit_diagonal (s : ℝ) (hs : s=1 ∨ s= -1) (L r : ℕ) :
    blockLimit s L r r=2*(dyadicKernelLimit 8+s*dyadicKernelLimit 0) := by
  rcases hs with rfl | rfl <;> simp [blockLimit, Nat.dist] <;> ring

theorem separated_block_distance (L r t a b : ℕ) (hL : 8≤L)
    (hrt : r≠t) (ha : a≤8) (hb : b≤8) :
    L-8≤Nat.dist (L*r+a) (L*t+b) := by
  rcases lt_or_gt_of_ne hrt with hrt | htr
  · have h := Nat.mul_le_mul_left L (show r+1≤t by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    have hab : L*r+a≤L*t+b := by omega
    rw [Nat.dist_eq_sub_of_le hab]
    omega
  · have h := Nat.mul_le_mul_left L (show t+1≤r by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    have hab : L*t+b≤L*r+a := by omega
    rw [Nat.dist_eq_sub_of_le_right hab]
    omega

theorem blockLimit_approximation (s : ℝ) (hs : s=1 ∨ s= -1)
    (δ : ℝ) (hδ : 0<δ) :
    ∃ L : ℕ, 8<L ∧ ∀ r t : ℕ,
      |blockLimit s L r t-(if r=t then 2*(dyadicKernelLimit 8+s*dyadicKernelLimit 0) else 0)|≤δ := by
  obtain ⟨D, hD⟩ := Metric.tendsto_atTop.mp dyadic_kernel_decay (δ/4) (by positivity)
  refine ⟨D+9, by omega, ?_⟩
  intro r t
  by_cases hrt : r=t
  · subst t
    rw [if_pos rfl, blockLimit_diagonal s hs]
    simpa using hδ.le
  rw [if_neg hrt, sub_zero]
  have he (a b : ℕ) (ha : a≤8) (hb : b≤8) :
      |dyadicKernelLimit (Nat.dist ((D+9)*r+a) ((D+9)*t+b))|≤δ/4 := by
    have hd := separated_block_distance (D+9) r t a b (by omega) hrt ha hb
    have ht := hD _ (show D≤Nat.dist ((D+9)*r+a) ((D+9)*t+b) by omega)
    simpa only [Real.dist_eq, sub_zero] using ht.le
  have h00 := he 0 0 (by omega) (by omega)
  have h08 := he 0 8 (by omega) (by omega)
  have h80 := he 8 0 (by omega) (by omega)
  have h88 := he 8 8 (by omega) (by omega)
  simp only [Nat.add_zero] at h00 h08 h80
  have habs : |s|=1 := by rcases hs with rfl | rfl <;> norm_num
  unfold blockLimit
  rw [abs_mul, habs, one_mul]
  have htriangle (a b c d : ℝ) : |a+b+c+d|≤|a|+|b|+|c|+|d| := by
    linarith [abs_add_le a b, abs_add_le (a+b) c, abs_add_le (a+b+c) d]
  calc
    _ ≤ |dyadicKernelLimit (Nat.dist ((D+9)*r) ((D+9)*t))|+
        |s*dyadicKernelLimit (Nat.dist ((D+9)*r) ((D+9)*t+8))|+
        |s*dyadicKernelLimit (Nat.dist ((D+9)*r+8) ((D+9)*t))|+
        |s*s*dyadicKernelLimit (Nat.dist ((D+9)*r+8) ((D+9)*t+8))| := by
      exact htriangle _ _ _ _
    _ ≤ δ := by simp only [abs_mul, habs, one_mul]; linarith

end SynchronousBinary.PeriodicKernel
