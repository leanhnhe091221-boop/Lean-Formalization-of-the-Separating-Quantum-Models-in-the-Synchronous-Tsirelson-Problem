import SynchronousBinary.Tsirelson.AppendixBIsolation
import SynchronousBinary.Tsirelson.AppendixB2Central

/-! B.1 and (15.1). Four simple modes of the infinite operator. In addition
to simplicity we exclude all other eigenvalues in the closed intervals
of radius 1/20. The trial comparison feeds directly into B.2 and B.3. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB
open Band SynchronousBinary.Tsirelson.AppendixB.Lattice
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem real_action (v : List ℤ) (i : ℤ) :
    infinite (fun j => (site v j : ℝ)) i = (action v i : ℝ) := by
  rw [infinite_formula,action_formula]
  by_cases h : i % 2 = 0 <;> simp [h]

theorem real_residual {v : List ℤ} (hl : v.length = 96) (hn : 0 < normSq v) (s : ℚ) :
    len (act (s : ℝ) (trialVec v)) = (residualSq v s : ℝ) / (normSq v : ℝ) := by
  let x := fun i => (site v i : ℝ)
  have he : trialVec v = (Real.sqrt (normSq v : ℝ))⁻¹ • x := by
    ext i; simp [x,trialVec,div_eq_mul_inv,mul_comm]
  have hN : 0 < (normSq v : ℝ) := by positivity
  have hr : len (act (s : ℝ) x) = (residualSq v s : ℝ) := by
    unfold len residualSq rows
    rw [tsum_eq_sum (s := window)]
    · have hi : Function.Injective (fun k : ℕ => (k : ℤ)-50) := by
        intro i j h
        simp only at h
        omega
      rw [window,Finset.sum_image hi.injOn,Rat.cast_sum]
      simp only [act,x,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,real_action,Rat.cast_pow,
        Rat.cast_sub,Rat.cast_mul,Rat.cast_intCast]
    · intro i hi
      rw [window_mem] at hi
      simp [act,x,real_action,action_outside hl (show i < -50 ∨ 49 < i by omega),
        site_outside hl (show i < -48 ∨ 47 < i by omega)]
  rw [he,act_sm,len_sm,hr,inv_pow,Real.sq_sqrt hN.le,div_eq_mul_inv,mul_comm]

theorem mode_of_bounds {a : ℤ} {v : List ℤ} (ha : Index a) (hb : |center a| ≤ 9/2)
    (hv : Bounds v ((a : ℚ) / 10^15)) :
    ∃ (ω : ℝ) (x : Vec), Mode a ω x ∧ |ω - (rayleigh v : ℝ)| ≤ 1/10^28 ∧
      |ω - center a| < 2/10^12 ∧ Sq (x - trialVec v) ∧
      len (x - trialVec v) < (10:ℝ)⁻¹^50 := by
  obtain ⟨hl,hn,hr,he⟩ := hv
  let s := (rayleigh v : ℝ)
  have hr' : |s - center a| < 1/10^12 := by
    unfold s center
    simpa using (Rat.cast_lt (K := ℝ)).mpr hr
  have hN : 0 < (normSq v : ℝ) := by positivity
  have hm : middle (trialVec v) := fun _ hi => trial_outside hl (by omega)
  have hu : len (trialVec v) = 1 := (trial_norm hl hn).tsum_eq
  have hres : len (act s (trialVec v)) < 1/10^56 := by
    rw [real_residual hl hn,div_lt_iff₀ hN]
    simpa using (Rat.cast_lt (K := ℝ)).mpr he
  have hws : |s| + 1/10^28 ≤ 5 := by
    linarith only [hb,hr',abs_sub_abs_le_abs_sub s (center a)]
  obtain ⟨ω,u,hw,hsq,hu',hω⟩ := infinite_near (δ := 1/10^28) (by norm_num) hws hm
    (by rw [hu]; norm_num at hres ⊢; exact hres)
  have hc : |ω - center a| < 2/10^12 := by
    linarith only [hw,hr',abs_sub_le ω s (center a)]
  have hmode : Mode a ω u := ⟨domain_eigen hsq hω,hu',hω,by linarith only [hc]⟩
  obtain ⟨x,hx,hpos⟩ := hmode.choose_sign (trialVec v)
  exact ⟨ω,x,hx,hw,hc,hx.dom.1.sub hm.domain.1,
    hx.trial_distance ha hm.domain hu hpos (by linarith only [hr']) hres⟩

def seed : Fin 4 → ℤ :=
  ![-3744173026696347,-2880215299203793,-1697559107601476,4022491213863397]

def printedMode : Fin 4 → ℝ :=
  ![-374417303/10^8,-288021530/10^8,-169755911/10^8,402249121/10^8]

theorem seed_bound (j : Fin 4) : |center (seed j)| ≤ 9/2 := by
  fin_cases j <;> norm_num [center,seed]

theorem seed_index (j : Fin 4) : Index (seed j) := by
  refine ⟨(seed_bound _).trans (by norm_num),?_⟩
  fin_cases j
  · exact ⟨44,Inertia.left0,Inertia.right0⟩
  · exact ⟨45,Inertia.left1,Inertia.right1⟩
  · exact ⟨46,Inertia.left2,Inertia.right2⟩
  · exact ⟨49,Inertia.left3,Inertia.right3⟩

theorem seed_trial (j : Fin 4) : Bounds (trialAt j) ((seed j : ℚ)/10^15) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := residual_certificates
  fin_cases j
  · change Bounds trial0 (((-3744173026696347 : ℤ) : ℚ)/10^15)
    simpa only [Int.cast_neg,Int.cast_ofNat] using h₀
  · change Bounds trial1 (((-2880215299203793 : ℤ) : ℚ)/10^15)
    simpa only [Int.cast_neg,Int.cast_ofNat] using h₁
  · change Bounds trial2 (((-1697559107601476 : ℤ) : ℚ)/10^15)
    simpa only [Int.cast_neg,Int.cast_ofNat] using h₂
  · change Bounds trial3 (((4022491213863397 : ℤ) : ℚ)/10^15)
    simpa only [Int.cast_ofNat] using h₃

theorem printed_near {j : Fin 4} {w : ℝ} (hw : |w-center (seed j)| < 2/10^12) :
    |w - printedMode j| < 1/10^6 := by
  rw [abs_lt] at hw ⊢
  fin_cases j <;> norm_num [center,seed,printedMode] at hw ⊢ <;> constructor <;> linarith

theorem avoids_progression {j : Fin 4} {w : ℝ} (hw : |w - printedMode j| < 1/10^6)
    (n : ℤ) : w ≠ (n:ℝ)-1/4 := by
  let m : Fin 4 → ℤ := ![-4,-3,-2,4]
  have ht : (m j:ℝ) < w+1/4 ∧ w+1/4 < ((m j + 1:ℤ):ℝ) := by
    rw [abs_lt] at hw
    fin_cases j <;> norm_num [m,printedMode] at hw ⊢ <;> constructor <;> linarith
  intro he
  rw [he,sub_add_cancel] at ht
  have hn : m j < n ∧ n < m j + 1 := by exact_mod_cast ht
  omega

theorem ordered_modes {ω : Fin 4 → ℝ} (hw : ∀ j, |ω j - printedMode j| < 1/10^6) :
    StrictMono ω := by
  intro i j hij
  have h := (abs_lt.mp (hw i)).2
  have h' := (abs_lt.mp (hw j)).1
  have he : printedMode i + 2/10^6 < printedMode j := by
    fin_cases i <;> fin_cases j <;> revert hij <;> norm_num [printedMode,Fin.lt_def]
  linarith

/-- Quantitative conclusions matching the spectral claims in B.1. -/
structure CertifiedModes (ω : Fin 4 → ℝ) (u : Fin 4 → Vec) : Prop where
  ordered : StrictMono ω
  mode : ∀ j, SimpleMode (ω j) (u j)
  location : ∀ j, |ω j - printedMode j| < 1/10^6
  rayleigh_bound : ∀ j, |ω j - (rayleigh (trialAt j) : ℝ)| ≤ 1/10^28
  exclusive : ∀ (j : Fin 4) (s : ℝ) (v : Vec),
    |s - center (seed j)| ≤ 1/20 → Sq v → v ≠ 0 →
    (∀ i, infinite v i = s*v i) → s = ω j
  distance : ∀ j, len (u j - trialVec (trialAt j)) < (10:ℝ)⁻¹^50
  close : TrialClose u

theorem certified_modes : ∃ ω u, CertifiedModes ω u := by
  choose ω u hm hr hc hs hd using fun j =>
    mode_of_bounds (seed_index j) (seed_bound j) (seed_trial j)
  have hunit (j : Fin 4) : HasSum (fun i => u j i ^ 2) 1 := by
    have hh := (hm j).dom.1.summable.hasSum
    rw [show (∑' i, u j i ^ 2) = 1 from (hm j).unit] at hh
    exact hh
  have hp (j) := printed_near (hc j)
  exact ⟨ω,u,ordered_modes hp,
    fun j => ⟨hunit j,(hm j).eig,(fun _ hx he => (hm j).simple (seed_index j) hx he),
      avoids_progression (hp j)⟩,
    hp,hr,(fun j _ _ ht hx hn he => (hm j).isolated (seed_index j) hx hn ht he),
    hd,(fun j => ⟨hunit j,hs j,(hd j).le⟩)⟩

/-- The four modes of (15.1), ready for Lemma 14.1 and the B.2 estimates. -/
theorem central_modes :
    ∃ (ω : Fin 4 → ℝ) (u : Fin 4 → ℤ → ℝ), StrictMono ω ∧
      (∀ j, SimpleMode (ω j) (u j)) ∧
      (∀ j, |ω j - printedMode j| < 1/10^6) ∧ TrialClose u := by
  obtain ⟨ω,u,h⟩ := certified_modes
  exact ⟨ω,u,h.ordered,h.mode,h.location,h.close⟩

/-- A single witness for B.1–B.3. Its six central coefficients serve as
the input to the exact five-site sign tests. -/
theorem appendix_b_certificate :
    ∃ (ω : Fin 4 → ℝ) (u : Fin 4 → Vec) (r : Inputs), CertifiedModes ω u ∧
      r.c = centralCoeffs u ∧ StrictMono r.t ∧
      (realK r).charpoly.roots = Finset.univ.val.map r.t ∧
      (realK r).charpoly.roots.Nodup ∧
      ∀ i, (mixed i).eval r < -(67 / 1000) ∧
        |-(mixed i).eval r - (printedMid i : ℝ) / scale| < 1 / 10^6 := by
  obtain ⟨ω,u,h⟩ := certified_modes
  obtain ⟨r,hc⟩ := central_sign_test h.close
  exact ⟨ω,u,r,h,hc⟩

end SynchronousBinary.Tsirelson.AppendixB
