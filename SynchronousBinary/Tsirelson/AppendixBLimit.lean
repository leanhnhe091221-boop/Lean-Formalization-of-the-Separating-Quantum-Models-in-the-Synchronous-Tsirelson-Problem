import SynchronousBinary.Tsirelson.AppendixBSection

/-! Passing to a genuine lattice eigenmode. An outside equation forces a
small coordinate relative to its four neighbours. Thus at least half the
mass of each unit eigenvector stays in the central 96 coordinates. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB.Lattice
open Band Filter Topology
set_option maxHeartbeats 1000000

def sites := Finset.Ico (-48:ℤ) 48

theorem local_bound {x : Vec} {ω : ℝ} {i : ℤ} (hw : |ω| ≤ 5)
    (hi : i ∉ sites) (he : infinite x i = ω*x i) :
    10 * x i ^ 2 ≤ x (i-1)^2 + x (i+1)^2 + x (i-2)^2 + x (i+2)^2 := by
  simp only [sites,Finset.mem_Ico] at hi
  have hζ := zeta_bound (i := i) (by omega)
  by_contra! hn
  have hp : 0 < |x i| := abs_pos.mpr (by
    intro h; rw [h] at hn; nlinarith [sq_nonneg (x (i-1)),sq_nonneg (x (i+1)),
      sq_nonneg (x (i-2)),sq_nonneg (x (i+2))])
  have hne (j : ℤ) (h : j=i-1 ∨ j=i+1 ∨ j=i-2 ∨ j=i+2) : |x j| ≤ 4 * |x i| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,sq_abs]
    rcases h with rfl|rfl|rfl|rfl <;> nlinarith only [hn,sq_nonneg (x i),sq_nonneg (x (i-1)),
      sq_nonneg (x (i+1)),sq_nonneg (x (i-2)),sq_nonneg (x (i+2))]
  have hed (j k : ℤ) (h : k=i-1 ∨ k=i+1 ∨ k=i-2 ∨ k=i+2) :
      |edge j * x k| ≤ 5/2 * (4*|x i|) := by
    rw [abs_mul]
    exact mul_le_mul (edge_le _) (hne k h) (abs_nonneg _) (by norm_num)
  have h1 := abs_le.mp (hed (i-1) (i-1) (by tauto))
  have h2 := abs_le.mp (hed i (i+1) (by tauto))
  have h3 := abs_le.mp (hne (i-2) (by tauto))
  have h4 := abs_le.mp (hne (i+2) (by tauto))
  have h5 := abs_le.mp (show |ω*x i| ≤ 5*|x i| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw hp.le)
  have h6 := mul_le_mul_of_nonneg_right hζ hp.le
  rw [← abs_mul,le_abs] at h6
  unfold infinite at he
  rcases h6 with h6|h6 <;> linarith

theorem mass_bound {x : Vec} {ω : ℝ} {S : Finset ℤ} (hw : |ω| ≤ 5)
    (hx : Sq x) (hn : len x = 1) (hs : sites ⊆ S)
    (hz : ∀ i ∉ S, x i = 0) (he : ∀ i ∈ S, infinite x i = ω*x i) :
    1/2 ≤ ∑ i ∈ sites, x i ^ 2 := by
  have hm (k : ℤ) : (∑ i ∈ S \ sites, x (i+k)^2) ≤ 1 := by
    have ht : (∑' i, x (i+k)^2) = len x := (Equiv.addRight k).tsum_eq (fun i => x i ^ 2)
    exact ((hx.shift k).summable.sum_le_tsum (S \ sites)
      (fun _ _ => sq_nonneg _)).trans (ht.trans hn).le
  have h := Finset.sum_le_sum (s := S \ sites) (fun i hi =>
    local_bound hw (Finset.mem_sdiff.mp hi).2 (he i (Finset.mem_sdiff.mp hi).1))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,sub_eq_add_neg] at h
  have ht : (∑ i ∈ S \ sites, x i^2) + ∑ i ∈ sites, x i^2 = 1 := by
    rw [Finset.sum_sdiff hs]
    unfold len at hn
    rwa [tsum_eq_sum (s := S) (fun i hi => by simp [hz i hi])] at hn
  linarith only [h,ht,hm (-1),hm 1,hm (-2),hm 2]

def sectionSet (n : ℕ) := Finset.Ico (-48-(n:ℤ)) (48+n)

theorem sites_subset (n : ℕ) : sites ⊆ sectionSet n := by
  intro i hi
  simp only [sites,sectionSet,Finset.mem_Ico] at hi ⊢
  omega

theorem section_eventually (i : ℤ) : ∀ᶠ n in atTop, i ∈ sectionSet n := by
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  rw [sectionSet,Finset.mem_Ico]
  omega

theorem section_limit {s δ : ℝ} {ω : ℕ → ℝ} {x : ℕ → Vec}
    (hw : ∀ n, |ω n - s| < δ) (hx : ∀ n, Sq (x n)) (hn : ∀ n, len (x n) = 1)
    (hm : ∀ n, 1/2 ≤ ∑ i ∈ sites, x n i ^ 2)
    (he : ∀ n, ∀ i ∈ sectionSet n, infinite (x n) i = ω n * x n i) :
    ∃ (ω₀ : ℝ) (u : Vec), |ω₀ - s| ≤ δ ∧ Sq u ∧ 0 < len u ∧
        (∀ i, infinite u i = ω₀ * u i) := by
  let C : Set (ℝ × Vec) := Set.Icc (s-δ) (s+δ) ×ˢ {y : Vec | ∀ i, y i ∈ Set.Icc (-1:ℝ) 1}
  have hc : IsCompact C := isCompact_Icc.prod (isCompact_pi_infinite (fun _ => isCompact_Icc))
  have hb (n : ℕ) : (ω n,x n) ∈ C := by
    refine ⟨?_,?_⟩
    · change s-δ ≤ ω n ∧ ω n ≤ s+δ
      obtain ⟨hl,hr⟩ := abs_lt.mp (hw n)
      constructor <;> linarith
    · intro i
      apply abs_le.mp
      have hp := (hx n).point_bound i
      rw [hn] at hp
      exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact hp) zero_le_one
  obtain ⟨⟨w,u⟩,hu,φ,hφ,ht⟩ := hc.tendsto_subseq hb
  have ht₁ : Tendsto (fun n => ω (φ n)) atTop (𝓝 w) := ht.fst_nhds
  have ht₂ (i : ℤ) : Tendsto (fun n => x (φ n) i) atTop (𝓝 (u i)) :=
    tendsto_pi_nhds.mp ht.snd_nhds i
  have hs (t : Finset ℤ) : Tendsto (fun n => ∑ i ∈ t, x (φ n) i ^ 2) atTop
      (𝓝 (∑ i ∈ t, u i ^ 2)) := tendsto_finsetSum t (fun i _ => (ht₂ i).pow 2)
  have hsq : Sq u := by
    apply summable_of_sum_le (c := 1) (fun i => sq_nonneg (u i))
    intro t
    apply le_of_tendsto (hs t)
    exact Eventually.of_forall fun n =>
      ((hx (φ n)).summable.sum_le_tsum t (fun _ _ => sq_nonneg _)).trans (hn _).le
  have hmass : 1/2 ≤ ∑ i ∈ sites, u i ^ 2 :=
    ge_of_tendsto (hs sites) (Eventually.of_forall fun n => hm (φ n))
  refine ⟨w,u,?_,hsq,?_,?_⟩
  · have h1 := hu.1
    change s-δ ≤ w ∧ w ≤ s+δ at h1
    rw [abs_le]
    constructor <;> linarith
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
      (hmass.trans (hsq.summable.sum_le_tsum sites (fun _ _ => sq_nonneg _)))
  · intro i
    have hleft : Tendsto (fun n => infinite (x (φ n)) i) atTop (𝓝 (infinite u i)) :=
      (((tendsto_const_nhds.mul (ht₂ i)).add (tendsto_const_nhds.mul (ht₂ (i-1)))).add
        (tendsto_const_nhds.mul (ht₂ (i+1)))).sub
        (tendsto_const_nhds.mul ((ht₂ (i-2)).add (ht₂ (i+2))))
    refine tendsto_nhds_unique_of_eventuallyEq hleft (ht₁.mul (ht₂ i)) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (section_eventually i)] with n hi
    exact he _ i hi

/-- A finitely supported trial vector with small residual gives a true unit
eigenmode of the two-sided operator. -/
theorem infinite_near {s δ : ℝ} {v : Vec} (hd : 0 ≤ δ) (hb : |s|+δ ≤ 5) (hv : middle v)
    (hr : len (act s v) < δ^2 * len v) :
    ∃ (ω : ℝ) (x : Vec), |ω-s| ≤ δ ∧ Sq x ∧ len x = 1 ∧ (∀ i, infinite x i = ω*x i) := by
  have hv' (n : ℕ) (i : ℤ) (hi : i ∉ sectionSet n) : v i = 0 := by
    have h : i ∉ sites := fun h => hi (sites_subset n h)
    simp only [sites,Finset.mem_Ico] at h
    exact hv i (by omega)
  choose ω x hw hx hn hz he using fun n => section_near hd (hv' n) hr
  have hm (n : ℕ) := mass_bound (x := x n) (ω := ω n)
    (by linarith only [hb,hw n,abs_sub_abs_le_abs_sub (ω n) s])
    (hx n) (hn n) (sites_subset n) (hz n) (he n)
  obtain ⟨w,u,hws,hu,hp,hue⟩ := section_limit hw hx hn hm he
  let c := (Real.sqrt (len u))⁻¹
  refine ⟨w,c • u,hws,hu.sm c,?_,?_⟩
  · rw [len_sm,show c^2 = (len u)⁻¹ by unfold c; rw [inv_pow,Real.sq_sqrt hp.le],
      inv_mul_cancel₀ hp.ne']
  · have h := act_sm w c u
    rw [act_eigen hue,sub_self,zero_smul,smul_zero,act,sub_eq_zero] at h
    exact congrFun h

end SynchronousBinary.Tsirelson.AppendixB.Lattice
