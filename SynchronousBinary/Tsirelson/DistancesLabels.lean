import SynchronousBinary.Tsirelson.DistancesCenters
import SynchronousBinary.Tsirelson.BandCommAssembly

/-! Selection of all labels of the finite scalar face, with simultaneous
off-diagonal convergence. The signs of the eigenvectors disappear on
passing to their rank-one projections. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Distances
open Filter Topology Matrix CommWindow
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def AtMode (v : Bases) (i : LabelSeq) (k : ℕ → ℕ) (u : ℤ → ℝ) :=
  ∃ x : VecSeq, Chosen v i x ∧ Localized x k u

def Joint (L : ℝ) (v : Bases) (i j : LabelSeq) (c : ℝ) :=
  (∀ᶠ a in atTop, i a ≠ j a) ∧
    Tendsto (fun a => polarAt L a (v a (i a)) (v a (j a))) atTop (𝓝 c)

variable {L γ c : ℝ} {v : Bases} {e : Energies} {k m : ℕ → ℕ}
    {i j : LabelSeq} {u w : ℤ → ℝ}

theorem Joint.symm (h : Joint L v i j c) : Joint L v j i c :=
  ⟨h.1.mono (fun _ he => he.symm), h.2.congr' (Eventually.of_forall fun a =>
    polarAt_comm L a _ _)⟩

theorem joint_of_chosen {x y : VecSeq} (hi : Chosen v i x) (hj : Chosen v j y)
    (hne : ∀ᶠ a in atTop, i a ≠ j a)
    (h : Tendsto (fun a => polarAt L a (x a) (y a)) atTop (𝓝 c)) :
    Joint L v i j c := by
  refine ⟨hne, h.congr' ?_⟩
  filter_upwards with a
  simp only [polarAt,hi a,hj a]

theorem joint_central (hl : 0 < L)
    (hi : AtMode v i (fun a => 2*a) u) (hj : AtMode v j (fun a => 2*a) w)
    {s t : ℝ} (hs : Tendsto (fun a => e a (i a)) atTop (𝓝 s))
    (ht : Tendsto (fun a => e a (j a)) atTop (𝓝 t)) (hne : s ≠ t) :
    Joint L v i j (AppendixB.centralForm u w + (L/4-1)) := by
  obtain ⟨x,hi,hx⟩ := hi
  obtain ⟨y,hj,hy⟩ := hj
  refine joint_of_chosen hi hj ?_ (polar_central hl hx hy)
  filter_upwards [(hs.sub ht).eventually_ne (sub_ne_zero.mpr hne)] with a ha
  exact fun h => ha (by rw [h,sub_self])

theorem joint_cut (hl : 20 < L) (hg : 0 < γ) (hg' : γ < 1)
    (hi : AtMode v i k u) {r : ℕ}
    (hj : AtMode v j (location (3/4-(1-γ)/L) 0 r) w)
    (hw : ∀ p, p%2 = 1 → w p = 0)
    (hsep : Before k (location (3/4-(1-γ)/L) 0 r)) :
    Joint L v i j (-γ) := by
  obtain ⟨x,hi,hx⟩ := hi
  obtain ⟨y,hj,hy⟩ := hj
  have ht := (cut_and_end L γ hl hg hg').1
  exact joint_of_chosen hi hj (label_distinct hi hj hx hy hsep)
    (polar_cut hl hg hg' hx hy (location_density (by linarith) _ _) hsep
      (Eventually.of_forall (location_parity _ (by decide) _)) hw)

theorem joint_end (hl : 0 < L)
    (hi : AtMode v i k u) {r : ℕ} (hj : AtMode v j (location (3/4) 1 r) w)
    (hw : ∀ p, p%2 = 1 → w p = 0)
    (hsep : Before k (location (3/4) 1 r)) :
    Joint L v i j 0 := by
  obtain ⟨x,hi,hx⟩ := hi
  obtain ⟨y,hj,hy⟩ := hj
  exact joint_of_chosen hi hj (label_distinct hi hj hx hy hsep)
    (polar_end hl hx hy (location_density (by norm_num) _ _) hsep
      (Eventually.of_forall (location_parity _ (by decide) _)) hw)

theorem join_joint {n m : ℕ} {C : Moments (Fin 4)}
    (P : Fin 4 → LabelSeq) (U : Fin n → LabelSeq) (V : Fin m → LabelSeq)
    (hC : ∀ i j, C i j = C j i)
    (h₁ : ∀ i j, i ≠ j → Joint L v (P i) (P j) (C i j + (L/4-1)))
    (h₂ : ∀ i j, Joint L v (P i) (U j) (-γ))
    (h₃ : ∀ i j, Joint L v (P i) (V j) 0)
    (h₄ : ∀ i j, i < j → Joint L v (U i) (U j) (-γ))
    (h₅ : ∀ i j, Joint L v (U i) (V j) 0)
    (h₆ : ∀ i j, i < j → Joint L v (V i) (V j) 0) :
    ∀ i j, i ≠ j → Joint L v (join P U V i) (join P U V j) (block n m C γ L i j) := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro a
    refine Fin.addCases ?_ ?_ j
    · intro b h
      simp only [join, block,rows,Fin.append_left]
      rw [← hC a b,show (C a b + (L/4-1) + (C a b + (L/4-1)))/2 = C a b + (L/4-1) by ring]
      exact h₁ _ _ (fun e => h (by rw [e]))
    · intro b
      refine Fin.addCases ?_ ?_ b
      · intro c _
        simpa [join, block, rows,neg_div] using h₂ a c
      · intro c _
        simpa [join, block, rows] using h₃ a c
  · intro a
    refine Fin.addCases ?_ ?_ a
    · intro b
      refine Fin.addCases ?_ ?_ j
      · intro c _
        simpa [join,block,rows,neg_div] using (h₂ c b).symm
      · intro c
        refine Fin.addCases ?_ ?_ c
        · intro r h
          have hbr : b ≠ r := fun e => h (by rw [e])
          rcases lt_or_gt_of_ne hbr with hlt | hgt
          · simpa [join,block,rows,hlt,hlt.not_gt,neg_div] using h₄ _ _ hlt
          · simpa [join,block,rows,hgt,hgt.not_gt,neg_div] using (h₄ _ _ hgt).symm
        · intro r _
          simpa [join,block,rows] using h₅ b r
    · intro b
      refine Fin.addCases ?_ ?_ j
      · intro c _
        simpa [join,block,rows] using (h₃ c b).symm
      · intro c
        refine Fin.addCases ?_ ?_ c
        · intro r _
          simpa [join,block,rows] using (h₅ r b).symm
        · intro r h
          have hbr : b ≠ r := fun e => h (by rw [e])
          rcases lt_or_gt_of_ne hbr with hlt | hgt
          · simpa [join,block,rows] using h₆ _ _ hlt
          · simpa [join,block,rows] using (h₆ _ _ hgt).symm

theorem choose_distant (h : Selector L v e) {t : ℝ}
    (ht : 3/5 < t) (ht' : t < 17/20) {p : ℕ} (hp : p ≤ 1) (j : ℕ) :
    ∃ (i : LabelSeq) (u : ℤ → ℝ), AtMode v i (location t p j) u ∧
      ∀ r, r%2 = 1 → u r = 0 := by
  obtain ⟨i,x,u,hi,hx,hu⟩ := h.distant (location t p j) t ht ht'
    (location_density (by linarith) p j) ⟨p,Eventually.of_forall (location_parity t hp j)⟩
  exact ⟨i,u,⟨x,hi,hx⟩,hu⟩

theorem select_labels (h : Selector L v e) {ω : Fin 4 → ℝ} {u : Fin 4 → ℤ → ℝ}
    (hω : StrictMono ω) (hu : ∀ i, SimpleMode (ω i) (u i))
    (n m : ℕ) (hg : 0 < γ) (hg' : γ < 1) (hl : 20 < L) :
    ∃ f : Fin (slots n m) → LabelSeq, ∀ i j, i ≠ j →
      Joint L v (f i) (f j) (block n m (fun r s => AppendixB.centralForm (u r) (u s)) γ L i j) := by
  let t := 3/4-(1-γ)/L
  obtain ⟨ht, ht', _⟩ := cut_and_end L γ hl hg hg'
  change 3/5 < t at ht
  change t < 3/4 at ht'
  have hl' : 0 < L := by linarith
  choose P x hP hx hE using fun i => h.central (ω i) (u i) (hu i)
  choose U y hU hy using fun j : Fin n =>
    choose_distant h ht (by linarith) (p:=0) (by decide) j.val
  choose V z hV hz using fun j : Fin m =>
    choose_distant h (t:=3/4) (by norm_num) (by norm_num) (p:=1) le_rfl j.val
  have hP' (i) : AtMode v (P i) (fun a => 2*a) (u i) := ⟨x i,hP i,hx i⟩
  have hc : Tendsto (fun a : ℕ => ((2*a:ℕ):ℝ)/(dim a:ℝ)) atTop (𝓝 (1/2)) :=
    central_density
  have hcut := location_density (show 0 < t by linarith) 0
  have hend := location_density (show (0:ℝ) < 3/4 by norm_num) 1
  refine ⟨join P U V,join_joint P U V ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i j
    unfold AppendixB.centralForm
    rw [add_comm]
  · intro i j hij
    exact joint_central hl' (hP' i) (hP' j) (hE i) (hE j) (hω.injective.ne hij)
  · intro i j
    exact joint_cut hl hg hg' (hP' i) (hU j) (hy j)
      (density_before (by linarith) hc (hcut j.val))
  · intro i j
    exact joint_end hl' (hP' i) (hV j) (hz j) (density_before (by norm_num) hc (hend j.val))
  · intro i j hij
    exact joint_cut hl hg hg' (hU i) (hU j) (hy j) (location_before _ _ hij)
  · intro i j
    exact joint_end hl' (hU i) (hV j) (hz j) (density_before ht' (hcut i.val) (hend j.val))
  · intro i j hij
    exact joint_end hl' (hV i) (hV j) (hz j) (location_before _ _ hij)

end SynchronousBinary.Tsirelson.Band.Distances
