import SynchronousBinary.Tsirelson.BandGap

/-! Strong localization follows from the excluded secondary root and the
simple primary limit. Fix the sign by a nonzero coordinate of the limit. -/
noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix

variable {L r α ω : ℝ} {g : ℕ → ℤ} {u : ℤ → ℝ} {v : Bases} {e : Energies}
    {x : VecSeq} {t : ℕ → ℝ}

theorem eigen_tight (hg : Focus L g r)
    (hx : ∀ a, ∑ i, x a i ^ 2 = 1) (he : ∀ a, Eig (op L a) (t a) (x a))
    (hl : Tendsto (fun a => t a-level L g α ω a) atTop (𝓝 0)) :
    Tight atTop x g (partner L g) :=
  hg.tight le_rfl (.of_forall fun a => by simpa using (hx a).le)
    (image_eigen_bound he hx hl)

theorem Target.secondary (ht : Target L r α ω u) (hg : Focus L g r)
    (hr : |1/L-r| < 1/2) (hs : 1/L-r ≠ 0)
    (hx : ∀ a, ∑ i, x a i ^ 2 = 1) (he : ∀ a, Eig (op L a) (t a) (x a))
    (hl : Tendsto (fun a => t a-level L g α ω a) atTop (𝓝 0)) :
    WindowLimit atTop x (partner L g) 0 := by
  intro i
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hf => ?_
  have hb : ∀ᶠ a in (U:Filter ℕ), ∑ j, x a j ^ 2 ≤ (1:ℝ)^2 :=
    .of_forall fun a => by simpa using (hx a).le
  obtain ⟨y,hy⟩ := window_compact U x (partner L g) 1 hb
  have hl' : Tendsto (fun a => t a-level L (partner L g) (1/4-α) ω a) (U:Filter ℕ)
      (𝓝 0) := by rw [level_partner]; exact hl.mono_left hf
  have eq := (hg.other hr hs).limit_equation hf hy hb
    (image_eigen_bound he hx hl') (image_eigen_lim he hx hl')
  have hy0 := ht.exclude y (hy.bounded hb).1 eq
  simpa only [hy0,Pi.zero_apply] using hy i


theorem Target.oriented (ht : Target L r α ω u) (hg : Focus L g r)
    (hr : |1/L-r| < 1/2) (hs : 1/L-r ≠ 0)
    (hx : ∀ a, ∑ i, x a i ^ 2 = 1) (he : ∀ a, Eig (op L a) (t a) (x a))
    (hl : Tendsto (fun a => t a-level L g α ω a) atTop (𝓝 0))
    {j : ℤ} (hj : u j ≠ 0) (hp : ∀ a, 0 ≤ read (x a) (g a+j) * u j) :
    WindowLimit atTop x g u := by
  have hz := ht.secondary hg hr hs hx he hl
  have ht' := eigen_tight hg hx he hl
  intro k
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hf => ?_
  have hb : ∀ᶠ a in (U:Filter ℕ), ∑ i, x a i ^ 2 ≤ (1:ℝ)^2 :=
    .of_forall fun a => by simpa using (hx a).le
  obtain ⟨y,hy⟩ := window_compact U x g 1 hb
  have eq := hg.limit_equation hf hy hb
    ((image_eigen_bound he hx hl).filter_mono hf)
    (fun i => (image_eigen_lim he hx hl i).mono_left hf)
  have htU : Tight (U:Filter ℕ) x g (partner L g) := by
    obtain ⟨B,hB⟩ := ht'
    exact ⟨B,hB.filter_mono hf⟩
  have hy' := htU.mass hx hy (fun i => (hz i).mono_left hf)
  obtain ⟨c,hc⟩ := ht.simple y hy'.summable eq
  have hc' : c ^ 2 = 1 := by
    have hE := (ht.unit.mul_left (c ^ 2)).unique
      (hy'.congr_fun (g := fun i => c ^ 2 * u i ^ 2) (by intro i; rw [hc i,mul_pow]))
    simpa using hE
  have hpos := ge_of_tendsto' ((hy j).mul_const (u j)) hp
  rw [hc j,mul_assoc,← sq] at hpos
  have hn := nonneg_of_mul_nonneg_left hpos (sq_pos_of_ne_zero hj)
  have heq : c = 1 := by nlinarith
  simpa only [hc k,heq,one_mul] using hy k


theorem signed_row {m : ℕ} {K : Mat (dim m)} {a : ℝ} {y : Fin (dim m) → ℝ}
    (hy : ∑ i, y i ^ 2 = 1) (he : Eig K a y) (j : ℤ) (c : ℝ) :
    ∃ z : Fin (dim m) → ℝ, (z = y ∨ z = - y) ∧ (∑ i, z i ^ 2 = 1) ∧
      Eig K a z ∧ 0 ≤ read z j * c := by
  by_cases h : 0 ≤ read y j * c
  · exact ⟨y,Or.inl rfl,hy,he,h⟩
  · refine ⟨-y,Or.inr rfl,?_,?_,?_⟩
    · simpa only [Pi.neg_apply,neg_sq] using hy
    · intro k
      simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,he _]
    · have e : read (-y) j = -read y j := by unfold read shifted; split <;> simp
      rw [e,neg_mul]
      exact neg_nonneg.mpr (not_le.mp h).le

theorem Target.sign_choice (ht : Target L r α ω u) (hg : Focus L g r)
    (hr : |1/L-r| < 1/2) (hs : 1/L-r ≠ 0)
    (hv : ∀ a, OrthoRows (v a)) (he : ∀ a i, Eig (op L a) (e a i) (v a i))
    (i : LabelSeq) (hl : Tendsto (fun a => e a (i a) - level L g α ω a) atTop (𝓝 0)) :
    ∃ x : VecSeq, (∀ a, x a = v a (i a) ∨ x a = -v a (i a)) ∧
      (∀ a, ∑ j, x a j ^ 2 = 1) ∧
      WindowLimit atTop x g u ∧ Tight atTop x g (partner L g) := by
  obtain ⟨j,hj⟩ := ht.nonzero
  choose x hx hu he' hpos using fun a =>
    signed_row ((hv a).unit (i a)) (he a (i a)) (g a+j) (u j)
  exact ⟨x,hx,hu,ht.oriented hg hr hs hu he' hl hj hpos,eigen_tight hg hu he' hl⟩

theorem pick : Pick := by
  intro L v e hv he g r α ω u hg hr hs ht
  obtain ⟨i,hl⟩ := ht.closest hg hv he
  obtain ⟨x,hx,hu,hw,hd⟩ := ht.sign_choice hg hr hs hv he i hl
  refine ⟨i,x,?_,hu,hw,hd,hl⟩
  intro a
  ext j k
  rcases hx a with h|h <;> simp [h,Matrix.vecMulVec_apply]

end SynchronousBinary.Tsirelson.Band

