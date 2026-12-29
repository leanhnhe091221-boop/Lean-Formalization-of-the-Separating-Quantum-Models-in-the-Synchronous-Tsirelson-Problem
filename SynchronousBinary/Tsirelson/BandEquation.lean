import SynchronousBinary.Tsirelson.BandEstimate

/-! Pass to the limit in one row at a time. Only the window at the
origin sees the two reflections. In a distant window both reflected
coordinates tend to zero. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix
variable {L r α ω : ℝ} {g : ℕ → ℤ} {f : Filter ℕ}
    {x : VecSeq} {u : ℤ → ℝ}

def localCorr (L : ℝ) (m : ℕ) (x : Fin (dim m) → ℝ) (i : ℤ) :=
  coeffT L m * (wt m i * read x (-1-i)) + coeffR L m * (wr m i * read x (1-i)) -
    coeffH L m / 2 * (wt m i * (wr m (-1-i) * read x (i+2)) +
      wr m i * (wt m (1-i) * read x (i-2)))

def imageVec (L : ℝ) (g : ℕ → ℤ) (α ω : ℝ) (x : VecSeq) : VecSeq :=
  fun m => residual (op L m) (level L g α ω m) (x m)

theorem image_row (g : ℕ → ℤ) (α ω : ℝ) (x : VecSeq) (i : ℤ) {m : ℕ}
    (hg : good L m) (hb : |g m+i| + 2 ≤ (2*m:ℤ)) :
    read (imageVec L g α ω x m) (g m+i) =
      (profile (scale L m) (((g m + i:ℤ):ℝ)+1/2) - level L g α ω m) * read (x m) (g m+i) +
        localCorr L m (x m) (g m+i) := by
  have h₁ := le_abs_self (g m+i)
  have h₂ := neg_le_abs (g m+i)
  obtain ⟨j,hj⟩ := (idx_range (m:=m) (g m+i)).mpr (by omega)
  rw [← hj, read_idx,read_idx]
  have e : localCorr L m (x m) (idx j) = corr L (x m) j :=
    (corr_local _ _ _ (by rw [hj]; exact hb)).symm
  rw [e]
  change (op L m *ᵥ x m) j - level L g α ω m * x m j = _
  rw [op_formula hg]
  ring


theorem Speed.reflect (h : Speed g r) (i j : ℤ) :
    Speed (fun m => j-(g m+i)) (-r) := by
  convert (h.translated i).neg.translated j using 1
  funext
  omega

@[simp] theorem amplitude_neg (r : ℝ) : amplitude (-r) = amplitude r := by
  simp [amplitude]

theorem Focus.reflect (h : Focus L g r) (hf : f ≤ atTop) (hu : WindowLimit f x g u)
    (ht : Tight f x g (partner L g)) (i j : ℤ) :
    Tendsto (fun m => read (x m) (j-(g m+i))) f (𝓝 (if r=0 then u (j-i) else 0)) := by
  split
  · next e =>
      apply (hu (j-i)).congr'
      filter_upwards with m
      rw [h.center e m]
      simp
  · next e =>
      have hp := h.pos
      have hne := one_div_pos.mpr hp
      exact ht.decay hf h.speed (h.speed.other hp) (h.speed.reflect i j) (by intro he; exact e (by linarith)) (by linarith)

theorem Focus.converges (h : Focus L g r) (hf : f ≤ atTop) (hu : WindowLimit f x g u)
    (ht : Tight f x g (partner L g)) (α ω : ℝ) :
    WindowLimit f (imageVec L g α ω x) g (model L r α ω u) := by
  intro i
  have hp := physical_parameters h.pos
  have ht' : Tendsto (coeffT L) f (𝓝 (1/2)) := hp.p.mono_left hf
  have hr' : Tendsto (coeffR L) f (𝓝 (5/4)) := hp.q.mono_left hf
  have hh' : Tendsto (coeffH L) f (𝓝 (5/16)) := hp.h.mono_left hf
  have hg := h.speed.translated i
  have h₁ := hg.weights.1.mono_left hf
  have h₂ := hg.weights.2.mono_left hf
  have h₃ := (h.speed.reflect i (-1)).weights.2.mono_left hf
  have h₄ := (h.speed.reflect i 1).weights.1.mono_left hf
  rw [amplitude_neg] at h₃ h₄
  have h₅ := h.reflect hf hu ht i (-1)
  have h₆ := h.reflect hf hu ht i 1
  have h₇ : Tendsto (fun m => read (x m) (g m+i+2)) f (𝓝 (u (i+2))) := by
    simpa only [add_assoc] using hu (i+2)
  have h₈ : Tendsto (fun m => read (x m) (g m+i-2)) f (𝓝 (u (i-2))) := by
    simpa only [add_sub_assoc] using hu (i-2)
  have hD := ((h.speed.diagonal h.pos α ω i).mono_left hf).mul (hu i)
  have hN := (ht'.mul (h₁.mul h₅)).add (hr'.mul (h₂.mul h₆))
  have hS := (hh'.div_const 2).mul ((h₁.mul (h₃.mul h₇)).add (h₂.mul (h₄.mul h₈)))
  have hF := hD.add (hN.sub hS)
  have he : (1/2:ℝ) * (amplitude r * (if r=0 then u (-1-i) else 0)) +
      5/4 * (amplitude r * (if r=0 then u (1-i) else 0)) =
      if r=0 then 1/2 * (amplitude r * u (-1-i)) + 5/4 * (amplitude r * u (1-i)) else 0 := by
    split <;> simp
  rw [he] at hF
  apply hF.congr'
  filter_upwards [(hg.interior h.bulk).filter_mono hf,(good_eventually h.pos).filter_mono hf]
    with a ha hb
  exact (image_row g α ω x i hb ha).symm


theorem Focus.limit_equation [f.NeBot] (h : Focus L g r) (hf : f ≤ atTop)
    (hu : WindowLimit f x g u) {B : ℝ} {y : ℤ → ℝ}
    (hb : ∀ᶠ a in f, ∑ i, x a i ^ 2 ≤ B ^ 2)
    (he : ∀ᶠ a in f, ∀ i, |imageVec L g α ω x a i| ≤ |B|)
    (hy : WindowLimit f (imageVec L g α ω x) g y) :
    ∀ i, model L r α ω u i = y i := by
  intro i
  exact tendsto_nhds_unique (h.converges hf hu (h.tight hf hb he) α ω i) (hy i)

theorem image_eigen {v : VecSeq} {t : ℕ → ℝ} (L : ℝ) (g : ℕ → ℤ) (α ω : ℝ)
    (he : ∀ a, Eig (op L a) (t a) (v a)) (a : ℕ) (i : Fin (dim a)) :
    imageVec L g α ω v a i = (t a - level L g α ω a) * v a i := by
  rw [imageVec,residual,he a i,sub_mul]

theorem image_eigen_bound {v : VecSeq} {t : ℕ → ℝ}
    (he : ∀ a, Eig (op L a) (t a) (v a)) (hv : ∀ a, ∑ i, v a i^2 = 1)
    (hl : Tendsto (fun a => t a-level L g α ω a) f (𝓝 0)) :
    ∀ᶠ a in f, ∀ i, |imageVec L g α ω v a i| ≤ |(1:ℝ)| := by
  filter_upwards [hl.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with a ha
  intro i
  rw [image_eigen _ _ _ _ he, abs_mul,abs_one]
  have hi := abs_le.mpr (unit_bound (hv a) i)
  exact (mul_le_mul ha.le hi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem image_eigen_lim {v : VecSeq} {t : ℕ → ℝ}
    (he : ∀ a, Eig (op L a) (t a) (v a)) (hv : ∀ a, ∑ i, v a i^2 = 1)
    (hl : Tendsto (fun a => t a-level L g α ω a) f (𝓝 0)) :
    WindowLimit f (imageVec L g α ω v) g 0 := by
  intro j
  have h (a) : |read (imageVec L g α ω v a) (g a+j)| ≤ |t a-level L g α ω a| := by
    unfold read shifted
    split
    · rw [image_eigen _ _ _ _ he,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (unit_bound (hv a) _))
    · rw [abs_zero]
      exact abs_nonneg _
  have h0 := hl.abs
  rw [abs_zero] at h0
  exact (show Tendsto (fun a => -|t a-level L g α ω a|) f (𝓝 0) by simpa using h0.neg).squeeze
    h0 (fun a => (abs_le.mp (h a)).1) (fun a => (abs_le.mp (h a)).2)

end SynchronousBinary.Tsirelson.Band

