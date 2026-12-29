import SynchronousBinary.Tsirelson.BandPick

/-! A uniformly bounded inverse along any ultrafilter would contradict the
limiting point-source identity. Thus the nearest eigenvalue approaches
the selected level. This also deals with the opposite-parity correction. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

variable {L r α ω : ℝ} {g : ℕ → ℤ} {u : ℤ → ℝ} {v : Bases} {e : Energies}

theorem Target.nonzero (ht : Target L r α ω u) : ∃ j, u j ≠ 0 := by
  by_contra! h
  have H := ht.unit.tsum_eq
  simp [h] at H

theorem source_inside {m : ℕ} (g j : ℤ) (hi : |g+j|+2 ≤ (2*m:ℤ)) :
    ∃ i : Fin (dim m), idx i = g+j := by
  apply (idx_range _).mpr
  have h₁ := le_abs_self (g+j)
  have h₂ := neg_le_abs (g+j)
  omega

theorem solve_if_gap (hv : ∀ a, OrthoRows (v a)) (he : ∀ a i, Eig (op L a) (e a i) (v a i))
    (g : ℕ → ℤ) (α ω : ℝ) (j : ℤ) {δ : ℝ} (hd : 0 < δ) (a : ℕ) :
    ∃ x : Fin (dim a) → ℝ, (∀ i, δ ≤ |e a i - level L g α ω a|) → |g a+j|+2 ≤ (2*a:ℤ) →
      (∑ i, x i ^ 2) ≤ (1/δ + 1)^2 ∧
      ∀ k, residual (op L a) (level L g α ω a) x k =
        if g a+j = idx k then 1 else 0 := by
  by_cases h : (∀ i, δ ≤ |e a i - level L g α ω a|) ∧ |g a+j|+2 ≤ (2*a:ℤ)
  · obtain ⟨k,hk⟩ := source_inside _ _ h.2
    obtain ⟨x,hx,heq⟩ := spectral_inverse _ _ _ (hv a) (he a) _ _ hd h.1 k
    refine ⟨x,fun _ _ => ⟨hx.trans ?_,?_⟩⟩
    · nlinarith [one_div_pos.mpr hd]
    · intro i
      rw [heq,← hk]; simp only [idx_inj.eq_iff]
  · exact ⟨0,fun hg hi => (h ⟨hg,hi⟩).elim⟩


theorem Target.no_gap (ht : Target L r α ω u) (hg : Focus L g r)
    (hv : ∀ a, OrthoRows (v a)) (he : ∀ a i, Eig (op L a) (e a i) (v a i))
    (U : Ultrafilter ℕ) (hf : (U:Filter ℕ) ≤ atTop) {δ : ℝ} (hd : 0 < δ)
    (hgap : ∀ᶠ a in (U:Filter ℕ), ∀ i, δ ≤ |e a i - level L g α ω a|) : False := by
  obtain ⟨j,hj⟩ := ht.nonzero
  choose x hx using solve_if_gap hv he g α ω j hd
  have h : ∀ᶠ a in (U:Filter ℕ), (∑ i, x a i ^ 2) ≤ (1/δ + 1)^2 ∧
      ∀ k, imageVec L g α ω x a k = if g a+j = idx k then 1 else 0 := by
    filter_upwards [hgap,((hg.speed.translated j).interior hg.bulk).filter_mono hf] with a ha hb
    exact hx a ha hb
  have hb := h.mono fun _ ha => ha.1
  obtain ⟨y,hy⟩ := window_compact U x g (1/δ+1) hb
  apply hj
  apply ht.blocked y j (hy.bounded hb).1
  apply hg.limit_equation hf hy hb
  · filter_upwards [h] with a ha
    intro i
    rw [ha.2,abs_of_pos (by positivity : (0:ℝ) < 1/δ+1)]
    split <;> simp <;> positivity
  · intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h,((hg.speed.translated i).interior hg.bulk).filter_mono hf] with a ha hi
    obtain ⟨k,hk⟩ := source_inside (g a) i hi
    rw [← hk,read_idx,ha.2,hk]; simp only [add_right_inj]

theorem Target.closest (ht : Target L r α ω u) (hg : Focus L g r)
    (hv : ∀ a, OrthoRows (v a)) (he : ∀ a i, Eig (op L a) (e a i) (v a i)) :
    ∃ i : LabelSeq, Tendsto (fun a => e a (i a) - level L g α ω a) atTop (𝓝 0) := by
  have h (a : ℕ) : ∃ i, ∀ j, |e a i - level L g α ω a| ≤ |e a j - level L g α ω a| := by
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => |e a i - level L g α ω a|) ⟨⟨0,by unfold dim; omega⟩,Finset.mem_univ _⟩
    exact ⟨i,fun j => hi _ (Finset.mem_univ j)⟩
  choose i hi using h
  refine ⟨i, (tendsto_iff_ultrafilter _ _ _).mpr fun U hf => Metric.tendsto_nhds.mpr ?_⟩
  intro δ hd
  by_contra hδ
  have hgap := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hδ)
  apply ht.no_gap hg hv he U hf hd
  filter_upwards [hgap] with a ha
  rw [Real.dist_eq,sub_zero,not_lt] at ha
  exact fun j => ha.trans (hi a j)

end SynchronousBinary.Tsirelson.Band

