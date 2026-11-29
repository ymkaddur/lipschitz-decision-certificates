import Mathlib

/-! Bounds on contrasts suffice to recover a winner from a restricted head. -/

namespace HeadSelection

/-- Preparation may keep only an upper bound on an anchor contrast for a group.
The residual and the reference errors can each be charged separately. -/
theorem contrast_bound {scale anchor bound residual budget observed competitor winner er₁ er₂ : ℝ}
    (hs : 0 ≤ scale) (ha : anchor ≤ bound) (hr : residual ≤ budget)
    (he₁ : er₁ ≤ observed) (he₂ : -er₂ ≤ competitor)
    (h : winner = scale * anchor + residual + er₁ - er₂) :
    winner ≤ scale * bound + budget + observed + competitor := by
  have hscale := mul_le_mul_of_nonneg_left ha hs
  linarith

/-- Exact product bound for a row contrast in a real inner product space. -/
theorem residual_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f e : V} {rowNorm errorNorm : ℝ} (hf : ‖f‖ ≤ rowNorm) (he : ‖e‖ ≤ errorNorm) :
    inner ℝ f e ≤ rowNorm * errorNorm := by
  calc
    inner ℝ f e ≤ ‖f‖ * ‖e‖ := real_inner_le_norm f e
    _ ≤ rowNorm * errorNorm := mul_le_mul hf he (norm_nonneg e) (le_trans (norm_nonneg f) hf)

/-- A strict margin against an anchor survives any certified change that fits its budget. -/
theorem strict_skip_of_residual {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f a e : V} {scale cap rowNorm errorNorm : ℝ} (hs : 0 ≤ scale)
    (ha : inner ℝ f a ≤ cap) (hf : ‖f‖ ≤ rowNorm) (he : ‖e‖ ≤ errorNorm)
    (hcut : scale * cap + rowNorm * errorNorm < 0) : inner ℝ f (scale • a + e) < 0 := by
  rw [inner_add_right, real_inner_smul_right]
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left ha hs)
    (residual_bound hf he)) hcut

/-- Comparing only survivors, with the original tie order, returns the full-head winner. -/
theorem restore_rank {ι : Type*} [LinearOrder ι] (score : ι → ℝ) (alive : ι → Prop)
    {witness winner : ι} (hw : alive witness)
    (hj : ∀ i, alive i → score i < score winner ∨ score i = score winner ∧ winner ≤ i)
    (hskip : ∀ i, ¬ alive i → score i < score witness) :
    ∀ i, score i < score winner ∨ score i = score winner ∧ winner ≤ i := by
  classical
  intro i
  by_cases hi : alive i
  · exact hj i hi
  · have hbase : score witness ≤ score winner := by
      rcases hj witness hw with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    exact Or.inl (lt_of_lt_of_le (hskip i hi) hbase)

/-- An arbitrary producer error common to the complete head disappears from contrasts. -/
theorem common_offset (first second offset : ℝ) :
    first + offset - (second + offset) = first - second := by ring

/-- A uniform one-sided error on contrasts, rather than on coordinates, preserves strict order. -/
theorem directed_margin {a b errA errB radius : ℝ}
    (hmargin : radius < a - b) (herr : errB - errA ≤ radius) : b + errB < a + errA := by
  linarith

/-- Shared shifts and interval-calibrated errors compose as a single error difference. -/
theorem composed_directed_margin {a b errA errB adjA adjB u v : ℝ}
    (hmargin : u + v < a - b) (herr : errB - errA ≤ u) (hadj : adjB - adjA ≤ v) :
    b + errB + adjB < a + errA + adjA := by linarith

/-- Optimizing the residual divided by the anchor scale is an inverse-scale projection. -/
theorem inverse_scale_square {q dot constant : ℝ} (hq : 0 < q) (x : ℝ) :
    constant - dot ^ 2 / q ≤ constant - 2 * dot * x + q * x ^ 2 := by
  have h : 0 ≤ q * (x - dot / q) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
  have heq : (constant - 2 * dot * x + q * x ^ 2) - (constant - dot ^ 2 / q) =
      q * (x - dot / q) ^ 2 := by
    field_simp [ne_of_gt hq]
    ring
  linarith

/-- Positive combinations of two anchors with the same strict winner are still protected. -/
theorem common_winner_cone {d₀ d₁ a b : ℝ} (h₀ : d₀ < 0) (h₁ : d₁ < 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a + b > 0) : a * d₀ + b * d₁ < 0 := by
  by_cases hp : 0 < a
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp h₀)
      (mul_nonpos_of_nonneg_of_nonpos hb h₁.le)
  · have hq : 0 < b := by linarith [le_of_not_gt hp]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha h₀.le)
      (mul_neg_of_pos_of_neg hq h₁)

/-- Preserving the anchor while ignoring a future orthogonal coordinate can reverse a winner. -/
theorem forgotten_coordinate_flip :
    (1 : ℝ) * 1 + 0 * 0 > 0 ∧ (1 : ℝ) * 1 + (-2) * 1 < 0 := by norm_num

end HeadSelection
