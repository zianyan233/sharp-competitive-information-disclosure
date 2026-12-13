import Disclosure.Envelope

/-!
One posterior cell. The input data are conditional masses, conditional
utility totals, and the two no-gain tests derived from the measurable
deviations in the paper. No uncountable intersection of null sets is needed.
-/
noncomputable section
namespace Disclosure

/-- The cutoff utility bounds on both groups imply the covariance sign. -/
theorem split_covariance {b hi lo z : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hh : b*z ≤ hi) (hl : lo ≤ (1-b)*z) :
    b*(hi+lo) ≤ hi := by
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb1),
    mul_le_mul_of_nonneg_left hl hb0]

structure Cell (K : Quantiles) where
  x : ℝ
  y : ℝ
  b : ℝ
  hi : ℝ
  lo : ℝ
  win : ℝ → ℝ
  x0 : 0 < x
  xy : x ≤ y
  y1 : y ≤ 1
  b0 : 0 < b
  b1 : b ≤ 1
  mass : b*y ≤ x
  positive : 0 < hi+lo
  /-- Monotonicity of utility on the two quality groups. -/
  cov : b*(hi+lo) ≤ hi
  win0 : ∀ z, 0 ≤ z → z ≤ 1 → 0 ≤ win z
  strictCDF : ∀ z, 0 ≤ z → z ≤ 1 → K.left z ≤ win z
  larger : ∀ t z, 0 ≤ t → t < z → z ≤ 1 → K.H t ≤ win z
  /-- Marked payoff only. First the upper group itself, then the countable
  list of rational posteriors strictly above x and below y. -/
  noGain : ∀ θ z : ℝ, 0 ≤ θ → θ ≤ 1 →
    ((θ = 0 ∧ z = y) ∨ (x < z ∧ z < y ∧ ∃ q : ℚ, z = (q:ℝ) ∧
      θ = b*(y-z)/(b*(y-z)+(z-x)))) →
    b*y+θ*(x-b*y) = (b+θ*(1-b))*z →
    (hi+θ*lo)*win z ≤ (hi+lo)*win x

namespace Cell
variable {K : Quantiles} (c : Cell K)

theorem win_x : 0 ≤ c.win c.x := c.win0 _ c.x0.le (c.xy.trans c.y1)

theorem mark {θ z : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hz : ((θ = 0 ∧ z = c.y) ∨
      (c.x < z ∧ z < c.y ∧ ∃ q : ℚ, z = (q:ℝ) ∧
        θ = c.b*(c.y-z)/(c.b*(c.y-z)+(z-c.x)))))
    (he : c.b*c.y+θ*(c.x-c.b*c.y) = (c.b+θ*(1-c.b))*z) :
    (c.b+θ*(1-c.b))*c.win z ≤ c.win c.x := by
  have hwin : 0 ≤ c.win z := by
    rcases hz with h|h
    · rw [h.2]
      exact c.win0 _ (c.x0.le.trans c.xy) c.y1
    · exact c.win0 _ (c.x0.trans h.1).le (h.2.1.le.trans c.y1)
  have hcov : (c.hi+c.lo)*(c.b+θ*(1-c.b)) ≤ c.hi+θ*c.lo := by
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr c.cov)]
  apply le_of_mul_le_mul_left _ c.positive
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcov hwin).trans (c.noGain θ z h0 h1 hz he)

theorem first : c.b*c.win c.y ≤ c.win c.x := by
  have hh := c.mark (θ:=0) (z:=c.y) le_rfl zero_le_one
    (Or.inl ⟨rfl,rfl⟩) (by ring)
  simpa using hh

/-- Dilution is feasible even if z is below the upper group's cutoff.
Only the total signed shortfall of the low group matters. -/
theorem dilute (z : ℚ) (hxz : c.x < (z:ℝ)) (hzy : (z:ℝ) < c.y) :
    (c.b*c.y)*c.win (z:ℝ) ≤ (z:ℝ)*c.win c.x := by
  let a := c.b*(c.y-(z:ℝ))
  let d := a+((z:ℝ)-c.x)
  let θ := a/d
  have ha : 0 < a := mul_pos c.b0 (sub_pos.mpr hzy)
  have hd : 0 < d := add_pos ha (sub_pos.mpr hxz)
  have hθ : 0 ≤ θ := (div_pos ha hd).le
  have hθ1 : θ ≤ 1 := (div_le_iff₀ hd).2 (by dsimp [d]; linarith)
  have id : θ*d=a := div_mul_cancel₀ _ hd.ne'
  have he : c.b*c.y+θ*(c.x-c.b*c.y) = (c.b+θ*(1-c.b))*(z:ℝ) := by
    change θ*(c.b*(c.y-(z:ℝ))+((z:ℝ)-c.x)) = c.b*(c.y-(z:ℝ)) at id
    linarith only [id]
  have hmk := c.mark hθ hθ1 (Or.inr ⟨hxz,hzy,z,rfl,rfl⟩) he
  have hz := (c.x0.trans hxz).le
  have hw := c.win0 _ hz (hzy.le.trans c.y1)
  have hm : c.b*c.y ≤ (c.b+θ*(1-c.b))*(z:ℝ) := by
    linarith only [he,mul_nonneg hθ (sub_nonneg.mpr c.mass)]
  linarith only [mul_le_mul_of_nonneg_left hmk hz,mul_le_mul_of_nonneg_right hm hw]

theorem rational_limit {t y D E : ℝ} (ht : t < y) (he : 0 ≤ E)
    (h : ∀ z : ℚ, t < (z:ℝ) → (z:ℝ) < y → D ≤ (z:ℝ)*E) :
    D ≤ t*E := by
  rcases eq_or_lt_of_le he with h0|h0
  · obtain ⟨z,hz,hz'⟩ := exists_rat_btwn ht
    simpa [← h0] using h z hz hz'
  by_contra hn
  have ht' := (lt_div_iff₀ h0).2 (lt_of_not_ge hn)
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (lt_min ht ht')
  exact (not_le_of_gt ((lt_div_iff₀ h0).mp (lt_min_iff.mp hz').2))
    (h z hz (lt_min_iff.mp hz').1)

theorem threshold {t : ℝ} (hxt : c.x ≤ t) (ht : t ≤ 1) (hH : 0 < K.H t) :
    c.b*(c.y-K.cut) ≤ c.win c.x*(t/K.H t) := by
  have ht0 := c.x0.le.trans hxt
  rcases le_or_gt c.y t with hyt|hty
  · have hs := K.slope (c.x0.le.trans c.xy) hyt ht hH
    have hl := c.strictCDF c.y (c.x0.le.trans c.xy) c.y1
    have h0 := div_nonneg ht0 hH.le
    have h1 := (mul_le_mul_of_nonneg_left hl c.b0.le).trans c.first
    linarith only [mul_le_mul_of_nonneg_left hs c.b0.le,
      mul_le_mul_of_nonneg_right h1 h0]
  · have hlim : (c.b*c.y)*K.H t ≤ t*c.win c.x := by
      apply rational_limit hty c.win_x
      intro z htz hzy
      have hge := c.larger t (z:ℝ) ht0 htz (hzy.le.trans c.y1)
      exact (mul_le_mul_of_nonneg_left hge (mul_nonneg c.b0.le (c.x0.le.trans c.xy))).trans
        (c.dilute z (hxt.trans_lt htz) hzy)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hH).2
    linarith only [hlim, mul_nonneg (mul_nonneg c.b0.le K.cut_nonneg) hH.le]

theorem charge : c.b*(c.y-K.cut) ≤ c.win c.x*K.C c.x := by
  rcases eq_or_lt_of_le c.win_x with hz|hz
  · have hh := c.threshold (c.xy.trans c.y1) le_rfl (by rw [K.top]; norm_num)
    simpa [← hz] using hh
  rw [mul_comm (c.win c.x)]
  apply (div_le_iff₀ hz).mp
  apply le_csInf (K.price_exists (c.xy.trans c.y1))
  rintro v ⟨t,hxt,ht,hH,rfl⟩
  apply (div_le_iff₀ hz).2
  rw [mul_comm (t/K.H t)]
  exact c.threshold hxt ht hH

end Cell

/-- Include score-zero and no-upper-mass cases without dividing by zero. -/
inductive Charged (K : Quantiles) : ℝ → ℝ → Prop where
  | empty (v : ℝ) (h : 0 ≤ v) : Charged K 0 v
  | active (c : Cell K) : Charged K (c.b*(c.y-K.cut)) (c.win c.x*K.C c.x)

theorem charged_le {K : Quantiles} {u v : ℝ} (h : Charged K u v) : u ≤ v := by
  cases h with
  | empty _ hv => exact hv
  | active c => exact c.charge

end Disclosure
