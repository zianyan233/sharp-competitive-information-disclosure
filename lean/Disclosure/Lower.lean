import Disclosure.Area
import Mathlib.Analysis.Real.Sqrt

/-!
Algebraic part of the lower example. n=j+1. The reparametrization s=L*u^j
makes the base sender's win curve u^(j+1). The chord proof is by induction;
it requires neither real exponents nor differentiability.
-/
noncomputable section
namespace Disclosure

theorem pow_compare {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (j : ℕ) :
    t^j ≤ u^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact mul_le_mul ih htu ht (pow_nonneg (ht.trans htu) _)

theorem power_chord {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1) (j : ℕ) :
    (1-t^j)*u^(j+1)+(t^j-t^(j+1)) ≤ (1-t^(j+1))*u^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 := mul_le_mul_of_nonneg_left ih (mul_nonneg ht (ht.trans htu))
    have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (htu.trans hu))
      (sub_nonneg.mpr hu)) (sub_nonneg.mpr (pow_compare ht htu (j+1)))
    simp only [pow_succ] at h0 h1 ⊢
    linarith only [h0,h1]

theorem base_majorant {t u L e : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1)
    (j : ℕ) (hA : t^(j+1) < 1) (hL : 0 ≤ L) (he : e < L)
    (id : (1-t^(j+1))*e = L*(t^j-t^(j+1))) :
    u^(j+1) ≤ (L*u^j-e)/(L-e) := by
  apply (le_div_iff₀ (sub_pos.mpr he)).2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hA)
  have h := mul_le_mul_of_nonneg_left (power_chord ht htu hu j) hL
  have hmul := congrArg (fun x : ℝ => x*(1-u^(j+1))) id
  change (1-t^(j+1))*e*(1-u^(j+1))=L*(t^j-t^(j+1))*(1-u^(j+1)) at hmul
  linarith only [h,hmul]

theorem floor_majorant {e d c s : ℝ} (he : e ≤ d) (hd : d < c)
    (hs : e ≤ s) (hsc : s ≤ c) :
    max 0 ((s-d)/(c-d)) ≤ (s-e)/(c-e) := by
  have hd0 := sub_pos.mpr hd
  have he0 := sub_pos.mpr (he.trans_lt hd)
  apply max_le
  · exact div_nonneg (sub_nonneg.mpr hs) he0.le
  · apply (div_le_div_iff₀ hd0 he0).2
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hsc)]

/-- All three posterior ranges of the base sender. The input bounds on
the two nontrivial ranges are the exact opponent-CDF calculation, not
the desired affine bound. The joining point may be included on both sides. -/
theorem global_base {t L e d c s w : ℝ} (ht : 0 ≤ t)
    (j : ℕ) (hA : t^(j+1) < 1) (hL : 0 ≤ L) (he : e < L)
    (id : (1-t^(j+1))*e = L*(t^j-t^(j+1)))
    (hed : e ≤ d) (hdc : d < c) (hs : e ≤ s) (hw : w ≤ 1)
    (low : s ≤ c → w ≤ ((c-e)/(L-e))*max 0 ((s-d)/(c-d)))
    (middle : c ≤ s → s ≤ L → ∃ u : ℝ, t ≤ u ∧ u ≤ 1 ∧ s = L*u^j ∧ w ≤ u^(j+1)) :
    w ≤ (s-e)/(L-e) := by
  have hec := sub_pos.mpr (hed.trans_lt hdc)
  have hel := sub_pos.mpr he
  rcases le_or_gt s c with h|h
  · calc
      w ≤ ((c-e)/(L-e))*max 0 ((s-d)/(c-d)) := low h
      _ ≤ ((c-e)/(L-e))*((s-e)/(c-e)) :=
        mul_le_mul_of_nonneg_left (floor_majorant hed hdc hs h) (div_nonneg hec.le hel.le)
      _ = (s-e)/(L-e) := by
        rw [mul_comm ((c-e)/(L-e)),← mul_div_assoc,div_mul_cancel₀ _ hec.ne']
  rcases le_or_gt s L with hsl|hsl
  · obtain ⟨u,htu,hu,heq,hmid⟩ := middle h.le hsl
    rw [heq]
    exact hmid.trans (base_majorant ht htu hu j hA hL he id)
  · apply hw.trans
    apply (le_div_iff₀ hel).2
    linarith only [hsl]

/-- Turn a pointwise affine payoff bound on the support into a no-gain
certificate, given monotonicity and the mean-preserving line identity. -/
theorem affine_certificate {Ω : Type*} (avg : (Ω → ℝ) → ℝ) (havg : Monotone avg)
    (score win : Ω → ℝ) {L e c : ℝ}
    (bound : ∀ ω, win ω ≤ (score ω-e)/(L-e))
    (calibration : avg (fun ω => (score ω-e)/(L-e)) = (c-e)/(L-e)) :
    avg win ≤ (c-e)/(L-e) :=
  (havg (show win ≤ (fun ω => (score ω-e)/(L-e)) from bound)).trans_eq calibration

theorem optimal_ratio :
    2*(1+(Real.sqrt 2-1))/(1+(Real.sqrt 2-1)^2) = 1+Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : 0 < 1+(Real.sqrt 2-1)^2 := by linarith only [sq_nonneg (Real.sqrt 2-1)]
  apply (div_eq_iff h0.ne').2
  have h3 := congrArg (fun x : ℝ => x*(Real.sqrt 2-1)) h2
  change Real.sqrt 2 ^ 2 * (Real.sqrt 2-1) = 2*(Real.sqrt 2-1) at h3
  linarith only [h3]

end Disclosure
