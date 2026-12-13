import Disclosure.Area
import Mathlib.Analysis.Real.Sqrt

/-!
Area compensation for a nondecreasing curve and its running lower slope.
No assumption that either endpoint of the maximal gap is attained.
-/
noncomputable section
namespace Disclosure

structure Shape (Q m : ℝ → ℝ) : Prop where
  incQ : Increasing Q
  incM : Increasing m
  nonneg : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ m p
  minor : ∀ p, 0 ≤ p → p ≤ 1 → p*m p ≤ Q p
  terminal : Q 1 = m 1
  support : ∀ p s, 0 ≤ p → p ≤ s → s ≤ 1 → Q p-s*m p ≤ Q s-s*m s

variable {Q m F G : ℝ → ℝ}

theorem midpoint_line (hm : Increasing m) {s c : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    2*c*m s + 2*m c*s - 2*c*m c ≤ 2*s*m s := by
  rcases le_total s c with h|h
  · have aux := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm s c hs h hc1))
    linarith only [aux]
  · have aux := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm c s hc h hs1))
    linarith only [aux]

theorem base_area (sh : Shape Q m) (hF : Area Q F) (hG : Area m G)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (l+r)*(G r-G l) ≤ 2*(F r-F l) := by
  let c := (l+r)/2
  have h0 : 0 ≤ c := by dsimp [c]; linarith
  have h1 : c ≤ 1 := by dsimp [c]; linarith
  have he : 2*c*(G r-G l) + 2*m c*(r^2-l^2)/2 + (-2*c*m c)*(r-l)
      ≤ 2*(F r-F l) := by
    apply affine_area (c := 2*c) sh.incQ sh.incM hF hG hl hlr hr (by linarith)
    intro s hls hsr
    have h := midpoint_line sh.incM (hl.trans hls) (hsr.trans hr) h0 h1
    linarith only [h,sh.minor s (hl.trans hls) (hsr.trans hr)]
  dsimp [c] at he
  linarith only [he]

/-- On any enclosing segment the vertical gap at p supplies an additional
triangle of twice-area (q-p)*(Q(p)-p*m(p)), provided q*m(p)=Q(p). -/
theorem raised_area (sh : Shape Q m) (hF : Area Q F) (hG : Area m G)
    {l r p q : ℝ} (hl : 0 ≤ l) (hlp : l ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hr : r ≤ 1) (heq : q*m p = Q p) :
    (l+r)*(G r-G l)+(q-p)*(Q p-p*m p) ≤ 2*(F r-F l) := by
  let c := (l+r)/2
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hp := hl.trans hlp
  have hq1 := hqr.trans hr
  have hline : ∀ s, 0 ≤ s → s ≤ 1 →
      2*c*m s+2*m c*s-2*c*m c ≤ 2*s*m s :=
    fun _ h0 h1 => midpoint_line sh.incM h0 h1 hc hc1
  have normal : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      2*c*(G y-G x)+2*m c*(y^2-x^2)/2+(-2*c*m c)*(y-x) ≤ 2*(F y-F x) := by
    intro x y hx hxy hy
    apply affine_area (c := 2*c) sh.incQ sh.incM hF hG hx hxy hy (by linarith)
    intro s hs hsr
    have h0 := hx.trans hs
    have h1 := hsr.trans hy
    linarith only [hline s h0 h1, sh.minor s h0 h1]
  have middle :
      2*c*(G q-G p)+(2*m c-2*m p)*(q^2-p^2)/2+
      (2*Q p-2*c*m c)*(q-p) ≤ 2*(F q-F p) := by
    apply affine_area (c := 2*c) sh.incQ sh.incM hF hG hp hpq hq1 (by linarith)
    intro s hs hsr
    have h1 := hsr.trans hq1
    linarith only [hline s (hp.trans hs) h1, sh.support p s hp hs h1]
  have first := normal l p hl hlp (hpq.trans hq1)
  have last := normal q r (hp.trans hpq) hqr hr
  have cancel := congrArg (fun x : ℝ => (q-p)*x) heq
  dsimp [c] at first middle last
  change (q-p)*(q*m p) = (q-p)*Q p at cancel
  linarith only [first,middle,last,cancel]

/-- The scalar compensation: sum the whole-interval and cut estimates
separately. No division by a zero slope is needed here. -/
theorem compensation {e U h d p q : ℝ} (hu : 0 ≤ U) (hd : 0 ≤ d)
    (hpq : p ≤ q) (hq : q ≤ 1) (hdU : d ≤ U) (he : d = (q-p)*h)
    (hall : (q-p)*d ≤ e)
    (hcut : (q-p)*d+(1-p)*(h-U) ≤ e) :
    d^2 ≤ U*e := by
  have hda := mul_nonneg (sub_nonneg.mpr hpq) hd
  have hid : h*((q-p)*d) = d^2 := by
    calc
      h*((q-p)*d) = ((q-p)*h)*d := by ring
      _ = d^2 := by rw [← he]; ring
  rcases le_total h U with hl|hl
  · exact hid.symm.le.trans ((mul_le_mul_of_nonneg_right hl hda).trans
      (mul_le_mul_of_nonneg_left hall hu))
  · have hx : (q-p)*d ≤ U*(1-p) := by
      have x := mul_le_mul_of_nonneg_left hdU (sub_nonneg.mpr hpq)
      have y := mul_le_mul_of_nonneg_left (show q-p ≤ 1-p by linarith) hu
      linarith only [x,y]
    have hm := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl)
    have hc := mul_le_mul_of_nonneg_left hcut hu
    linarith only [hid,hm,hc]

/-- For each p, twice mean times U is at least U² plus the squared gap. -/
theorem point_geometry (sh : Shape Q m) (hF : Area Q F) (hG : Area m G)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (Q p-p*m p)^2 ≤ (G 1-G 0)*(2*(F 1-F 0)-(G 1-G 0)) ∧
    Q p-p*m p ≤ G 1-G 0 := by
  have h0 := sh.nonneg 0 le_rfl zero_le_one
  have hm := sh.nonneg p hp hp1
  have hu : 0 ≤ G 1-G 0 := by
    linarith only [h0,(hG 0 1 le_rfl zero_le_one le_rfl).1]
  have hd : 0 ≤ Q p-p*m p := sub_nonneg.mpr (sh.minor p hp hp1)
  have cap : Q p ≤ m p := by
    linarith only [sh.support p 1 hp hp1 le_rfl,sh.terminal]
  have htail := (hG p 1 hp hp1 le_rfl).1
  have hinit : 0 ≤ G p-G 0 := by
    linarith only [(hG 0 p le_rfl hp hp1).1,mul_nonneg hp h0]
  have hdu : Q p-p*m p ≤ G 1-G 0 := by linarith only [cap,htail,hinit]
  refine ⟨?_,hdu⟩
  rcases eq_or_lt_of_le hm with hz|hz
  · have he : Q p-p*m p = 0 := by
      rw [← hz] at cap hd ⊢
      linarith
    have hbase := base_area sh hF hG (l := 0) (r := 1) le_rfl zero_le_one le_rfl
    rw [he,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hu (by linarith only [hbase])
  · let q := Q p/m p
    have hpq : p ≤ q := (le_div_iff₀ hz).2 (sh.minor p hp hp1)
    have hq : q ≤ 1 := (div_le_iff₀ hz).2 (by simpa using cap)
    have heq : q*m p = Q p := div_mul_cancel₀ _ hz.ne'
    have allSeg := raised_area sh hF hG (l := 0) (r := 1) le_rfl hp hpq hq le_rfl heq
    have leftSeg := base_area sh hF hG (l := 0) (r := p) le_rfl hp hp1
    have rightSeg := raised_area sh hF hG (l := p) (r := 1) hp le_rfl hpq hq le_rfl heq
    apply compensation (h := m p) hu hd hpq hq hdu
    · linarith only [heq]
    · linarith only [allSeg]
    · linarith only [leftSeg,rightSeg,htail]

/-- Closed-form optimization, including a zero-mean envelope. -/
theorem sharp_scalar {d W U : ℝ} (hu : 0 ≤ U) (hw : 0 ≤ W) (hdu : d ≤ U)
    (he : d^2 ≤ U*(2*W-U)) :
    U+d ≤ (1+Real.sqrt 2)*W := by
  have hs := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  rcases eq_or_lt_of_le hu with hz|hz
  · have hsw := mul_nonneg hs hw
    linarith only [hz,hdu,hw,hsw]
  · have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+Real.sqrt 2 by linarith)
    have h2 := mul_nonneg (show 0 ≤ 1+Real.sqrt 2 by linarith)
      (sq_nonneg (d-(Real.sqrt 2-1)*U))
    have h3 := congrArg (fun x : ℝ => x*((Real.sqrt 2-1)*U^2-2*d*U)) hs2
    change Real.sqrt 2 ^ 2 * ((Real.sqrt 2-1)*U^2-2*d*U) =
      2*((Real.sqrt 2-1)*U^2-2*d*U) at h3
    apply le_of_mul_le_mul_left _ hz
    linarith only [h1,h2,h3]

end Disclosure
