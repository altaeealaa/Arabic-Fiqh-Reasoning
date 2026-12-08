-- ============================================================================
-- Record 12: العدد في صلاة الجمعة (مدارك الأحكام، ج٤، ص ٢٧–٢٩)
-- Few-shot Lean 4 formalization (core Lean only, no Mathlib).
-- STATUS: NOT compiled or checked in any Lean environment.
-- No `sorry`, no `admit`, no `axiom`.
-- ============================================================================

namespace Record12

/-! ## 0. المفردات (Vocabulary)

* `G`            : نوع الجماعات (جماعة المصلّين).
* `size g`       : عدد أفراد الجماعة `g` (بمن فيهم الإمام).
* `Leader g`     : الإمام (إمام الصلاة) أحد أفراد `g`           — O1 «الإمام أحدهم».
* `Jumua g`      : الجمعة منعقدة/واجبة على `g` (مطلق الوجوب، دون تحديد عيني أو تخييري).
* `Ayni g`       : الوجوب العيني على `g`                       — SO4.
* `Takhyiri g`   : الوجوب التخييري على `g`                     — SO4.

ملاحظة: الإمام هنا إمام الصلاة المعدود في العدد (O1, H2, H6)، وهو غير
«الإمام أو نائبه» الذي يتناوله N1؛ لذلك يُمثَّل الثاني بقضية مستقلة في §6.
-/

-- ============================================================================
-- 1. محتوى الأخبار والأقوال (تعريفات فقط، دون ادّعاء صحتها)
-- ============================================================================

/-- «الخمسة» المشتملة على الإمام (O1 / SO3 / H2). -/
abbrev Quorum5 {G : Type} (size : G → Nat) (Leader : G → Prop) (g : G) : Prop :=
  5 ≤ size g ∧ Leader g

/-- H1 (صحيحة منصور): دون الخمسة لا جمعة؛ والخمسة فما زاد يُجمَّع.
    [RP-L] ورود «الإمام» في الشق الإيجابي مفترَض (قراءة الخمسة كما في SO3). -/
abbrev H1Content {G : Type} (size : G → Nat) (Leader Jumua : G → Prop) : Prop :=
  (∀ g, size g < 5 → ¬ Jumua g) ∧ (∀ g, 5 ≤ size g → Leader g → Jumua g)

/-- H2 (صحيحة زرارة): لا تكون الجمعة على أقل من خمسة رهط: الإمام وأربعة. -/
abbrev H2Content {G : Type} (size : G → Nat) (Leader Jumua : G → Prop) : Prop :=
  ∀ g, Jumua g → Quorum5 size Leader g

/-- H3 (صحيحة أبي العباس): «أدنى ما يجزي… خمسة أدناه».
    لا يُمثَّل هنا إلا حدّ الأدنى (٥)؛ أما عطف «سبعة» فلا يُمثَّل. -/
abbrev H3Content {G : Type} (size : G → Nat) (Jumua : G → Prop) : Prop :=
  ∀ g, Jumua g → 5 ≤ size g

/-- القراءة الحرفية لـ H5 («ولا تجب على أقل منهم») بنفي مطلق الوجوب دون السبعة. -/
abbrev H5Literal {G : Type} (size : G → Nat) (Jumua : G → Prop) : Prop :=
  ∀ g, size g < 7 → ¬ Jumua g

/-- القول الأول (O1 = SO3): تنعقد الجمعة بالخمسة أحدهم الإمام. -/
abbrev View1 {G : Type} (size : G → Nat) (Leader Jumua : G → Prop) : Prop :=
  ∀ g, Jumua g ↔ Quorum5 size Leader g

/-- القول الثاني (SO1 المتن «وقيل: سبعة» = SO4): سبعة في العيني، خمسة في التخييري.
    [RP-L] شرط `Leader` في الشق التخييري محمول من أخبار الخمسة لا من نص SO4. -/
abbrev View2 {G : Type} (size : G → Nat) (Leader Ayni Takhyiri : G → Prop) : Prop :=
  (∀ g, Ayni g ↔ 7 ≤ size g) ∧
  (∀ g, Takhyiri g → 5 ≤ size g) ∧
  (∀ g, Leader g → 5 ≤ size g → size g < 7 → Takhyiri g)

/-- SO2: اشتراط العدد في صحة الجمعة (يوجد حدّ أدنى ما). -/
abbrev NumberIsCondition {G : Type} (size : G → Nat) (Jumua : G → Prop) : Prop :=
  ∃ k : Nat, ∀ g, Jumua g → k ≤ size g

-- ============================================================================
-- 2. القول الأول: أخبار الخمسة (Res2 ← H1, H2, H3)
-- ============================================================================

/-- حدّ الخمسة الأدنى من H1 وحده. -/
theorem lb_from_H1 {G : Type} {size : G → Nat} {Leader Jumua : G → Prop}
    (h1 : H1Content size Leader Jumua) : ∀ g, Jumua g → 5 ≤ size g := by
  intro g hJ
  by_cases h : 5 ≤ size g
  · exact h
  · exact absurd hJ (h1.1 g (by omega))

/-- حدّ الخمسة الأدنى من H2 وحده. -/
theorem lb_from_H2 {G : Type} {size : G → Nat} {Leader Jumua : G → Prop}
    (h2 : H2Content size Leader Jumua) : ∀ g, Jumua g → 5 ≤ size g :=
  fun g hJ => (h2 g hJ).1

/-- حدّ الخمسة الأدنى من H3 وحده. -/
theorem lb_from_H3 {G : Type} {size : G → Nat} {Jumua : G → Prop}
    (h3 : H3Content size Jumua) : ∀ g, Jumua g → 5 ≤ size g :=
  h3

/-- القول الأول كاملاً (بالإمام) يلزم من H1 (الشق الإيجابي) و H2 (لزوم الإمام). -/
theorem view1_from_H1_H2 {G : Type} {size : G → Nat} {Leader Jumua : G → Prop}
    (h1 : H1Content size Leader Jumua) (h2 : H2Content size Leader Jumua) :
    View1 size Leader Jumua :=
  fun g => ⟨fun hJ => h2 g hJ, fun hQ => h1.2 g hQ.1 hQ.2⟩

/-- T1: فصل المتن عن الحجية كما في Issue8؛ H1 و H2 موصوفان بـ«صحيحة» في النص. -/
theorem T1_View1_from_sahih_reports
    {G : Type} {size : G → Nat} {Leader Jumua : G → Prop}
    {H1Hujja H2Hujja : Prop}
    (h1_sahih : H1Hujja) (h2_sahih : H2Hujja)
    (h1_says : H1Hujja → H1Content size Leader Jumua)
    (h2_says : H2Hujja → H2Content size Leader Jumua) :
    View1 size Leader Jumua :=
  view1_from_H1_H2 (h1_says h1_sahih) (h2_says h2_sahih)

-- ============================================================================
-- 3. القول الثاني: الجمع بين الأخبار (Res3, I1, I2, H1, H5, H6)
-- ============================================================================

/-- T2: القول الثاني من الجمع.
    RECONSTRUCTED (غير منصوص في المقطع):
    [RP-W]  `rp_w`            : الجمعة (في أخبار الخمسة) وجوب من أحد النوعين.
    [RP-H5] `h5_hujja`        : حجية H5 (وُصف بـ«رواية» لا «صحيحة»).
    [RP-J]  `res3_h5_reading` : قراءة «لا تجب على أقل منهم» في H5 نفياً للعيني فقط
                                (مضمون الجمع في Res3 دون نصّ تفصيله). -/
theorem T2_View2_from_jam
    {G : Type} {size : G → Nat} {Leader Jumua Ayni Takhyiri : G → Prop}
    {H1Hujja H5Hujja H6Hujja : Prop}
    -- H1 (صحيحة منصور)
    (h1_sahih : H1Hujja)
    (h1_says : H1Hujja → H1Content size Leader Jumua)
    -- H5 (رواية محمد بن مسلم)
    (h5_hujja : H5Hujja)                                              -- [RP-H5]
    (res3_h5_reading : H5Hujja → ∀ g, size g < 7 → ¬ Ayni g)          -- [RP-J]
    -- H6 (صحيحة زرارة) مع I1 و I2
    (h6_sahih : H6Hujja)
    (i1 : H6Hujja → ∀ g, size g < 5 → ¬ Ayni g ∧ ¬ Takhyiri g)        -- I1
    (i2 : H6Hujja → ∀ g, 7 ≤ size g → Ayni g)                         -- I2
    (rp_w : ∀ g, Jumua g → Ayni g ∨ Takhyiri g) :                     -- [RP-W]
    View2 size Leader Ayni Takhyiri := by
  have h1pos := (h1_says h1_sahih).2
  have hupper := res3_h5_reading h5_hujja
  have hlow := i1 h6_sahih
  have hseven := i2 h6_sahih
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · intro hA
      by_cases h : 7 ≤ size g
      · exact h
      · exact absurd hA (hupper g (by omega))
    · exact hseven g
  · intro g hT
    by_cases h : 5 ≤ size g
    · exact h
    · exact absurd hT (hlow g (by omega)).2
  · intro g hL h5 h7
    rcases rp_w g (h1pos g h5 hL) with hA | hT
    · exact absurd hA (hupper g h7)
    · exact hT

-- ============================================================================
-- 4. Res4: رفع التنافي (clash قبل الجمع، واتساق بعده)
-- ============================================================================

/-- القراءة الواحدة للوجوب: H1 مع القراءة الحرفية لـ H5 وجود جماعة من خمسة
    فيها إمام تُنتج تناقضاً. هذا هو «التنافي» الظاهر قبل الجمع. -/
theorem res4_naive_reading_clash
    {G : Type} {size : G → Nat} {Leader Jumua : G → Prop}
    (h1 : H1Content size Leader Jumua)
    (h5_literal : H5Literal size Jumua)
    (g5 : G) (hs : size g5 = 5) (hl : Leader g5) : False := by
  have h5a : size g5 < 7 := by omega
  have h5b : 5 ≤ size g5 := by omega
  exact h5_literal g5 h5a (h1.2 g5 h5b hl)

namespace Model
-- نموذج عددي: الجماعة = عدد صحيح، والإمام موجود دائماً.
abbrev mSize (n : Nat) : Nat := n
abbrev mLeader (_ : Nat) : Prop := True
abbrev mJumua (n : Nat) : Prop := 5 ≤ n
abbrev mAyni (n : Nat) : Prop := 7 ≤ n
abbrev mTakhyiri (n : Nat) : Prop := 5 ≤ n ∧ n < 7

theorem m_H1 : H1Content mSize mLeader mJumua := by
  refine ⟨?_, ?_⟩
  · intro g h hJ
    have h1 : g < 5 := h
    have h2 : 5 ≤ g := hJ
    omega
  · intro g h _
    exact h

theorem m_H2 : H2Content mSize mLeader mJumua :=
  fun g h => ⟨h, trivial⟩

theorem m_H3 : H3Content mSize mJumua :=
  fun g h => h

theorem m_I1 : ∀ g, mSize g < 5 → ¬ mAyni g ∧ ¬ mTakhyiri g := by
  intro g h
  have h1 : g < 5 := h
  constructor
  · intro hA
    have h2 : 7 ≤ g := hA
    omega
  · intro hT
    have h2 : 5 ≤ g := hT.1
    omega

theorem m_I2 : ∀ g, 7 ≤ mSize g → mAyni g :=
  fun g h => h

theorem m_RPW : ∀ g, mJumua g → mAyni g ∨ mTakhyiri g := by
  intro g h
  have h1 : 5 ≤ g := h
  by_cases h7 : 7 ≤ g
  · exact Or.inl h7
  · exact Or.inr ⟨h1, by omega⟩

theorem m_H5 : ∀ g, mSize g < 7 → ¬ mAyni g := by
  intro g h hA
  have h1 : g < 7 := h
  have h2 : 7 ≤ g := hA
  omega

theorem m_View1 : View1 mSize mLeader mJumua :=
  fun g => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem m_View2 : View2 mSize mLeader mAyni mTakhyiri :=
  ⟨fun g => ⟨fun h => h, fun h => h⟩,
   fun g h => h.1,
   fun g _ h5 h7 => ⟨h5, h7⟩⟩
end Model

/-- بعد الجمع: كل المقدمات المنقولة (محتوى H1–H3، I1، I2، [RP-W]، [RP-J])
    مع القولين معاً قابلة للاجتماع في نموذج واحد، وفيه جماعة من خمسة بإمام. -/
theorem res4_reconciled_premises_consistent :
    ∃ (size : Nat → Nat) (Leader Jumua Ayni Takhyiri : Nat → Prop),
      H1Content size Leader Jumua ∧
      H2Content size Leader Jumua ∧
      H3Content size Jumua ∧
      (∀ g, size g < 5 → ¬ Ayni g ∧ ¬ Takhyiri g) ∧
      (∀ g, 7 ≤ size g → Ayni g) ∧
      (∀ g, Jumua g → Ayni g ∨ Takhyiri g) ∧
      (∀ g, size g < 7 → ¬ Ayni g) ∧
      View1 size Leader Jumua ∧
      View2 size Leader Ayni Takhyiri ∧
      (∃ g, size g = 5 ∧ Leader g) :=
  ⟨Model.mSize, Model.mLeader, Model.mJumua, Model.mAyni, Model.mTakhyiri,
   Model.m_H1, Model.m_H2, Model.m_H3, Model.m_I1, Model.m_I2, Model.m_RPW,
   Model.m_H5, Model.m_View1, Model.m_View2, ⟨5, rfl, trivial⟩⟩

-- ============================================================================
-- 5. SO2 / Ist1 / Q2: القولان متفقان على اشتراط العدد ومختلفان في أقله
-- ============================================================================

theorem view1_number_condition {G : Type} {size : G → Nat} {Leader Jumua : G → Prop}
    (v1 : View1 size Leader Jumua) : NumberIsCondition size Jumua :=
  ⟨5, fun g hJ => ((v1 g).mp hJ).1⟩

theorem view2_number_condition
    {G : Type} {size : G → Nat} {Leader Jumua Ayni Takhyiri : G → Prop}
    (rp_w : ∀ g, Jumua g → Ayni g ∨ Takhyiri g)
    (v2 : View2 size Leader Ayni Takhyiri) : NumberIsCondition size Jumua := by
  refine ⟨5, fun g hJ => ?_⟩
  rcases rp_w g hJ with hA | hT
  · have h7 : 7 ≤ size g := (v2.1 g).mp hA
    omega
  · exact v2.2.1 g hT

/-- [تحليل Crux — خارج مقدمات المصدر] لو قُرئ القول الأول وجوباً عينياً عند
    الخمسة لتعارض مع القول الثاني؛ فموضع الخلاف: عينية الوجوب عند الخمسة والستة.
    المصدر لا ينص على هذه القراءة؛ وهي تحليل لا مقدمة. -/
abbrev View1AsAyni {G : Type} (size : G → Nat) (Leader Ayni : G → Prop) : Prop :=
  ∀ g, Quorum5 size Leader g → Ayni g

theorem crux_ayni_at_five
    {G : Type} {size : G → Nat} {Leader Ayni Takhyiri : G → Prop}
    (v1ayni : View1AsAyni size Leader Ayni)
    (v2 : View2 size Leader Ayni Takhyiri)
    (g5 : G) (hs : size g5 = 5) (hl : Leader g5) : False := by
  have hq : Quorum5 size Leader g5 := ⟨by omega, hl⟩
  have hA : Ayni g5 := v1ayni g5 hq
  have h7 : 7 ≤ size g5 := (v2.1 g5).mp hA
  omega

-- ============================================================================
-- 6. N1: حكم المؤلف على دلالة H6
-- ============================================================================

/-- N1 حكم على الدلالة («كالصريحة») لا استنتاج من محتوى مفصّل؛ يُنقل هنا فرضاً
    مشروطاً بحجية H6، ولا يثبته Lean. -/
theorem N1_H6_no_presence_of_imam_or_deputy
    {H6Hujja ImamOrDeputyPresenceRequired : Prop}
    (h6_sahih : H6Hujja)
    (n1 : H6Hujja → ¬ ImamOrDeputyPresenceRequired) :
    ¬ ImamOrDeputyPresenceRequired :=
  n1 h6_sahih

-- ============================================================================
-- غير ممثَّل عمداً (انظر القسم C): Q1 (المفردات فقط)، JF1 (حكم تفضيلي لا يُشتق)،
-- Ref1 (تكرار للمتن)، Res1 (الآية غير مذكورة)، H4 (لا يلزم لأي اشتقاق).
-- ============================================================================

end Record12
