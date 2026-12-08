-- ============================================================================
-- Experiment 2 — Stage 2: Few-Shot Formalization of Record 12 in Lean 4 Core
-- Source: Madārik al-Aḥkām fī Sharḥ Sharāʾiʿ al-Islām, Vol. 4, pp. 27–29
-- Issue: صلاة الجمعة — الشرط الثاني: العدد (خمسة أو سبعة)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Shared Core Definitions (Pure Lean 4 Core — no external imports)
-- ----------------------------------------------------------------------------

-- I1: تعريف «مطلق الوجوب المتناول للعيني والتخييري»
def MutlaqWajib (WajibAyni WajibTakhyiri : Nat → Prop) (n : Nat) : Prop :=
  WajibAyni n ∨ WajibTakhyiri n

-- O1 / SO3: مضمون القول الأول (خمسة نفر أحدهم الإمام: انعقاد الجمعة بخمسة فما زاد، وانتفاؤها بأقل، وكون الإمام أحدهم)
def PositionFive (ValidFriday : Nat → Prop) (ImamOneOfFive : Prop) : Prop :=
  (∀ n : Nat, 5 ≤ n → ValidFriday n) ∧
  (∀ n : Nat, n < 5 → ¬ ValidFriday n) ∧
  ImamOneOfFive

-- SO4: مضمون القول الثاني (سبعة في الوجوب العيني، وخمسة في الوجوب التخييري، وانتفاء مطلق الوجوب بأقل من خمسة)
def PositionSevenAndFive (WajibAyni WajibTakhyiri : Nat → Prop) : Prop :=
  (∀ n : Nat, 7 ≤ n → WajibAyni n) ∧
  (∀ n : Nat, n < 7 → ¬ WajibAyni n) ∧
  (∀ n : Nat, 5 ≤ n → n < 7 → WajibTakhyiri n) ∧
  (∀ n : Nat, n < 5 → ¬ MutlaqWajib WajibAyni WajibTakhyiri n)


-- ============================================================================
-- Section 1: Issue Framing, Matn Layer, and Consensus Base (O1, SO1, JF1, SO2, Q1)
-- ============================================================================

section Record12_Framing

variable {ValidFriday : Nat → Prop}

-- SO2: لا خلاف بين علماء الإسلام في اشتراط العدد في صحة الجمعة
variable {NoDisputeOnCountCondition : Prop}
variable {CountConditionRequired    : Prop}

-- Q1: وإنما الخلاف في أقله، وللأصحاب فيه قولان
variable {DisputeOnMinimum     : Prop}
variable {Opinion1_Five        : Prop}
variable {Opinion2_SevenAndFive : Prop}

-- O1, SO1, JF1: طبقة المتن (شرائع الإسلام للمحقق الحلي)
variable {Matn_O1_FiveWithImam  : Prop}
variable {Matn_SO1_Seven        : Prop}
variable {Matn_JF1_FirstIsAshbah : Prop}

theorem Theorem0_IssueFraming
    -- SO2: اتفاق علماء الإسلام على أصل اشتراط العدد في صحة الجمعة
    (h_so2 : NoDisputeOnCountCondition)
    (so2_to_condition : NoDisputeOnCountCondition → CountConditionRequired)
    -- [مقدمة ضمنية مُعاد بناؤها]: اشتراط العدد في الصحة يعني وجود حد أدنى موجب لا تصح الجمعة بدونه
    (implicit_condition_gives_min :
      CountConditionRequired → ∃ k : Nat, 1 ≤ k ∧ ∀ n : Nat, n < k → ¬ ValidFriday n)
    -- Q1: تحديد محل النزاع في أقل العدد وحصر أقوال الأصحاب في قولين
    (h_q1 : DisputeOnMinimum)
    (q1_two_opinions : DisputeOnMinimum → Opinion1_Five ∨ Opinion2_SevenAndFive) :
    (∃ k : Nat, 1 ≤ k ∧ ∀ n : Nat, n < k → ¬ ValidFriday n) ∧
    (Opinion1_Five ∨ Opinion2_SevenAndFive) := by
  have h_cond : CountConditionRequired := so2_to_condition h_so2
  have h_min : ∃ k : Nat, 1 ≤ k ∧ ∀ n : Nat, n < k → ¬ ValidFriday n :=
    implicit_condition_gives_min h_cond
  have h_two : Opinion1_Five ∨ Opinion2_SevenAndFive := q1_two_opinions h_q1
  exact ⟨h_min, h_two⟩

end Record12_Framing


-- ============================================================================
-- Section 2: First Juristic Opinion — Minimum Is Five (SO3, Res1, Res2, M1–M3, H1–H3)
-- Annotated Dependencies: SO3 ← AND(Res1, Res2); Res2 ← AND(H1, H2, H3)
-- ============================================================================

section Record12_Opinion1_Five

variable {Hadith : Type}
variable {h1 h2 h3 : Hadith}
variable {Says  : Hadith → Prop} -- متن الرواية
variable {Hujja : Hadith → Prop} -- حجية الرواية سنداً (صحيحة)

variable {ValidFriday   : Nat → Prop}
variable {ImamOneOfFive : Prop}

-- Res1: الاقتصار في تقييد الآية الشريفة على موضع الوفاق
variable {QuranicVerseEstablishesFriday : Prop}
variable {AgreedRestrictionIsFive       : Prop}
variable {NoRestrictionAboveFive        : Prop}

theorem Theorem1_SO3_OpinionFive
    -- [Res1]: الاقتصار في تقييد الآية الشريفة على موضع الوفاق
    -- [مقدمة ضمنية مُعاد بناؤها 1]: دلالة الآية الشريفة على مشروعية الجمعة بإطلاقها
    (implicit_verse_general : QuranicVerseEstablishesFriday)
    -- [مقدمة ضمنية مُعاد بناؤها 2]: كون الخمسة موضع الوفاق في التقييد
    (implicit_agreed_five   : AgreedRestrictionIsFive)
    -- [قاعدة أصولية مُستخلصة من Res1]: الاقتصار في تقييد الآية على موضع الوفاق ينفي التقييد بما زاد عليه
    (res1_rule :
      QuranicVerseEstablishesFriday → AgreedRestrictionIsFive → NoRestrictionAboveFive)
    (res1_to_valid :
      NoRestrictionAboveFive → ∀ n : Nat, 5 ≤ n → ValidFriday n)

    -- [M1, H1]: صحيحة منصور عن أبي عبد الله (ع)
    (h1_says    : Says h1)
    (m1_sahih   : Says h1 → Hujja h1)
    (h1_content :
      Hujja h1 → (∀ n : Nat, 5 ≤ n → ValidFriday n) ∧ (∀ n : Nat, n < 5 → ¬ ValidFriday n))

    -- [M2, H2]: صحيحة زرارة عن أبي جعفر (ع)
    (h2_says    : Says h2)
    (m2_sahih   : Says h2 → Hujja h2)
    (h2_content :
      Hujja h2 → (∀ n : Nat, n < 5 → ¬ ValidFriday n) ∧ ImamOneOfFive)

    -- [M3, H3]: صحيحة أبي العباس عن أبي عبد الله (ع)
    (h3_says    : Says h3)
    (m3_sahih   : Says h3 → Hujja h3)
    (h3_content : Hujja h3 → ValidFriday 5) :

    -- SO3: ثبوت نفي التقييد فوق الخمسة (Res1) ومضمون القول الأول (خمسة نفر أحدهم الإمام) عبر AND(Res1, Res2)
    NoRestrictionAboveFive ∧ PositionFive ValidFriday ImamOneOfFive := by

  -- 1. مسار Res1: تقييد الآية الشريفة بموضع الوفاق فقط
  have h_res1 : NoRestrictionAboveFive :=
    res1_rule implicit_verse_general implicit_agreed_five
  have h_valid_from_res1 : ∀ n : Nat, 5 ≤ n → ValidFriday n :=
    res1_to_valid h_res1

  -- 2. مسار Res2 عبر AND(H1, H2, H3) مع فصل المتن (Says) عن الحجية (Hujja)
  have h1_hujja : Hujja h1 := m1_sahih h1_says
  have h2_hujja : Hujja h2 := m2_sahih h2_says
  have h3_hujja : Hujja h3 := m3_sahih h3_says

  have h1_res := h1_content h1_hujja
  have h2_res := h2_content h2_hujja
  have h3_res : ValidFriday 5 := h3_content h3_hujja

  -- تجميع مقتضى الأخبار الثلاثة (Res2)
  have h_res2 : PositionFive ValidFriday ImamOneOfFive ∧ ValidFriday 5 :=
    ⟨⟨h1_res.1, h2_res.1, h2_res.2⟩, h3_res⟩

  -- 3. نتيجة SO3 من AND(Res1, Res2)
  exact ⟨h_res1, h_res2.1⟩

end Record12_Opinion1_Five


-- ============================================================================
-- Section 3: Second Juristic Opinion, Reconciliation, and Lifting Clash
-- (SO4, Res3, M4–M6, H4–H6, I1, C1)
-- Annotated Dependencies:
--   Res3 ← AND(H1, H2, H3, H4, H5, H6)
--   SO4  ← Res3
--   I1   ← AND(SO4, H6)
--   C1   ← AND(Res3, I1)
-- ============================================================================

section Record12_Opinion2_Reconciliation

variable {Hadith : Type}
variable {h1 h2 h3 h4 h5 h6 : Hadith}
variable {Says  : Hadith → Prop}
variable {Hujja : Hadith → Prop}

variable {WajibAyni     : Nat → Prop} -- الوجوب العيني
variable {WajibTakhyiri : Nat → Prop} -- الوجوب التخييري

variable {FiveThresholdCorpus  : Prop} -- طائفة أخبار اعتبار الخمسة (H1–H3)
variable {SevenThresholdCorpus : Prop} -- طائفة أخبار اعتبار السبعة (H4–H6)

theorem Theorem2_SO4_I1_C1
    -- [M1–M3, H1–H3]: طائفة أخبار الخمسة
    (h1_says : Says h1) (m1_sahih : Says h1 → Hujja h1)
    (h2_says : Says h2) (m2_sahih : Says h2 → Hujja h2)
    (h3_says : Says h3) (m3_sahih : Says h3 → Hujja h3)
    (corpus_five : Hujja h1 ∧ Hujja h2 ∧ Hujja h3 → FiveThresholdCorpus)

    -- [M4–M6, H4–H6]: طائفة أخبار السبعة
    -- ملاحظة: M4 و M6 موصوفتان بالصحة في النص، بينما M5 أُوردت بعنوان «رواية محمد بن مسلم» واستند إليها أصحاب القول الثاني
    (h4_says : Says h4) (m4_sahih : Says h4 → Hujja h4)
    (h5_says : Says h5) (m5_relied : Says h5 → Hujja h5)
    (h6_says : Says h6) (m6_sahih : Says h6 → Hujja h6)
    (corpus_seven : Hujja h4 ∧ Hujja h5 ∧ Hujja h6 → SevenThresholdCorpus)

    -- [Res3 → SO4]: الجمع الدلالي بين طائفتي الأخبار (مقدمة أصولية مُعاد بناؤها لقاعدة الجمع بين الأخبار)
    (res3_reconciliation :
      FiveThresholdCorpus ∧ SevenThresholdCorpus →
      PositionSevenAndFive WajibAyni WajibTakhyiri)

    -- [مضمون H6 المصاحب للتعليل I1]: تضمّن صحيحة زرارة لإثبات السبعة ونفي أقل من خمسة
    (h6_dual_clauses :
      Hujja h6 →
      PositionSevenAndFive WajibAyni WajibTakhyiri →
      (∀ n : Nat, n < 5 → ¬ MutlaqWajib WajibAyni WajibTakhyiri n) ∧
      (∀ n : Nat, 7 ≤ n → WajibAyni n)) :

    -- النتيجة المركبة: SO4 + I1 + C1 (رفع التنافي عند n = 5 و n = 6 عبر التفكيك بين العيني والتخييري)
    PositionSevenAndFive WajibAyni WajibTakhyiri ∧
    ((∀ n : Nat, n < 5 → ¬ MutlaqWajib WajibAyni WajibTakhyiri n) ∧
     (∀ n : Nat, 7 ≤ n → WajibAyni n)) ∧
    ((MutlaqWajib WajibAyni WajibTakhyiri 5 ∧ ¬ WajibAyni 5) ∧
     (MutlaqWajib WajibAyni WajibTakhyiri 6 ∧ ¬ WajibAyni 6)) := by

  -- 1. ثبوت حجية الروايات الست (M1–M6)
  have hh1 : Hujja h1 := m1_sahih h1_says
  have hh2 : Hujja h2 := m2_sahih h2_says
  have hh3 : Hujja h3 := m3_sahih h3_says
  have hh4 : Hujja h4 := m4_sahih h4_says
  have hh5 : Hujja h5 := m5_relied h5_says
  have hh6 : Hujja h6 := m6_sahih h6_says

  -- 2. Res3 ← AND(H1, H2, H3, H4, H5, H6) ثم SO4 ← Res3
  have h_five  : FiveThresholdCorpus  := corpus_five ⟨hh1, hh2, hh3⟩
  have h_seven : SevenThresholdCorpus := corpus_seven ⟨hh4, hh5, hh6⟩
  have h_so4 : PositionSevenAndFive WajibAyni WajibTakhyiri :=
    res3_reconciliation ⟨h_five, h_seven⟩

  -- 3. I1 ← AND(SO4, H6): تفسير المنفي بمطلق الوجوب والثابت مع السبعة بالوجوب العيني
  have h_i1 := h6_dual_clauses hh6 h_so4

  -- 4. C1 ← AND(Res3, I1): ارتفاع التنافي في المنطقة الحرجة (n = 5 و n = 6)
  have h_c1_at_5 : MutlaqWajib WajibAyni WajibTakhyiri 5 ∧ ¬ WajibAyni 5 :=
    ⟨Or.inr (h_so4.2.2.1 5 (Nat.le_refl 5) (by decide : 5 < 7)),
     h_so4.2.1 5 (by decide : 5 < 7)⟩

  have h_c1_at_6 : MutlaqWajib WajibAyni WajibTakhyiri 6 ∧ ¬ WajibAyni 6 :=
    ⟨Or.inr (h_so4.2.2.1 6 (by decide : 5 ≤ 6) (by decide : 6 < 7)),
     h_so4.2.1 6 (by decide : 6 < 7)⟩

  exact ⟨h_so4, h_i1, ⟨h_c1_at_5, h_c1_at_6⟩⟩

end Record12_Opinion2_Reconciliation


-- ============================================================================
-- Section 4: Assessment of Zurārah's Narration on Imam's Presence (N1 ← H6)
-- ============================================================================

section Record12_N1_ImamPresence

variable {Hadith    : Type}
variable {Gathering : Type}
variable {h6 : Hadith}
variable {Says  : Hadith → Prop}
variable {Hujja : Hadith → Prop}

variable {SizeAtLeastSeven             : Gathering → Prop}
variable {NoFear                       : Gathering → Prop}
variable {MayLeadAmongThemselves       : Gathering → Prop}
variable {ImamOrDeputyPresent          : Gathering → Prop}
variable {ValidWithoutImamOrDeputy     : Gathering → Prop}
variable {ImamOrDeputyPresenceRequired : Prop}

theorem Theorem3_N1_NoImamPresenceRequired
    -- [M6, H6]: صحيحة زرارة («فإذا اجتمع سبعة ولم يخافوا أمهم بعضهم وخطبهم»)
    (h6_says  : Says h6)
    (m6_sahih : Says h6 → Hujja h6)
    (h6_self_leadership :
      Hujja h6 → ∀ g : Gathering, SizeAtLeastSeven g → NoFear g → MayLeadAmongThemselves g)
    -- [مقدمة ضمنية مُعاد بناؤها 1]: تحقق اجتماع سبعة مسلمين غير خائفين مع غياب الإمام أو نائبه
    (g0           : Gathering)
    (h_g0_seven   : SizeAtLeastSeven g0)
    (h_g0_nofear  : NoFear g0)
    (h_g0_no_imam : ¬ ImamOrDeputyPresent g0)
    -- [مقدمة ضمنية مُعاد بناؤها 2]: جواز إمامة بعضهم مع غياب الإمام أو نائبه يفيد صحة الجمعة بدون حضوره
    (implicit_self_lead_valid :
      ∀ g : Gathering, MayLeadAmongThemselves g → ¬ ImamOrDeputyPresent g →
        ValidWithoutImamOrDeputy g)
    -- [مقدمة ضمنية مُعاد بناؤها 3]: اشتراط حضور الإمام أو نائبه ينافي صحة الجمعة بدونه
    (implicit_req_blocks_without :
      ImamOrDeputyPresenceRequired → ∀ g : Gathering, ¬ ValidWithoutImamOrDeputy g) :
    -- N1: عدم اعتبار حضور الإمام أو نائبه
    ¬ ImamOrDeputyPresenceRequired := by
  have h6_hujja : Hujja h6 := m6_sahih h6_says
  have h_lead : MayLeadAmongThemselves g0 := h6_self_leadership h6_hujja g0 h_g0_seven h_g0_nofear
  have h_valid_without : ValidWithoutImamOrDeputy g0 :=
    implicit_self_lead_valid g0 h_lead h_g0_no_imam
  intro h_req
  exact implicit_req_blocks_without h_req g0 h_valid_without

end Record12_N1_ImamPresence


-- ============================================================================
-- Section 5: Verification Analysis Theorems
-- (1) Clash  (2) Crux / Localization  (3) Force / Survival  (4) Redundancy
-- ============================================================================

section Record12_VerificationChecks

-- [Check 1a — Clash]: التنافي الظاهري في H6 (وبين طائفتي الأخبار) عند عدم التفريق بين الوجوب العيني والتخييري
theorem Check_Clash_Undifferentiated_Interval
    (UndiffWajib : Nat → Prop)
    (h_five_corpus : ∀ n : Nat, 5 ≤ n → UndiffWajib n)
    (h_seven_only  : ∀ n : Nat, n < 7 → ¬ UndiffWajib n)
    (n : Nat) (h5 : 5 ≤ n) (hlt7 : n < 7) :
    False :=
  h_seven_only n hlt7 (h_five_corpus n h5)

theorem Check_Clash_Undifferentiated_At5
    (UndiffWajib : Nat → Prop)
    (h_five_corpus : ∀ n : Nat, 5 ≤ n → UndiffWajib n)
    (h_seven_only  : ∀ n : Nat, n < 7 → ¬ UndiffWajib n) :
    False :=
  Check_Clash_Undifferentiated_Interval UndiffWajib h_five_corpus h_seven_only 5
    (Nat.le_refl 5) (by decide : 5 < 7)

-- [Check 1b — Clash]: التعارض بين القول الأول (على القراءة المضيّقة لثبوت العيني بالخمسة) والقول الثاني (SO4)
theorem Check_Clash_StrictSO3_vs_SO4
    (WajibAyni WajibTakhyiri : Nat → Prop)
    (h_so3_strict : ∀ n : Nat, 5 ≤ n → WajibAyni n)
    (h_so4        : PositionSevenAndFive WajibAyni WajibTakhyiri) :
    False :=
  h_so4.2.1 5 (by decide : 5 < 7) (h_so3_strict 5 (Nat.le_refl 5))

-- [Check 3 — Force / Survival]: نموذج حسابي صريح على Nat يثبت اتساق الجمع (C1 + I1 + SO4) وارتفاع التنافي
def WajibAyni_model (n : Nat) : Prop := 7 ≤ n
def WajibTakhyiri_model (n : Nat) : Prop := 5 ≤ n ∧ ¬ (7 ≤ n)

theorem Check_Survival_C1_ConsistencyModel :
    PositionSevenAndFive WajibAyni_model WajibTakhyiri_model ∧
    (∀ n : Nat, ¬ (WajibAyni_model n ∧ WajibTakhyiri_model n)) ∧
    (∀ n : Nat, 5 ≤ n → MutlaqWajib WajibAyni_model WajibTakhyiri_model n) ∧
    (MutlaqWajib WajibAyni_model WajibTakhyiri_model 5 ∧ ¬ WajibAyni_model 5) ∧
    (MutlaqWajib WajibAyni_model WajibTakhyiri_model 6 ∧ ¬ WajibAyni_model 6) ∧
    (WajibAyni_model 7 ∧ ¬ WajibTakhyiri_model 7) ∧
    (¬ MutlaqWajib WajibAyni_model WajibTakhyiri_model 4) := by
  have p1 : ∀ n : Nat, 7 ≤ n → WajibAyni_model n :=
    fun _ h7 => h7
  have p2 : ∀ n : Nat, n < 7 → ¬ WajibAyni_model n :=
    fun n hlt7 h7 => Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt7 h7)
  have p3 : ∀ n : Nat, 5 ≤ n → n < 7 → WajibTakhyiri_model n :=
    fun n h5 hlt7 => ⟨h5, fun h7 => Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt7 h7)⟩
  have p4 : ∀ n : Nat, n < 5 → ¬ MutlaqWajib WajibAyni_model WajibTakhyiri_model n := by
    intro n hlt5 h_mutlaq
    rcases h_mutlaq with h7 | h_takh
    · exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt5 (by decide : 5 ≤ 7)) h7)
    · exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt5 h_takh.1)
  have h_so4 : PositionSevenAndFive WajibAyni_model WajibTakhyiri_model :=
    ⟨p1, p2, p3, p4⟩
  have h_disjoint : ∀ n : Nat, ¬ (WajibAyni_model n ∧ WajibTakhyiri_model n) :=
    fun _ ⟨h_ayni, h_takh⟩ => h_takh.2 h_ayni
  have h_five_mutlaq : ∀ n : Nat, 5 ≤ n → MutlaqWajib WajibAyni_model WajibTakhyiri_model n := by
    intro n h5
    rcases Classical.em (7 ≤ n) with h7 | hn7
    · exact Or.inl h7
    · exact Or.inr ⟨h5, hn7⟩
  have h5 : MutlaqWajib WajibAyni_model WajibTakhyiri_model 5 ∧ ¬ WajibAyni_model 5 :=
    ⟨Or.inr ⟨Nat.le_refl 5, (by decide : ¬ (7 ≤ 5))⟩, (by decide : ¬ (7 ≤ 5))⟩
  have h6 : MutlaqWajib WajibAyni_model WajibTakhyiri_model 6 ∧ ¬ WajibAyni_model 6 :=
    ⟨Or.inr ⟨(by decide : 5 ≤ 6), (by decide : ¬ (7 ≤ 6))⟩, (by decide : ¬ (7 ≤ 6))⟩
  have h7 : WajibAyni_model 7 ∧ ¬ WajibTakhyiri_model 7 :=
    ⟨Nat.le_refl 7, fun h_takh => h_takh.2 (Nat.le_refl 7)⟩
  have h4 : ¬ MutlaqWajib WajibAyni_model WajibTakhyiri_model 4 :=
    h_so4.2.2.2 4 (by decide : 4 < 5)
  exact ⟨h_so4, h_disjoint, h_five_mutlaq, h5, h6, h7, h4⟩

-- [Check 3b — Compatibility]: إثبات إمكان اجتماع القول الأول (على قراءة الصحة/أصل الانعقاد) مع القول الثاني (SO4)
theorem Check_Compatibility_ValidSO3_With_SO4 :
    PositionFive (MutlaqWajib WajibAyni_model WajibTakhyiri_model) True ∧
    PositionSevenAndFive WajibAyni_model WajibTakhyiri_model := by
  have h_model := Check_Survival_C1_ConsistencyModel
  have h_so4 : PositionSevenAndFive WajibAyni_model WajibTakhyiri_model := h_model.1
  have h_five_pos : PositionFive (MutlaqWajib WajibAyni_model WajibTakhyiri_model) True :=
    ⟨h_model.2.2.1, h_so4.2.2.2, True.intro⟩
  exact ⟨h_five_pos, h_so4⟩

-- [Check 2a — Crux / Localization]: ضرورة H2 لإثبات قيد «الإمام أحدهم» (لا يكفي H1 و H3 وحدهما)
theorem Check_Crux_H2_Required_For_ImamOneOfFive :
    ∃ (VF : Nat → Prop) (IOF : Prop),
      ((∀ n : Nat, 5 ≤ n → VF n) ∧ (∀ n : Nat, n < 5 → ¬ VF n)) ∧
      VF 5 ∧
      ¬ PositionFive VF IOF :=
  ⟨(fun n => 5 ≤ n), False,
    ⟨⟨fun _ h5 => h5, fun n hlt h5 => Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt h5)⟩,
     Nat.le_refl 5,
     fun h_pos => h_pos.2.2⟩⟩

-- [Check 2b — Crux / Localization]: ضرورة القيد السالب في H5 («ولا تجب على أقل منهم») لتخصيص الوجوب العيني بالسبعة
theorem Check_Crux_NegativeSevenClause_For_SO4 :
    ∃ (WA WT : Nat → Prop),
      (∀ n : Nat, 7 ≤ n → WA n) ∧
      (∀ n : Nat, n < 5 → ¬ MutlaqWajib WA WT n) ∧
      ¬ PositionSevenAndFive WA WT :=
  ⟨(fun n => 5 ≤ n), (fun _ => False),
    ⟨fun _ h7 => Nat.le_trans (by decide : 5 ≤ 7) h7,
     fun n hlt5 h_m =>
       Or.elim h_m (fun h5 => Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt5 h5)) (fun hf => hf),
     fun h_so4 => h_so4.2.1 5 (by decide : 5 < 7) (Nat.le_refl 5)⟩⟩

-- [Check 4 — Redundancy]: استغناء مضمون PositionFive عن H3 و Res1 متى ثبتت H1 و H2
theorem Check_Redundancy_H3_And_Res1_For_PositionFive
    (ValidFriday : Nat → Prop) (ImamOneOfFive : Prop)
    (h1_bound : (∀ n : Nat, 5 ≤ n → ValidFriday n) ∧ (∀ n : Nat, n < 5 → ¬ ValidFriday n))
    (h2_bound : (∀ n : Nat, n < 5 → ¬ ValidFriday n) ∧ ImamOneOfFive) :
    PositionFive ValidFriday ImamOneOfFive ∧ ValidFriday 5 :=
  ⟨⟨h1_bound.1, h2_bound.1, h2_bound.2⟩, h1_bound.1 5 (Nat.le_refl 5)⟩

end Record12_VerificationChecks
