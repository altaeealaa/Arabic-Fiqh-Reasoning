-- مسألة: حرمة التكسب في إجارة المساكن والسفن ونحوها للمحرّمات وبيع العين المحللة لمن يصرفها في الحرام
-- الصياغة الصورية بلغة Lean 4 وفق المنهجية المعتمدة في المسائل السابقة (الثانية والقرض والثالثة والسابعة)
-- التغطية الكاملة للسجل: الصفوف 1–81 (Q1 إلى Ist1)


-- ============================================================================
-- المبرهنة الأولى: حرمة وبطلان العقد مع التصريح بالشرطية أو الاتفاق المبني عليه العقد
-- (الصفوف 1–11: Q1 إلى SO4)
-- ============================================================================

section StipulatedAndAgreedHaram_Theorem1

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Contract : Type}

-- أمثلة المعاملات (Q1, Pos1, Pos2, SO3)
variable {pos1_grapeForWine : Contract} -- Pos1: بيع العنب مثلاً ليعمل خمراً
variable {pos2_woodForIdol  : Contract} -- Pos2: بيع الخشب ليعمل صنماً مثلاً
variable {leaseHouseForWine : Contract} -- Q1 / SO3: إجارة المسكن ليحرز فيه الخمر
variable {leaseShopForWine  : Contract} -- SO3: إجارة الدكان ليباع فيه الخمر

-- محمولات موضوع المسألة والشرط والحكم (Q1, Cond1, Cond2, Cond3, R1)
variable {PermissibleInItself    : Contract → Prop} -- Q1: عين محللة المنافع في نفسها
variable {ExplicitStipulation    : Contract → Prop} -- Cond2: مع التصريح بالشرطية
variable {BuiltUponAgreement     : Contract → Prop} -- Cond3: أو الاتفاق عليها على وجه بُني العقد عليها
variable {InvalidatingHaramCond  : Contract → Prop} -- Cond1: على وجه يبطل العقد معها
variable {Haram                  : Contract → Prop} -- Q1 / R1: حرمة التكسب
variable {ValidContract          : Contract → Prop} -- R1 / SO3: صحة العقد (ونفيها ¬ ValidContract هو البطلان)
variable {NoDispute              : Prop}            -- R1: فلا خلاف أجده فيها

-- أقوال العلماء والإجماعات والأخبار المؤيّدة لـ R1 (SO1–SO4)
variable {SO1_MajmaZahirAshab    : Prop} -- SO1: مجمع الفائدة والبرهان: نسبته إلى ظاهر الأصحاب
variable {SO2_MuntahaIjma        : Prop} -- SO2: منتهى المطلب: دعوى الإجماع عليه
variable {SO3_KhilafGhunyahIjma  : Prop} -- SO3: الخلاف وغنية النزوع: الإجماع على عدم صحة إجارة المسكن والدكان
variable {SO4_KhilafAkhbarFirqa  : Prop} -- SO4: الخلاف: زيادة نسبته إلى أخبار الفرقة أيضاً


-- 2. المبرهنة الأولى (Q1 إلى SO4)
theorem Theorem1_StipulatedOrAgreedHaram
    -- Q1, Pos1, Pos2, SO3: الأعيان المذكورة محللة المنافع في نفسها
    (h_pos1_perm  : PermissibleInItself pos1_grapeForWine)
    (h_pos2_perm  : PermissibleInItself pos2_woodForIdol)
    (h_house_perm : PermissibleInItself leaseHouseForWine)
    (h_shop_perm  : PermissibleInItself leaseShopForWine)

    -- Cond1 ← OR (Cond2, Cond3): التصريح بالشرطية أو الاتفاق المبني عليه العقد يحقق الشرط المبطل
    (cond1_from_cond2_or_cond3 :
      ∀ c : Contract, ExplicitStipulation c ∨ BuiltUponAgreement c → InvalidatingHaramCond c)

    -- SO1, SO2, SO3, SO4: المعطيات النقلية والفتوائية المؤيدة للحكم ونفي الخلاف
    (h_so1 : SO1_MajmaZahirAshab)
    (h_so2 : SO2_MuntahaIjma)
    (h_so3 : SO3_KhilafGhunyahIjma)
    (h_so4 : SO4_KhilafAkhbarFirqa)

    -- دلالة SO1 و SO2 (يكفي أي منهما لإثبات الحكم العام مع نفي الخلاف R1)
    (so1_so2_rule :
      SO1_MajmaZahirAshab ∨ SO2_MuntahaIjma →
      NoDispute ∧ ∀ c : Contract, PermissibleInItself c → InvalidatingHaramCond c →
        Haram c ∧ ¬ ValidContract c)

    -- دلالة SO3 و SO4 في خصوص إجارة المسكن والدكان مع زيادة الاستناد إلى أخبار الفرقة
    (so3_so4_lease_rule :
      SO3_KhilafGhunyahIjma ∧ SO4_KhilafAkhbarFirqa →
      (InvalidatingHaramCond leaseHouseForWine → Haram leaseHouseForWine ∧ ¬ ValidContract leaseHouseForWine) ∧
      (InvalidatingHaramCond leaseShopForWine  → Haram leaseShopForWine  ∧ ¬ ValidContract leaseShopForWine)) :

    -- النتيجة (R1): ثبوت نفي الخلاف وحرمة العقد وبطلانه لكل عين محللة المنافع مع Cond2 ∨ Cond3، وتطبيقه على Pos1 و Pos2
    NoDispute ∧
    (∀ c : Contract, PermissibleInItself c → (ExplicitStipulation c ∨ BuiltUponAgreement c) →
      Haram c ∧ ¬ ValidContract c) ∧
    ((ExplicitStipulation pos1_grapeForWine ∨ BuiltUponAgreement pos1_grapeForWine) →
      Haram pos1_grapeForWine ∧ ¬ ValidContract pos1_grapeForWine) ∧
    ((ExplicitStipulation pos2_woodForIdol ∨ BuiltUponAgreement pos2_woodForIdol) →
      Haram pos2_woodForIdol ∧ ¬ ValidContract pos2_woodForIdol) := by

  -- 1. طريق SO1 (ظاهر الأصحاب في مجمع الفائدة والبرهان) وطريق SO2 (الإجماع في منتهى المطلب)
  have r1_via_so1 := so1_so2_rule (Or.inl h_so1)
  have r1_via_so2 := so1_so2_rule (Or.inr h_so2)

  -- 2. طريق SO3 + SO4 (إجماع الخلاف والغنية وأخبار الفرقة في إجارة المسكن والدكان)
  have lease_via_so3_so4 := so3_so4_lease_rule ⟨h_so3, h_so4⟩
  have h_house_via_so3 :
      InvalidatingHaramCond leaseHouseForWine → Haram leaseHouseForWine ∧ ¬ ValidContract leaseHouseForWine :=
    lease_via_so3_so4.1
  have h_shop_via_so3 :
      InvalidatingHaramCond leaseShopForWine → Haram leaseShopForWine ∧ ¬ ValidContract leaseShopForWine :=
    lease_via_so3_so4.2

  -- 3. استنتاج الحكم العام لكل معاملة مع التصريح بالشرطية (Cond2) أو الاتفاق المبني عليه العقد (Cond3)
  have h_general_r1 :
      ∀ c : Contract, PermissibleInItself c → (ExplicitStipulation c ∨ BuiltUponAgreement c) →
        Haram c ∧ ¬ ValidContract c := by
    intro c h_perm h_cond23
    have h_cond1 : InvalidatingHaramCond c := cond1_from_cond2_or_cond3 c h_cond23
    exact r1_via_so1.2 c h_perm h_cond1

  -- 4. تطبيق الحكم على Pos1 (بيع العنب للخمر) و Pos2 (بيع الخشب للصنم) وإجارة المسكن والدكان
  have h_pos1_r1 :
      (ExplicitStipulation pos1_grapeForWine ∨ BuiltUponAgreement pos1_grapeForWine) →
        Haram pos1_grapeForWine ∧ ¬ ValidContract pos1_grapeForWine :=
    h_general_r1 pos1_grapeForWine h_pos1_perm

  have h_pos2_r1 :
      (ExplicitStipulation pos2_woodForIdol ∨ BuiltUponAgreement pos2_woodForIdol) →
        Haram pos2_woodForIdol ∧ ¬ ValidContract pos2_woodForIdol :=
    h_general_r1 pos2_woodForIdol h_pos2_perm

  have h_house_r1 :
      (ExplicitStipulation leaseHouseForWine ∨ BuiltUponAgreement leaseHouseForWine) →
        Haram leaseHouseForWine ∧ ¬ ValidContract leaseHouseForWine :=
    fun h_c => h_house_via_so3 (cond1_from_cond2_or_cond3 leaseHouseForWine h_c)

  have h_house_r1_general :
      (ExplicitStipulation leaseHouseForWine ∨ BuiltUponAgreement leaseHouseForWine) →
        Haram leaseHouseForWine ∧ ¬ ValidContract leaseHouseForWine :=
    h_general_r1 leaseHouseForWine h_house_perm

  have h_shop_r1 :
      (ExplicitStipulation leaseShopForWine ∨ BuiltUponAgreement leaseShopForWine) →
        Haram leaseShopForWine ∧ ¬ ValidContract leaseShopForWine :=
    fun h_c => h_shop_via_so3 (cond1_from_cond2_or_cond3 leaseShopForWine h_c)

  have h_shop_r1_general :
      (ExplicitStipulation leaseShopForWine ∨ BuiltUponAgreement leaseShopForWine) →
        Haram leaseShopForWine ∧ ¬ ValidContract leaseShopForWine :=
    h_general_r1 leaseShopForWine h_shop_perm

  exact ⟨r1_via_so1.1, h_general_r1, h_pos1_r1, h_pos2_r1⟩

end StipulatedAndAgreedHaram_Theorem1


-- ============================================================================
-- المبرهنة الثانية: دعوى قصد الغاية، إطلاق النصوص المانعة، ووجوب الخروج عنه في العلم المجرد
-- بالعمومات القرآنية والروايات الخاصة المبيحة وإبطال التوجيهات المتكلّفة
-- (الصفوف 12–56: Cl1 إلى JF2)
-- ============================================================================

section MereKnowledgeAndConflictingTexts_Theorem2

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Contract : Type}
variable {Evidence : Type}

-- الدليلان المتعارضان في فرض العلم المجرد (JF1, Res4, JF2)
variable {prohibitiveItlaq  : Evidence} -- Res3: إطلاق النصوص المانعة (H1–H3)
variable {permissiveReports : Evidence} -- Res4: الروايات الخاصة المبيحة (H4–H12)

-- محمولات المعاملة والقصد والعلم والحكم (Cl1, Cl2, A1, Ref1, SO5, JF1)
variable {CooperationInSin  : Contract → Prop} -- A1 & Ref1: صدق عنوان الإعانة على الإثم والعدوان
variable {FinalIntent       : Contract → Prop} -- Cl1: فرض القصد على جهة الغائية دون الشرطية
variable {SellerFinalIntent : Contract → Prop} -- Cl2: فرض القصد من البائع خاصة
variable {MereKnowledge     : Contract → Prop} -- SO5 / JF1: مجرد علم البائع بأن المشتري يصرفه في الحرام
variable {Haram             : Contract → Prop} -- الحرمة
variable {ValidContract     : Contract → Prop} -- صحة العقد
variable {Makruh            : Contract → Prop} -- SO5 / H11: الكراهة (فتوى المصنف والمشهور)

-- آية التعاون ومرادها (A1, Ref1) والإجماع المحكي وإطلاق النصوص المانعة (Res1–Res3)
variable {A1Says                 : Prop} -- A1: «وَلَا تَعَاوَنُوا عَلَى الْإِثْمِ وَالْعُدْوَانِ»
variable {A1Zuhur                : Prop} -- Ref1: المراد من الإعانة في الآية
variable {Res2_ReportedIjma      : Prop} -- Res2: الإجماع المحكي
variable {Res3_ProhibitiveItlaq  : Prop} -- Res3: إطلاق بعض النصوص (H1–H3)
variable {Res1_NonCoopBasis      : Prop} -- Res1: مجموع الإجماع المحكي وإطلاق النصوص لما لا يندرج في آية التعاون
variable {Cl1_AppearanceHolds    : Prop} -- Cl1: ظهور قول الأصحاب بالحرمة في جهة الغائية
variable {Cl2_SellerIntentHolds  : Prop} -- Cl2: القول بالحرمة مع فرض القصد من البائع خاصة

-- الروايات المانعة: فصل المتن (Says) عن السند والحجية (M1–M3, H1–H3)
variable {H1Says  : Prop} -- H1: «حرام أجرته»
variable {M1Hujja : Prop} -- M1: خبر جابر
variable {H2Says  : Prop} -- H2: بيع الخشب ممن يتخذه صلباناً «قال: لا»
variable {M2Hujja : Prop} -- M2: ذيل مكاتبة ابن أذينة (في الحسن أو الصحيح)
variable {H3Says  : Prop} -- H3: بيع التوت ممن يصنع الصليب أو الصنم «قال: لا»
variable {M3Hujja : Prop} -- M3: خبر عمر بن حريث

-- فتوى المشهور بالكراهة (SO5) ووجوب الخروج عن إطلاق النصوص المانعة (JF1, Res4)
variable {ItlaqCoversMereKnowledge : Prop} -- SO5: شمول إطلاق H1–H3 لفرض العلم المجرد
variable {SO5_MashhurKarahah       : Prop} -- SO5: فتوى المصنف والعلامة والشهيد والمشهور بالكراهة مع العلم
variable {MustDepartFromItlaq      : Prop} -- JF1: وجوب الخروج عن إطلاق النصوص المانعة في العلم المجرد

-- العمومات القرآنية (A2–A4): فصل النص عن الظهور العمومي
variable {A2Says  : Prop} {A2Umum : Prop} -- A2: «أَوْفُوا بِالْعُقُودِ» [المائدة: 1]
variable {A3Says  : Prop} {A3Umum : Prop} -- A3: «وَأَحَلَّ اللَّهُ الْبَيْعَ» [البقرة: 275]
variable {A4Says  : Prop} {A4Umum : Prop} -- A4: «تِجَارَةً عَنْ تَرَاضٍ مِنْكُمْ» [النساء: 29]
variable {QuranicGeneralities : Prop}     -- Res4: عمومات القرآن الكريم والأصول القطعية

-- الروايات الخاصة المبيحة (M4–M11, H4–H12): فصل المتن (Says) عن السند والحجية (Hujja)
variable {H4Says  : Prop} {M4Hujja  : Prop} -- M4 / H4: صحيح ابن أذينة (إجارة السفينة والدابة لحمل الخمر والخنازير: لا بأس)
variable {H5Says  : Prop}                   -- M4 / H5: مكاتبته الأخرى (بيع الخشب ممن يتخذه برابط: لا بأس)
variable {H6Says  : Prop} {M5Hujja  : Prop} -- M5 / H6: خبر محمد بن أبي نصر (بيع الثمرة ممن يعلم أنه يجعله حراماً: لا بأس)
variable {H7Says  : Prop} {M6Hujja  : Prop} -- M6 / H7: خبر محمد الحلبي (بيع عصير العنب ممن يجعله خمراً: لا بأس به، يبيعه حلالاً...)
variable {H8Says  : Prop} {M7Hujja  : Prop} -- M7 / H8: صحيح ابن أذينة (بيع العنب ممن يعلم أنه يجعله خمراً: فلا بأس ببيعه)
variable {H9Says  : Prop} {M8Hujja  : Prop} -- M8 / H9: خبر أبي كهمس (هو ذا نحن نبيع تمرنا ممن نعلم أنه يصنعه خمراً)
variable {H10Says : Prop} {M9Hujja  : Prop} -- M9 / H10: خبر رفاعة (بيع العصير ممن يخمره: حلال، ألسنا نبيع تمرنا...)
variable {H11Says : Prop} {M10Hujja : Prop} -- M10 / H11: صحيح الحلبي (بعه ممن يطبخه خلاً أحب إليّ، ولا أرى بالأول بأساً)
variable {H12Says : Prop} {M11Hujja : Prop} -- M11 / H12: خبر يزيد بن خليفة الحارثي (بعته حلالاً فجعله حراماً)

-- التوجيهات والمناقشات المتكلّفة لخبر يزيد (Res5–Res7) وخبر ابن أذينة (Res8–Res12) وردّها بـ JF2 («كما ترى»)
variable {Res6_SellerDelusion     : Prop} -- Res6: حمل خبر يزيد على توهم البائع
variable {Res7_PronounToAnyJuice  : Prop} -- Res7: حمل الضمير على مطلق العصير لا التمر المبيع
variable {Res5_H12ForcedInterp    : Prop} -- Res5: إمكان المناقشة في H12 بأحد الوجهين
variable {Res9_WineForVinegar     : Prop} -- Res9: حمل الخمر في خبر ابن أذينة على إرادة التخليل
variable {Res10_Compulsion        : Prop} -- Res10: أو على الجبر عليه
variable {Res11_AhlAlDhimmah      : Prop} -- Res11: أو على كونه لأهل الذمة
variable {Res12_LackOfKnowledge   : Prop} -- Res12: أو على عدم العلم بحمله
variable {Res8_H4ForcedInterp     : Prop} -- Res8: إمكان المناقشة في H4 بأحد الاحتمالات الأربعة

-- محمولات الترجيح الأصولي (JF2, Res4, JF1)
variable {ClearIndication    : Evidence → Prop}            -- JF2: لا إشكال في دلالتها على المطلوب
variable {StrongerThan       : Evidence → Evidence → Prop} -- JF2: قوتها على المعارض من وجوه


-- 2. المبرهنة الثانية (Cl1 إلى JF2)
theorem Theorem2_MereKnowledgeAndTextualConflict
    -- [A1 & Ref1]: ما يندرج تحت عنوان الإعانة (بالمعنى المبين في Ref1) يحرم بالآية
    (a1_says  : A1Says)
    (a1_ref1  : A1Says → A1Zuhur)
    (a1_rule  : A1Zuhur → ∀ c : Contract, CooperationInSin c → Haram c)

    -- [M1–M3, H1–H3 → Res3]: ثبوت إطلاق النصوص المانعة (فصل المتن عن السند، وكفاية أي خبر منها)
    (h1_says : H1Says) (m1_hujja : M1Hujja)
    (h2_says : H2Says) (m2_hujja : M2Hujja)
    (h3_says : H3Says) (m3_hujja : M3Hujja)
    (res3_from_h123 :
      (H1Says ∧ M1Hujja) ∨ (H2Says ∧ M2Hujja) ∨ (H3Says ∧ M3Hujja) → Res3_ProhibitiveItlaq)

    -- [Res1 ← AND (Res2, Res3) → Cl1, Cl2]: مسلك المانعين فيما لا يندرج في آية التعاون
    (h_res2 : Res2_ReportedIjma)
    (res1_combines : Res2_ReportedIjma ∧ Res3_ProhibitiveItlaq → Res1_NonCoopBasis)
    (res1_supports_cl1_cl2 :
      Res1_NonCoopBasis →
      (Cl1_AppearanceHolds → ∀ c : Contract, ¬ CooperationInSin c → FinalIntent c → Haram c) ∧
      (Cl2_SellerIntentHolds → ∀ c : Contract, ¬ CooperationInSin c → SellerFinalIntent c → Haram c))

    -- [SO5]: إطلاق H1–H3 يشمل صورة العلم المجرد التي أفتى فيها المصنف والمشهور بالكراهة فقط
    (so5_itlaq_covers : Res3_ProhibitiveItlaq → ItlaqCoversMereKnowledge)
    (h_so5            : SO5_MashhurKarahah)
    (so5_karahah_rule : SO5_MashhurKarahah → ∀ c : Contract, MereKnowledge c → Makruh c)

    -- [A2–A4]: عمومات القرآن الكريم (أوفوا بالعقود، أحل الله البيع، تجارة عن تراض)
    (a2_says : A2Says) (a2_umum : A2Says → A2Umum)
    (a3_says : A3Says) (a3_umum : A3Says → A3Umum)
    (a4_says : A4Says) (a4_umum : A4Says → A4Umum)
    (quran_generalities_rule : A2Umum ∨ A3Umum ∨ A4Umum → QuranicGeneralities)

    -- [M4–M11, H4–H12]: الروايات الخاصة المبيحة (فصل المتن عن الحجية السندية)
    (h4_says  : H4Says)  (h5_says : H5Says)   (m4_hujja  : M4Hujja)
    (h6_says  : H6Says)                       (m5_hujja  : M5Hujja)
    (h7_says  : H7Says)                       (m6_hujja  : M6Hujja)
    (h8_says  : H8Says)                       (m7_hujja  : M7Hujja)
    (h9_says  : H9Says)                       (m8_hujja  : M8Hujja)
    (h10_says : H10Says)                      (m9_hujja  : M9Hujja)
    (h11_says : H11Says)                      (m10_hujja : M10Hujja)
    (h12_says : H12Says)                      (m11_hujja : M11Hujja)

    -- [Res5–Res12]: المناقشات التوجيهية لخبر يزيد (Res6 ∨ Res7) وخبر ابن أذينة (Res9 ∨ Res10 ∨ Res11 ∨ Res12)
    (res5_def : Res5_H12ForcedInterp ↔ Res6_SellerDelusion ∨ Res7_PronounToAnyJuice)
    (res8_def : Res8_H4ForcedInterp ↔
      Res9_WineForVinegar ∨ Res10_Compulsion ∨ Res11_AhlAlDhimmah ∨ Res12_LackOfKnowledge)

    -- [JF2 «كما ترى»]: وهن التوجيهات المتكلّفة (خلاف الظاهر)، فتثبت دلالة الروايات المبيحة وقوتها على المعارض
    (kama_tara_rejects_res5 : ¬ Res6_SellerDelusion ∧ ¬ Res7_PronounToAnyJuice)
    (kama_tara_rejects_res8 :
      ¬ Res9_WineForVinegar ∧ ¬ Res10_Compulsion ∧ ¬ Res11_AhlAlDhimmah ∧ ¬ Res12_LackOfKnowledge)
    (jf2_clear_and_strong :
      ((H4Says ∧ M4Hujja) ∨ (H5Says ∧ M4Hujja) ∨ (H6Says ∧ M5Hujja) ∨ (H7Says ∧ M6Hujja) ∨
       (H8Says ∧ M7Hujja) ∨ (H9Says ∧ M8Hujja) ∨ (H10Says ∧ M9Hujja) ∨ (H11Says ∧ M10Hujja) ∨
       (H12Says ∧ M11Hujja)) →
      ¬ Res5_H12ForcedInterp →
      ¬ Res8_H4ForcedInterp →
      ClearIndication permissiveReports ∧ StrongerThan permissiveReports prohibitiveItlaq)

    -- [Res4 → JF1]: قاعدة الترجيح بالعمومات القرآنية والنصوص الخاصة عند التعارض مع الإطلاق المانع
    (res4_tarjih_rule :
      ∀ e_perm e_proh : Evidence,
        ItlaqCoversMereKnowledge →
        QuranicGeneralities →
        ClearIndication e_perm →
        StrongerThan e_perm e_proh →
        MustDepartFromItlaq ∧
        ∀ c : Contract, MereKnowledge c → ¬ Haram c ∧ ValidContract c) :

    -- الهدف المركّز (JF2 + JF1 + SO5): إبطال التوجيهات المتكلفة، قوة الروايات المبيحة،
    -- وجوب الخروج عن إطلاق النصوص المانعة في فرض العلم المجرد (الجواز والصحة والكراهة فقط)
    ¬ Res5_H12ForcedInterp ∧
    ¬ Res8_H4ForcedInterp ∧
    ClearIndication permissiveReports ∧
    StrongerThan permissiveReports prohibitiveItlaq ∧
    MustDepartFromItlaq ∧
    (∀ c : Contract, MereKnowledge c → ¬ Haram c ∧ ValidContract c ∧ Makruh c) := by

  -- 1. تثبيت حكم الإعانة بالآية (A1 + Ref1) وبناء مستند المانعين (Res1 = Res2 ∧ Res3)
  have h_a1_forbids : ∀ c : Contract, CooperationInSin c → Haram c :=
    a1_rule (a1_ref1 a1_says)

  have h_res3 : Res3_ProhibitiveItlaq :=
    res3_from_h123 (Or.inl ⟨h1_says, m1_hujja⟩) -- يكفي أحد الأخبار الثلاثة (دون استدعاء H2–H3 لبيان الاستغناء)

  have h_itlaq_covers : ItlaqCoversMereKnowledge :=
    so5_itlaq_covers h_res3

  have h_res1 : Res1_NonCoopBasis :=
    res1_combines ⟨h_res2, h_res3⟩

  have h_cl1_cl2_basis := res1_supports_cl1_cl2 h_res1

  -- 2. إثبات العمومات القرآنية (A2–A4، ويكفي أي عموم منها)
  have h_quran : QuranicGeneralities :=
    quran_generalities_rule (Or.inl (a2_umum a2_says))

  -- 3. إبطال التوجيهات المتكلّفة لخبر يزيد (Res5: Res6 ∨ Res7) وخبر ابن أذينة (Res8: Res9–Res12) بـ «كما ترى»
  have h_not_res5 : ¬ Res5_H12ForcedInterp := by
    intro h_r5
    rcases res5_def.mp h_r5 with h_r6 | h_r7
    · exact kama_tara_rejects_res5.1 h_r6
    · exact kama_tara_rejects_res5.2 h_r7

  have h_not_res8 : ¬ Res8_H4ForcedInterp := by
    intro h_r8
    rcases res8_def.mp h_r8 with h_r9 | h_r10 | h_r11 | h_r12
    · exact kama_tara_rejects_res8.1 h_r9
    · exact kama_tara_rejects_res8.2.1 h_r10
    · exact kama_tara_rejects_res8.2.2.1 h_r11
    · exact kama_tara_rejects_res8.2.2.2 h_r12

  -- 4. JF2: إثبات وضوح دلالة الروايات المبيحة وقوتها على المعارض (يكفي أي رواية منها، دون استدعاء سائرها)
  have h_jf2 : ClearIndication permissiveReports ∧ StrongerThan permissiveReports prohibitiveItlaq :=
    jf2_clear_and_strong (Or.inl ⟨h4_says, m4_hujja⟩) h_not_res5 h_not_res8

  -- 5. Res4 → JF1: وجوب الخروج عن إطلاق النصوص المانعة في العلم المجرد وثبوت الجواز والصحة والكراهة (SO5)
  have h_jf1 :=
    res4_tarjih_rule permissiveReports prohibitiveItlaq h_itlaq_covers h_quran h_jf2.1 h_jf2.2

  have h_mere_knowledge_ruling :
      ∀ c : Contract, MereKnowledge c → ¬ Haram c ∧ ValidContract c ∧ Makruh c := by
    intro c h_know
    have h_valid := h_jf1.2 c h_know
    have h_makruh := so5_karahah_rule h_so5 c h_know
    exact ⟨h_valid.1, h_valid.2, h_makruh⟩

  exact ⟨h_not_res5, h_not_res8, h_jf2.1, h_jf2.2, h_jf1.1, h_mere_knowledge_ruling⟩

end MereKnowledgeAndConflictingTexts_Theorem2


-- ============================================================================
-- المبرهنة الثالثة: تأيّد السيرة العقلائية والمتشرعية، إثبات عدم قدح قصد المشتري بالبرهان بالخلف،
-- والتفريق بين قصد المشتري وقصد البائع المنافي (الصفوف 57–69: Res13 إلى Res16)
-- ============================================================================

section SirahAndIntentAsymmetry_Theorem3

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Contract : Type}

-- مصاديق السيرة الخمسة (Pos3–Pos7)
variable {pos3_kingsTrade      : Contract} -- Pos3: المعاملة مع الملوك والأمراء فيما يُصرف في تقوية الجند للظلم
variable {pos4_kingsLease      : Contract} -- Pos4: إجارة الدور والمساكن والمراكب لهم لذلك
variable {pos5_ramadanFood     : Contract} -- Pos5: بيع المطاعم والمشارب للكفار في نهار شهر رمضان مع العلم
variable {pos6_vineyards       : Contract} -- Pos6: بيع بساتين العنب مع العلم العادي بجعل بعضه خمراً
variable {pos7_paperForHeresy  : Contract} -- Pos7: بيع القرطاس مع العلم باتخاذ بعضه كتب ضلال

-- محمولات السيرة والصحة والقصد (Res13, R2, Cond4, R3, Res14, R4, Res15, Res16)
variable {SupportedBySirah      : Contract → Prop} -- Res13: شمول السيرة العقلائية والمتشرعية للمعاملة
variable {BuyerFinalIntent      : Contract → Prop} -- R2: قصد العلّيّة من طرف المشتري
variable {SellerFinalIntent     : Contract → Prop} -- R4: قصد العلّيّة المنافي من طرف البائع
variable {ValidFromBuyerSide    : Contract → Prop} -- Res14: صحة العقد من جانب المشتري
variable {ValidContract         : Contract → Prop} -- R3 / Res14: صحة العقد مطلقاً (من الجانبين)
variable {Haram                 : Contract → Prop} -- R4: حرمة البيع
variable {BuyerIntentInvalidates : Prop}           -- Cond4: فرض كون قصد المشتري قادحاً في صحة البيع

-- أدلة R4 في قصد البائع المنافي (Res15, Res16, H7/H12)
variable {Res15_UnopposedProhibItlaq : Prop} -- Res15: إطلاق المنع السالم عن المعارض في جانب البائع
variable {H12_SellsHalalHeMakesHaram : Prop} -- Res16 / H12: ظاهر قوله (ع) «يبيعه حلالاً وذلك يجعله حراماً»


-- 2. المبرهنة الثالثة (Res13 إلى Res16)
theorem Theorem3_SirahAndIntentAsymmetry
    -- [Pos3–Pos7 → Res13]: قيام السيرة المتصلة بزمن المعصوم في المصاديق الخمسة
    (h_pos3 : SupportedBySirah pos3_kingsTrade)
    (h_pos4 : SupportedBySirah pos4_kingsLease)
    (h_pos5 : SupportedBySirah pos5_ramadanFood)
    (h_pos6 : SupportedBySirah pos6_vineyards)
    (h_pos7 : SupportedBySirah pos7_paperForHeresy)

    -- السيرة تقتضي صحة المعاملة مع ضرورة حصول قصد العلّية من طرف المشتري فيها («ضرورة حصوله فيما عرفت»)
    (res13_sirah_valid  : ∀ c : Contract, SupportedBySirah c → ValidContract c)
    (res13_buyer_intent : ∀ c : Contract, SupportedBySirah c → BuyerFinalIntent c)

    -- [Cond4 → Res14 → R3]: البرهان بالخلف — لو كان قصد المشتري قادحاً لأفسد البيع من جانبه،
    -- وفساد البيع من جانبٍ فسادٌ له من الجانبين (فساد الجزء يؤدي إلى فساد الكل)
    (cond4_meaning :
      BuyerIntentInvalidates → ∀ c : Contract, BuyerFinalIntent c → ¬ ValidFromBuyerSide c)
    (res14_one_side_voids_whole :
      ∀ c : Contract, ¬ ValidFromBuyerSide c → ¬ ValidContract c)

    -- [R4 ← Res15, Res16]: بخلاف قصد العلّية من البائع المنافي، فإنه يوجب الحرمة والبطلان بطريقين:
    -- (1) Res15: إطلاق المنع السالم عن المعارض لعدم شمول الروايات المبيحة والسيرة لمثله
    (h_res15 : Res15_UnopposedProhibItlaq)
    (res15_rule :
      Res15_UnopposedProhibItlaq → ∀ c : Contract, SellerFinalIntent c → Haram c ∧ ¬ ValidContract c)
    -- (2) Res16 (بناءً على H7 / H12): ظاهر «يبيعه حلالاً وذلك يجعله حراماً» أن بيع البائع بقصد الحرام ليس حلالاً
    (h_res16 : H12_SellsHalalHeMakesHaram)
    (res16_rule :
      H12_SellsHalalHeMakesHaram → ∀ c : Contract, SellerFinalIntent c → Haram c ∧ ¬ ValidContract c) :

    -- النتيجة (R2 و R4): عدم قدح قصد المشتري، مقابل حرمة وبطلان المعاملة بقصد البائع المنافي
    ¬ BuyerIntentInvalidates ∧
    (∀ c : Contract, SellerFinalIntent c → Haram c ∧ ¬ ValidContract c) := by

  -- 1. R2 عبر البرهان بالخلف (Res13 + Cond4 + Res14 → R3 ⊥ Res13)
  have h_r2_buyer_intent_harmless : ¬ BuyerIntentInvalidates := by
    intro h_cond4
    -- استخدام أحد مصاديق السيرة المسلّمة (Pos3؛ وتصلح Pos4–Pos7 كذلك للاستدلال نفسه)
    have h_valid_pos3  : ValidContract pos3_kingsTrade    := res13_sirah_valid pos3_kingsTrade h_pos3
    have h_intent_pos3 : BuyerFinalIntent pos3_kingsTrade := res13_buyer_intent pos3_kingsTrade h_pos3
    have h_buyer_side_void : ¬ ValidFromBuyerSide pos3_kingsTrade :=
      cond4_meaning h_cond4 pos3_kingsTrade h_intent_pos3
    -- R3: فساده من جانب فساد من الجانبين (Res14)
    have h_r3_sale_void : ¬ ValidContract pos3_kingsTrade :=
      res14_one_side_voids_whole pos3_kingsTrade h_buyer_side_void
    exact h_r3_sale_void h_valid_pos3

  -- تأكيد صحة سائر مصاديق السيرة (Pos4–Pos7)
  have h_valid_pos4 : ValidContract pos4_kingsLease     := res13_sirah_valid pos4_kingsLease h_pos4
  have h_valid_pos5 : ValidContract pos5_ramadanFood    := res13_sirah_valid pos5_ramadanFood h_pos5
  have h_valid_pos6 : ValidContract pos6_vineyards      := res13_sirah_valid pos6_vineyards h_pos6
  have h_valid_pos7 : ValidContract pos7_paperForHeresy := res13_sirah_valid pos7_paperForHeresy h_pos7

  -- 2. R4: حرمة وبطلان العقد بقصد البائع المنافي بطريقين مستقلين (Res15 و Res16)
  have h_r4_via_res15 : ∀ c : Contract, SellerFinalIntent c → Haram c ∧ ¬ ValidContract c :=
    res15_rule h_res15

  have h_r4_via_res16 : ∀ c : Contract, SellerFinalIntent c → Haram c ∧ ¬ ValidContract c :=
    res16_rule h_res16

  exact ⟨h_r2_buyer_intent_harmless, h_r4_via_res15⟩

end SirahAndIntentAsymmetry_Theorem3


-- ============================================================================
-- المبرهنة الرابعة: ردّ الأقوال الفقهية المخالفة الثلاثة
-- (SO6 → JF3، و Cl3 ابن المتوّج → Cr1, Cr2، و SA1 → JF4 مع Res20 و Ist1)
-- (الصفوف 70–81: SO6 إلى Ist1)
-- ============================================================================

section RefutingOpposingOpinions_Theorem4

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Contract : Type}

-- القول الأول المخالف: التحريم مع العلم مطلقاً وإلحاق الظن به (SO6, JF3, Res17–Res19)
variable {SO6_HaramWithMereKnowledge : Prop} -- SO6: ظاهر التهذيب والمختلف والمسالك والروضة والنهاية
variable {SO6_ExtendToZann           : Prop} -- SO6: إلحاق الظن بالعلم (ثاني الشهيدين وغيره)
variable {CooperationHoldsInKnowledge : Prop} -- Res17: صدق عنوان الإعانة في العلم المجرد
variable {ProhibItlaqStrongInKnow     : Prop} -- Res18: صمود إطلاق أدلة المنع أمام الروايات المبيحة والسيرة
variable {ConflictsWithAmrBilMaruf    : Prop} -- Res19: منافاة صحة المعاملة للأمر بالمعروف والنهي عن المنكر
variable {AmrConditionsMissing        : Prop} -- Res19: سقوط وجوب الأمر بالمعروف لفقد بعض شرائطه

-- القول الثاني المخالف: ابن المتوّج بالحكم بالحرمة دون الفساد (Cl3, Cr1, Cr2, H1)
variable {HaramInIssue       : Contract → Prop} -- ثبوت الحرمة في مورد المسألة
variable {ValidContract      : Contract → Prop} -- صحة العقد وضعاً
variable {TransfersOwnership : Contract → Prop} -- Cr2: الملك والانتقال بالعقد
variable {Cl3_IbnMutawwaj    : Prop}            -- Cl3: قول ابن المتوّج بالحرمة دون الفساد
variable {Cr1_AchievedIjma   : Prop}            -- Cr1: إمكان تحصيل الإجماع على خلافه
variable {H1_HaramUjratuhu   : Prop}            -- Cr2 / H1: قوله (ع) «حرام أجرته»

-- القول الثالث المخالف: التحريم مع انعقاد الإجارة لإمكان الانتفاع بغير المحرّم (SA1, JF4, Res20, Ist1)
variable {houseLeaseForWine        : Contract}        -- SA1: إجارة المسكن ليحرز فيه الخمر
variable {PossiblePermissibleUse   : Contract → Prop} -- SA1: إمكان الانتفاع في غير المحرّم
variable {SA1_HaramYetValidLease   : Prop}            -- SA1: القول المحكي في الكتاب بالتحريم مع انعقاد الإجارة
variable {SA1_IsImamiJuristOpinion : Prop}            -- Res20: كونه قولاً لأحد من أصحابنا الإمامية المتقدمين
variable {Ist1_ShafiiAndAbuHanifa  : Prop}            -- Ist1: إنما هو محكي عن الشافعي وأبي حنيفة


-- 2. المبرهنة الرابعة (SO6 إلى Ist1)
theorem Theorem4_RefutingOpposingOpinions
    -- [SO6 → JF3]: القول بالتحريم مع العلم المجرد يفتقر لأحد المسالك الثلاثة، وإلحاق الظن فرعٌ عنه
    (so6_needs_grounds :
      SO6_HaramWithMereKnowledge →
      CooperationHoldsInKnowledge ∨ ProhibItlaqStrongInKnow ∨ ConflictsWithAmrBilMaruf)
    (zann_depends_on_knowledge :
      SO6_ExtendToZann → SO6_HaramWithMereKnowledge)

    -- [Res17, Res18, Res19]: إبطال المسالك الثلاثة جميعاً (AND (Res17, Res18, Res19))
    (res17_no_cooperation : ¬ CooperationHoldsInKnowledge)
    (res18_weak_itlaq     : ¬ ProhibItlaqStrongInKnow)
    (res19_cond_missing   : AmrConditionsMissing)
    (res19_no_conflict    : AmrConditionsMissing → ¬ ConflictsWithAmrBilMaruf)

    -- [Cl3 → Cr1, Cr2]: دعوى ابن المتوّج بالتفكيك بين الحرمة والفساد، ونقضاها المستقلان
    (cl3_claim :
      Cl3_IbnMutawwaj → ∃ c : Contract, HaramInIssue c ∧ ValidContract c)
    -- Cr1: الإجماع المحصّل ينفي التفكيك بين الحرمة والصحة
    (h_cr1_ijma : Cr1_AchievedIjma)
    (cr1_rule   : Cr1_AchievedIjma → ∀ c : Contract, HaramInIssue c → ¬ ValidContract c)
    -- Cr2 (بناءً على H1): «حرام أجرته» كالصريح في عدم الملك وعدم الانتقال، ونفي الانتقال يثبت الفساد
    (h_h1_text          : H1_HaramUjratuhu)
    (cr2_h1_no_ownership : H1_HaramUjratuhu → ∀ c : Contract, HaramInIssue c → ¬ TransfersOwnership c)
    (cr2_no_own_invalid  : ∀ c : Contract, ¬ TransfersOwnership c → ¬ ValidContract c)

    -- [SA1 → JF4, Res20, Ist1]: القول بالتحريم مع انعقاد الإجارة لإمكان الانتفاع بغير المحرم
    (h_house_haram     : HaramInIssue houseLeaseForWine)
    (h_house_other_use : PossiblePermissibleUse houseLeaseForWine)
    (sa1_claim :
      SA1_HaramYetValidLease →
      (PossiblePermissibleUse houseLeaseForWine → ValidContract houseLeaseForWine))
    -- Res20 & Ist1: لم نتحققه قولاً لأحد من أصحابنا المتقدمين، وإنما هو محكي عن الشافعي وأبي حنيفة
    (h_ist1_sunni : Ist1_ShafiiAndAbuHanifa)
    (res20_not_imami : Ist1_ShafiiAndAbuHanifa → ¬ SA1_IsImamiJuristOpinion) :

    -- النتيجة (JF3 + إبطال Cl3 بـ Cr1 و Cr2 + JF4 لإبطال SA1 ونفي نسبته للأصحاب):
    ¬ SO6_HaramWithMereKnowledge ∧
    ¬ SO6_ExtendToZann ∧
    ¬ Cl3_IbnMutawwaj ∧
    ¬ SA1_HaramYetValidLease ∧
    ¬ SA1_IsImamiJuristOpinion := by

  -- 1. JF3: إبطال قول التحريم بالعلم المجرد وإلحاق الظن به (SO6) عبر Res17 و Res18 و Res19
  have h_res19 : ¬ ConflictsWithAmrBilMaruf :=
    res19_no_conflict res19_cond_missing

  have h_jf3_not_so6 : ¬ SO6_HaramWithMereKnowledge := by
    intro h_so6
    rcases so6_needs_grounds h_so6 with h_coop | h_itlaq | h_amr
    · exact res17_no_cooperation h_coop
    · exact res18_weak_itlaq h_itlaq
    · exact h_res19 h_amr

  have h_jf3_not_zann : ¬ SO6_ExtendToZann :=
    fun h_zann => h_jf3_not_so6 (zann_depends_on_knowledge h_zann)

  -- 2. إبطال دعوى ابن المتوّج (Cl3) بطريقين مستقلين: Cr1 (الإجماع المحصّل) و Cr2 (ظهور H1 «حرام أجرته»)
  have h_not_cl3_via_cr1 : ¬ Cl3_IbnMutawwaj := by
    intro h_cl3
    rcases cl3_claim h_cl3 with ⟨c, h_haram, h_valid⟩
    exact cr1_rule h_cr1_ijma c h_haram h_valid

  have h_not_cl3_via_cr2 : ¬ Cl3_IbnMutawwaj := by
    intro h_cl3
    rcases cl3_claim h_cl3 with ⟨c, h_haram, h_valid⟩
    have h_no_own : ¬ TransfersOwnership c := cr2_h1_no_ownership h_h1_text c h_haram
    exact cr2_no_own_invalid c h_no_own h_valid

  -- 3. JF4: إبطال قول انعقاد الإجارة مع التحريم (SA1) وإثبات عدم نسبته لأحد من الأصحاب المتقدمين (Res20 & Ist1)
  have h_jf4_not_sa1 : ¬ SA1_HaramYetValidLease := by
    intro h_sa1
    have h_valid_house : ValidContract houseLeaseForWine := sa1_claim h_sa1 h_house_other_use
    exact cr1_rule h_cr1_ijma houseLeaseForWine h_house_haram h_valid_house

  have h_res20_not_imami : ¬ SA1_IsImamiJuristOpinion :=
    res20_not_imami h_ist1_sunni

  exact ⟨h_jf3_not_so6, h_jf3_not_zann, h_not_cl3_via_cr2, h_jf4_not_sa1, h_res20_not_imami⟩

end RefutingOpposingOpinions_Theorem4
