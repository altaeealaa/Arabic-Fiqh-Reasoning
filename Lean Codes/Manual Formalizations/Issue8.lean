-- مسألة اشتراط النفع في القرض — المبرهنة الأولى (Rows 1–16: P1 → H5)

section Qard_Theorem1

-- 1. قضايا الواقعة والحكم (P1, P2, R1, SO1, Res1)
variable {RepayOnly    : Prop}  -- P1: الاقتصار على ذكر ردّ العوض فقط
variable {ShartValid   : Prop}  -- P1: صحة الشرط
variable {ShartBenefit : Prop}  -- P2: شرط النفع
variable {SO1_Ijma     : Prop}  -- SO1: نفي الخلاف والإجماع
variable {Riba         : Prop}  -- Res1: كونه ربا
variable {Haram        : Prop}  -- الحرمة (عامة)
variable {ShartHaram   : Prop}  -- R1: حرمة الشرط
variable {Problem      : Prop}  -- C1: ثبوت «البأس»

-- 2. الروايات: فصل المضمون (Says) عن الحجية (Hujja) (M1–M5, H1–H5)
variable {H1Says  : Prop}  -- H1: «هذا الربا المحض»
variable {H1Hujja : Prop}  -- M1: علي بن جعفر، قرب الإسناد
variable {H2Says  : Prop}  -- H2: «لا بأس ما لم يشترط... جاء الربا من قبل الشروط»
variable {H2Hujja : Prop}  -- M2: خالد بن الحجاج
variable {H3Says  : Prop}  -- H3: «لا بأس إذا لم يكونا شرطاه»
variable {H3Hujja : Prop}  -- M3: موثق إسحاق بن عمار
variable {H4Says  : Prop}  -- H4: «لا بأس إذا لم يكن فيه شرط»
variable {H4Hujja : Prop}  -- M4: حسن الحلبي
variable {H5Says  : Prop}  -- H5: «فلا بأس إذا لم يكن بينكما شرط»
variable {H5Hujja : Prop}  -- M5: صحيح الحلبي

theorem Theorem1_ShartHaramm
    -- P1, P2
    (p1 : RepayOnly → ShartValid)
    (p2 : ShartBenefit → ¬ RepayOnly)

    -- SO1 & Res1
    (so1        : SO1_Ijma)
    (so1_rule   : SO1_Ijma → ShartBenefit → Riba)
    (riba_haram : Riba → Haram)

    -- الجسر بين الحرمة العامة وحرمة الشرط
    (haram_to_shart_haram : ShartBenefit → Haram → ShartHaram)

    -- M1, H1
    (h1_says  : H1Says)
    (h1_hujja : H1Says → H1Hujja)
    (h1_rule  : H1Says → H1Hujja → (ShartBenefit → Riba))

    -- M2–M5, H2–H5 (فصل المضمون عن الحجية)
    (h2_says : H2Says) (h2_hujja : H2Says → H2Hujja)
    (h3_says : H3Says) (h3_hujja : H3Says → H3Hujja)
    (h4_says : H4Says) (h4_hujja : H4Says → H4Hujja)
    (h5_says : H5Says) (h5_hujja : H5Says → H5Hujja)

    -- دلالة H2–H5 (يكفي أي واحد منها لإثبات الربا ونفي البأس عند عدم الشرط)
    (h2345_rule : (H2Hujja ∨ H3Hujja ∨ H4Hujja ∨ H5Hujja) →
                    (ShartBenefit → Riba) ∧ (¬ ShartBenefit → ¬ Problem))

    -- C1: مفهوم المخالفة + تفسير البأس بالمنع والحرمة
    (mafhum           : (¬ ShartBenefit → ¬ Problem) → (ShartBenefit → Problem))
    (c1_problem_haram : Problem → Haram) :

    -- النتيجة (R1): ShartBenefit → ShartHaram
    ShartBenefit → ShartHaram := by

  -- 1. طريق H1 المباشر (الربا): H1Says → H1Hujja → (ShartBenefit → Riba) → Haram → ShartHaram
  have h1 : H1Hujja := h1_hujja h1_says
  have r1_from_h1 : ShartBenefit → ShartHaram :=
    fun hs => haram_to_shart_haram hs (riba_haram (h1_rule h1_says h1 hs))

  -- 2. طريق H2 (دون استدعاء H3–H5 ليبين Lean الاستغناء عنها)
  have h2 : H2Hujja := h2_hujja h2_says
  have h2345 : (ShartBenefit → Riba) ∧ (¬ ShartBenefit → ¬ Problem) :=
    h2345_rule (Or.inl h2)

  -- من (ShartBenefit → Riba) نستنتج (ShartBenefit → Haram)
  have shart_haram_from_riba : ShartBenefit → Haram :=
    fun hs => riba_haram (h2345.1 hs)

  -- من Problem (مفهوم C1) نستنتج (ShartBenefit → ShartHaram)
  exact fun hs => haram_to_shart_haram hs (c1_problem_haram (mafhum h2345.2 hs))

end Qard_Theorem1

section Qard_Theorem2

variable {Contract : Type}
variable {Valid ShartBenefit RepayOnly Problem ShartHaram : Contract → Prop}

-- 1. الروايات موحّدة تحت Hadith
variable {Hadith : Type}
variable {Says Hujja WeakSanad Ijmaa : Hadith → Prop}
variable {H2 H3 H4 H6 Nabawi : Hadith}

-- 2. الإجماع (SO2 المختلف، R5 المسالك) والقواعد العامة (Khilafi, HujjaRule)
variable {SO2_Mukhtalaf R5_Masalik : Prop}
variable {Khilafi HujjaRule : Prop → Prop}

theorem Theorem2_LoanInvalidity_and_Bahrani
    (loan : Contract)

    -- ================= H2 (خبر خالد بن الحجاج: إنّما يفسده الشروط) =================
    (h2_says  : Says H2)
    (h2_hujja : Says H2 → Hujja H2)
    (h2_rule  : Hujja H2 → ShartBenefit loan → ¬ Valid loan)

    -- ================= H3 ∨ H4 + C1 (موثق إسحاق بن عمار / صحيح الحلبي) =================
    (h3_says  : Says H3)
    (h3_hujja : Says H3 → Hujja H3)
    (h4_says  : Says H4)
    (h4_hujja : Says H4 → Hujja H4)
    (h34_rule : (Hujja H3 ∨ Hujja H4) → ¬ ShartBenefit loan → ¬ Problem loan)
    (mafhum   : (¬ ShartBenefit loan → ¬ Problem loan) → (ShartBenefit loan → Problem loan))
    (c1_problem_invalid : Problem loan → ¬ Valid loan)

    -- ================= H6 (صحيح محمد بن قيس: شرطية عدم الزيادة) =================
    (h6_says  : Says H6)
    (h6_hujja : Says H6 → Hujja H6)
    (h6_rule  : Hujja H6 → Valid loan → RepayOnly loan ∧ ¬ ShartBenefit loan)

    -- ================= النبوي وقاعدة الجبر (H7 + Res3) =================
    (injibar_rule   : ∀ h : Hadith, WeakSanad h ∧ Ijmaa h → Hujja h)
    (nabawi_says    : Says Nabawi)
    (nabawi_weak    : WeakSanad Nabawi)
    (nabawi_ijmaa   : Ijmaa Nabawi)
    (nabawi_content : Says Nabawi → Hujja Nabawi → ShartBenefit loan → ¬ Valid loan)

    -- ================= الإجماع: SO2 (المختلف) و R5 (المسالك — استدراك البحراني نفسه) =================
    (so2_ijma   : SO2_Mukhtalaf)
    (so2_rule   : SO2_Mukhtalaf → ShartBenefit loan → ShartHaram loan ∧ ¬ Valid loan)
    (r5_masalik : R5_Masalik)
    (r5_rule    : R5_Masalik → ShartBenefit loan → ¬ Valid loan)

    -- ================= القواعد العامة لمناقشة البحراني (Cl2, I1, Ist2, Ist3) =================
    (weaksanad         : ∀ h : Hadith, WeakSanad h → ¬ Hujja h)
    (i1_khilafi        : Khilafi (∀ c : Contract, ShartHaram c → ¬ Valid c))
    (khilafi_not_hujja : ∀ P : Prop, Khilafi P → ¬ HujjaRule P)
    (proof_sources     : (ShartBenefit loan → ¬ Valid loan) →
      (∃ h : Hadith, Hujja h → ShartBenefit loan → ¬ Valid loan) ∨
      Hujja Nabawi ∨
      HujjaRule (∀ c : Contract, ShartHaram c → ¬ Valid c)) :

    -- النتيجة النهائية (Ist1 + JF2):
    (ShartBenefit loan → ¬ Valid loan) ∧
    ¬ (WeakSanad Nabawi → ¬ Hujja Nabawi) ∧
    ¬ (¬ ∃ h : Hadith, Hujja h → ShartBenefit loan → ¬ Valid loan) ∧
    ¬ ((ShartBenefit loan → ¬ Valid loan) →
        HujjaRule (∀ c : Contract, ShartHaram c → ¬ Valid c)) := by

  -- 1. [طريق H2]: خبر خالد بن الحجاج
  have invalid_from_h2 : ShartBenefit loan → ¬ Valid loan :=
    h2_rule (h2_hujja h2_says)

  -- 2. [طريق H3 ∨ H4 + C1]: موثق إسحاق (مع الاستغناء عن H4)
  have invalid_from_h34 : ShartBenefit loan → ¬ Valid loan :=
    fun hs => c1_problem_invalid (mafhum (h34_rule (Or.inl (h3_hujja h3_says))) hs)

  -- 3. [طريق H6]: برهان بالخلف من صحيح محمد بن قيس
  have invalid_from_h6 : ShartBenefit loan → ¬ Valid loan := by
    intro hs hv
    have h6 : Hujja H6 := h6_hujja h6_says
    have h_no_benefit : ¬ ShartBenefit loan := (h6_rule h6 hv).2
    exact h_no_benefit hs

  -- 4. [طريق النبوي (H7 + Res3)]: إثبات الحجية بالجبر ثم الوصول للفساد
  have claimant_nabawi : Hujja Nabawi :=
    injibar_rule Nabawi ⟨nabawi_weak, nabawi_ijmaa⟩
  have invalid_from_nabawi : ShartBenefit loan → ¬ Valid loan :=
    nabawi_content nabawi_says claimant_nabawi

  -- 5. [طريق الإجماع]: SO2 (المختلف) و R5 (المسالك — استدراك البحراني نفسه دليلٌ كافٍ)
  have invalid_from_so2 : ShartBenefit loan → ¬ Valid loan :=
    fun hs => (so2_rule so2_ijma hs).2
  have invalid_from_r5 : ShartBenefit loan → ¬ Valid loan :=
    r5_rule r5_masalik

  -- 6. [برهان المحدّث البحراني (SO4) وإبطاله بنفس استدراكه R5]:
  -- تطبيق الافتراض العام (weaksanad) على النبوي داخل البرهان:
  have nabawi_not_hujja : ¬ Hujja Nabawi :=
    weaksanad Nabawi nabawi_weak

  have refute_bahrani_proof :
      ¬ (¬ ∃ h : Hadith, Hujja h → ShartBenefit loan → ¬ Valid loan) := by
    intro no_imami_hadith
    have bahrani_proof : ¬ (ShartBenefit loan → ¬ Valid loan) := by
      intro h_invalid
      have i1_not_hujja : ¬ HujjaRule (∀ c : Contract, ShartHaram c → ¬ Valid c) :=
        khilafi_not_hujja _ i1_khilafi
      rcases proof_sources h_invalid with h_hadith | h_nab | h_i1
      · exact no_imami_hadith h_hadith   -- إسقاط نصوصنا (Cl1)
      · exact nabawi_not_hujja h_nab     -- إسقاط النبوي (Cl2)
      · exact i1_not_hujja h_i1          -- إسقاط القاعدة الخلافية (Ist2 + I1 + Ist3)
    -- نفس إجماع المسالك (R5) الذي استدركه البحراني ينقض برهانه (فضلاً عن H2 والنبوي و SO2):
    exact bahrani_proof invalid_from_r5

  -- 7. [bahrani_refute — إبطال دعاوى البحراني الثلاث كلٍّ على حدة (JF2)]:
  have bahrani_refute :
      ¬ (WeakSanad Nabawi → ¬ Hujja Nabawi) ∧
      ¬ (¬ ∃ h : Hadith, Hujja h → ShartBenefit loan → ¬ Valid loan) ∧
      ¬ ((ShartBenefit loan → ¬ Valid loan) →
          HujjaRule (∀ c : Contract, ShartHaram c → ¬ Valid c)) := by
    -- (أ) ردّ Cl2: إبطال الاستدلال بضعف سند النبوي على عدم حجيته (بواسطة قاعدة الجبر)
    have refute_cl2 : ¬ (WeakSanad Nabawi → ¬ Hujja Nabawi) := by
      intro nabawi_weak_not_hujja
      have nabawi_not_hujja_cl2 : ¬ Hujja Nabawi := nabawi_weak_not_hujja nabawi_weak
      exact nabawi_not_hujja_cl2 claimant_nabawi

    -- (ب) ردّ Cl1: وجود خبر خالد بن الحجاج (H2) ينقض نفي النصوص
    have refute_cl1 : ¬ (¬ ∃ h : Hadith, Hujja h → ShartBenefit loan → ¬ Valid loan) := by
      intro no_imami_hadith
      exact no_imami_hadith ⟨H2, h2_rule⟩

    -- (ج) ردّ Ist2 عبر استدراك البحراني نفسه (R5 المسالك) + عدم حجية القاعدة الخلافية:
    have r5_and_not_i1 :
        (ShartBenefit loan → ¬ Valid loan) ∧
        ¬ HujjaRule (∀ c : Contract, ShartHaram c → ¬ Valid c) :=
      ⟨invalid_from_r5, khilafi_not_hujja _ i1_khilafi⟩

    have refute_ist2 :
        ¬ ((ShartBenefit loan → ¬ Valid loan) →
            HujjaRule (∀ c : Contract, ShartHaram c → ¬ Valid c)) := by
      intro only_i1
      exact r5_and_not_i1.2 (only_i1 r5_and_not_i1.1)

    exact ⟨refute_cl2, refute_cl1, refute_ist2⟩

  exact ⟨invalid_from_nabawi, bahrani_refute⟩

end Qard_Theorem2

section Qard_Theorem3

variable {Contract : Type}
variable {IsLoan Valid Owning DisposeIt MaqbudOnGuarantee Amana Daman : Contract → Prop}

theorem Theorem3_Consequences_and_IbnHamza
    (loan      : Contract)
    (h_is_loan : IsLoan loan)
    (h_invalid : ¬ Valid loan)                -- نتيجة Theorem2 (فساد القرض)
    (h_maqbud  : MaqbudOnGuarantee loan)      -- Res4: كونه مقبوضاً على ذلك (على الضمان)

    -- C3: فساد القرض يقتضي عدم إفادة الملك
    (c3_no_owning : ∀ c : Contract, ¬ Valid c → ¬ Owning c)

    -- Res4: كونه مقبوضاً على ذلك يوجب الضمان
    (res4_rule : ∀ c : Contract, MaqbudOnGuarantee c → Daman c)

    -- FR1: القرض يضمن بصحيحه، وكل عقد يضمن بصحيحه يضمن بفاسده
    (loan_valid_daman : ∀ c : Contract, IsLoan c → Valid c → Daman c)
    (fr1 : ∀ K : Contract → Prop,
      (∀ c : Contract, K c → Valid c → Daman c) ↔
      (∀ c : Contract, K c → ¬ Valid c → Daman c))

    -- الضمان في العقد الفاسد يقتضي حرمة التصرف
    (daman_no_dispose : ∀ c : Contract, Daman c → ¬ DisposeIt c)

    -- لازم قول ابن حمزة (SO3): الأمانة تنفي الضمان
    (amana_no_daman : ∀ c : Contract, Amana c → ¬ Daman c) :

    -- النتائج (C3, R3, R4, JF1):
    ¬ Owning loan ∧
    ¬ DisposeIt loan ∧
    Daman loan ∧
    ¬ (¬ Valid loan → Amana loan) := by

  -- 1. [C3]: ¬ Valid loan → ¬ Owning loan
  have h_no_owning : ¬ Owning loan := c3_no_owning loan h_invalid

  -- 2. [R4 عبر Res4]: لكونه مقبوضاً على ذلك
  have h_daman_res4 : Daman loan := res4_rule loan h_maqbud

  -- 3. [R4 عبر FR1]: نطبق القاعدة على جنس القرض، ثم نبدأ من (¬ Valid loan) لنصل إلى (Daman loan)
  have h_daman_fr1 : Daman loan :=
    (fr1 IsLoan).mp loan_valid_daman loan h_is_loan h_invalid

  -- 4. [R3]: Daman loan → ¬ DisposeIt loan
  have h_no_dispose : ¬ DisposeIt loan := daman_no_dispose loan h_daman_fr1

  -- 5. [SO3 → JF1]: ردّ قول ابن حمزة بالتناقض (False)
  have refute_ibn_hamza : ¬ (¬ Valid loan → Amana loan) := by
    intro so3_claim
    have h_amana : Amana loan := so3_claim h_invalid
    have h_no_daman : ¬ Daman loan := amana_no_daman loan h_amana
    have contradiction : False := h_no_daman h_daman_fr1
    exact contradiction

  exact ⟨h_no_owning, h_no_dispose, h_daman_fr1, refute_ibn_hamza⟩

end Qard_Theorem3
